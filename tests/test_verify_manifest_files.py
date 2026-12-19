import hashlib
import importlib.util
import io
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

spec = importlib.util.spec_from_file_location('verify_manifest_files', Path(__file__).resolve().parents[1] / 'scripts/verify_manifest_files.py')
checker = importlib.util.module_from_spec(spec)
spec.loader.exec_module(checker)


class ManifestFilesTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.payload = self.root / 'bin' / 'app'
        self.payload.parent.mkdir()
        self.payload.write_bytes(b'public fixture executable')
        self.sha = hashlib.sha256(self.payload.read_bytes()).hexdigest()
        self.manifest = self.root / 'MANIFEST.json'
        self.manifest.write_text(json.dumps({'files': {'bin/app': self.sha}}))

    def test_honest_tree_with_detached_signatures(self):
        for suffix in ('.rsa4096.sig', '.mldsa65.sig'):
            self.manifest.with_name(self.manifest.name + suffix).write_bytes(b'not authenticated by this tool')
        self.assertEqual(checker.verify(self.manifest), 1)

    def test_changed_payload_is_refused(self):
        self.payload.write_bytes(b'changed executable')
        with self.assertRaises(ValueError):
            checker.verify(self.manifest)

    def test_unlisted_file_is_refused(self):
        (self.root / '.DS_Store').write_text('extra')
        with self.assertRaisesRegex(ValueError, r'extra=\["\.DS_Store"\]'):
            checker.verify(self.manifest)

    def test_missing_file_is_named(self):
        self.payload.unlink()
        with self.assertRaisesRegex(ValueError, r'missing=\["bin/app"\]'):
            checker.verify(self.manifest)

    def test_directory_read_failure_reaches_cli(self):
        real_scandir = checker.os.scandir

        def denied_directory(path):
            if Path(path).resolve() == self.payload.parent.resolve():
                raise PermissionError('Cannot read bin directory')
            return real_scandir(path)

        stderr, stdout = io.StringIO(), io.StringIO()
        with patch.object(checker.os, 'scandir', side_effect=denied_directory):
            with patch.object(checker.sys, 'argv', ['checker', str(self.manifest)]):
                with patch.object(checker.sys, 'stderr', stderr), patch.object(checker.sys, 'stdout', stdout):
                    self.assertEqual(checker.main(), 1)
        self.assertIn('FAIL: Cannot read bin directory', stderr.getvalue())
        self.assertEqual(stdout.getvalue(), '')

    def test_path_traversal_is_refused(self):
        self.manifest.write_text(json.dumps({'files': {'../outside': self.sha}}))
        with self.assertRaises(ValueError):
            checker.verify(self.manifest)

    def test_symlink_is_refused(self):
        (self.root / 'link').symlink_to('bin/app')
        self.manifest.write_text(json.dumps({'files': {'bin/app': self.sha, 'link': self.sha}}))
        with self.assertRaises(ValueError):
            checker.verify(self.manifest)

    def test_duplicate_key_is_refused(self):
        self.manifest.write_text('{"files":{"bin/app":"' + self.sha + '","bin/app":"' + self.sha + '"}}')
        with self.assertRaises(ValueError):
            checker.verify(self.manifest)


if __name__ == '__main__':
    unittest.main()
