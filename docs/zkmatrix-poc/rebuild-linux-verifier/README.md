# Rebuild the Linux verifier yourself

Our Linux verifier (x86-64, the example program `zk60_classify`) is built from the public source in this repository. You do not have to believe that. This folder builds it again on your own computer and tells you whether every byte is the same as in our build.

**Expected SHA-256:** `146630343e24ffc98bb8b3ccc344d74e42f9727c5fc8389905a961771e92c599`

## You need
- A computer with 64-bit Intel or AMD Linux, about 4 GB of free memory, 3 GB of free disk space and an internet connection.
- These programs: `bwrap` (package bubblewrap, 0.5 or newer), `curl`, `git` (2.35 or newer), `tar`, `xz`, `zstd`, `awk`, `sha256sum`. No administrator rights and no graphics card.
- If you have Docker, you need none of these programs: see [DOCKER.md](DOCKER.md).

## Do this
1. If you have a copy of the verifier, run `sha256sum` on it. It must show the number above. This guide belongs to commit `2cf21334f`; a copy built from an earlier commit shows another number.
2. Run `bash rebuild.sh my-rebuild`. The folder `my-rebuild` must not exist yet, and its full path may contain only letters, digits and `/ . _ -`. It took 3 to 20 minutes for us, depending on the download.
3. Read the last line. Only a last line that starts with `SAME` counts. It means that the program you built equals ours. `DIFFERENT` shows both numbers.

Afterwards you may delete the folder. The script writes nothing outside it. It starts itself with a clean environment: only `PATH`, `HOME`, `TMPDIR` and your proxy and certificate settings are kept.

## What the script does
It fetches 79 tool packages from the Arch Linux archive, Rust 1.96.0 from its makers, the source from `https://github.com/VictorRielly/IntelligenceRegulation` at one fixed commit (`2cf21334f0ab1243c196661edd4d1d35d3377616`), and the Rust libraries that the source names. It checks each against a fixed fingerprint before using it. Downloading and unpacking, the installer of Rust and the fetching of the libraries run outside the box, with your computer's own programs and the Rust just checked. The build itself runs in a closed box without network, which sees only the fetched files and none of your computer's own tools. It builds the version for ordinary processors, without graphics-card code.

## What `SAME` proves, and what it does not
- It shows that the verifier is what that public source gives with these tools and libraries, with nothing else added.
- It does not show that the source is free of mistakes. For that, someone has to read it.
- The fingerprints of the tools were chosen by us; those of the libraries stand in the public source (`Cargo.lock`). Compare them with the ones published by Arch, Rust and crates.io if you want to be sure of these too.
- It covers the Linux verifier only, not the prover and not the Mac version.
- It relies on your own computer: its programs, its kernel, and that no other program changes the folder during the run.

## Where we tested it
This version: on one computer with Arch Linux, and there also in a container with the programs of Ubuntu 24.04. The same bytes each time. The version before it, which built an earlier commit, also ran on a Google Colab machine up to the closed box, which Colab forbids; the same build step with another tool in the box's place (proot 5.5.0, which does not shut off the network) gave the expected bytes there. We have not run the whole script on a second computer.

The version before this one could write outside its folder when it was started with unusual settings or from a folder with unusual characters in its name. In an ordinary shell it did not. If you use an old copy, take this one instead.

## If it stops
The last lines name the step. A download that stands still is given up after about a minute. Packages and Rust are tried again a few times, so this can take about ten minutes; the source is not tried again. The folder stays, so you can look. Start again with a new folder name. If the box cannot start ("Creating new namespace failed" or "setting up uid map"), your Linux forbids closed boxes for ordinary users; some Ubuntu versions do this by default. Use Docker ([DOCKER.md](DOCKER.md)), another Linux computer, or ask its administrator.
