# Rebuild the Linux verifier yourself

Our Linux verifier (x86-64, the example program `zk60_classify`) is built from the public source in this repository. You do not have to believe that. This folder builds it again on your own computer and tells you whether every byte is the same as in our build.

**Expected SHA-256:** `e2ea73cda22ff4d90b1755f14ac33a1a5c464013d47ee02256d786bd86f0d539`

## You need
- A computer with 64-bit Intel or AMD Linux, about 4 GB of free memory, 3 GB of free disk space and an internet connection.
- These programs: `bwrap` (package bubblewrap), `curl`, `git` (2.35 or newer), `tar`, `xz`, `zstd`, `awk`, `sha256sum`. No administrator rights and no graphics card.

## Do this
1. If you have a copy of the verifier, run `sha256sum` on it. It must show the number above.
2. Run `bash rebuild.sh my-rebuild`. The folder `my-rebuild` must not exist yet, and its full path may contain only letters, digits and `/ . _ -`. It took 3 to 20 minutes for us, depending on the download.
3. Read the last line. `SAME` means that the program you built equals ours. `DIFFERENT` shows both numbers.

Afterwards you may delete the folder. The script writes nowhere else.

## What the script does
It fetches 79 tool packages from the Arch Linux archive, Rust 1.96.0 from its makers, the source from `https://github.com/VictorRielly/IntelligenceRegulation` at one fixed commit (`b0a60c2b4f02534110c73d4d2f95c60e983e3058`), and the Rust libraries that the source names. It checks each against a fixed fingerprint before using it. Unpacking and downloading use your computer's own programs. The build itself runs in a closed box without network, which sees only the fetched files and none of your computer's own tools. It builds the version for ordinary processors, without graphics-card code.

## What `SAME` proves, and what it does not
- It shows that the verifier is what that public source gives with these tools and libraries, with nothing else added.
- It does not show that the source is free of mistakes. For that, someone has to read it.
- The fingerprints of the tools were chosen by us; those of the libraries stand in the public source (`Cargo.lock`). Compare them with the ones published by Arch, Rust and crates.io if you want to be sure of these too.
- It covers the Linux verifier only, not the prover and not the Mac version.

## Where we tested it
With the programs of Arch Linux and with those of Ubuntu 24.04, both on one computer with an Arch Linux kernel: the same bytes each time. We have not run the whole script on a second computer. On a Google Colab machine it stops at the closed box, which Colab forbids. We then ran the same build step there with another tool in the box's place (proot 5.5.0, which does not shut off the network), and it gave the same bytes.

## If it stops
The last lines name the step. The folder stays, so you can look. Start again with a new folder name. If the box cannot start ("Creating new namespace failed" or "setting up uid map"), your Linux forbids closed boxes for ordinary users; some Ubuntu versions do this by default. Use another Linux computer, or ask its administrator.
