# The same rebuild with Docker

For people who have Docker on a 64-bit Intel or AMD computer and do not want to install anything else. The result is the same as with `rebuild.sh` alone; use whichever is easier.

## Do this
In this folder (it needs `Dockerfile`, `check.sh`, `rebuild.sh`, `packages.sha256` and `tools.cake.toml`):

```sh
docker build -t verifier-rebuild .
docker run --rm --init verifier-rebuild
```

It needs about 5 minutes and a few GB of space. Only a last line that starts with `SAME` counts. It names the number and the box that was used. To stop a run early, use `docker stop`; Ctrl-C alone may not end it.

## Which box is used
The build should run in a closed box without network. Docker's usual settings do not allow such a box inside a container, so the script tries it first and, if it cannot start, takes a weaker one (`proot`, started by the open-source tool `oven`).

- **The bytes are the same in both.** The compiler and its libraries are the same packages, the source and the settings are the same, and the program that comes out is compared with the same number.
- **The weaker box does not shut off the network** and is no protection against a harmful program. Docker's own walls remain around it.
- The weaker box is used only if the closed one cannot *start*. A build that fails or gives other bytes in the closed box is never tried again in the weaker one.
- Every run starts from nothing. If you attach a folder of your own as `/work`, it must be empty, and the user `checker` in the container must be allowed to read and write it.
- To get the closed box, allow it: `docker run --rm --init --security-opt seccomp=unconfined --security-opt systempaths=unconfined --security-opt apparmor=unconfined verifier-rebuild`. This loosens Docker's walls for this container; do it only on a computer you use for tests.

## What you trust in addition
Docker itself, the Ubuntu image (fixed by its number) with Ubuntu's current packages for downloading, unpacking, starting the box and comparing the number, `oven` 0.8.6 (fixed by its number; source: https://gitlab.com/AOkDac/cakeOS), and `proot` 5.5.0, which `oven` fetches and checks. The compiler and its libraries do not come from the image.

## Tested
With Docker 29.10.2 on one computer with Arch Linux: with the usual settings the weaker box was taken (about 5 minutes), with the loosened settings the closed one (about 4 minutes). The expected bytes both times. After that the messages, the starting checks and the rule for taking the weaker box were changed in `check.sh`; `oven` 0.8.4, which has been withdrawn by its makers, was replaced by 0.8.6; this version was run in a stand-in for Docker with the same rules. Not tested: another computer, Ubuntu as the host, Macs with Apple chips, Windows.
