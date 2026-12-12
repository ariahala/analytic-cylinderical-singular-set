#!/usr/bin/env python3
"""Prepare the pinned Tau Ceti dependency with only Schauder's imports."""

import json
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory


def git(directory, *args, **options):
    return subprocess.run(["git", "-C", str(directory), *args], check=True, **options)


def main():
    root = Path(__file__).resolve().parent
    manifest = json.loads((root / "lake-manifest.json").read_text())
    dependency = next(package for package in manifest["packages"] if package["name"] == "TauCeti")
    revision, *modules = (root / "TauCeti.imports").read_text().splitlines()
    if dependency["rev"] != revision:
        raise SystemExit("TauCeti.imports is for a different revision. Use the regular Lake build.")

    sources = [module.replace(".", "/") + ".lean" for module in modules]
    paths = [dependency["configFile"], dependency["manifestFile"],
             ".gitignore", "LICENSE", "lean-toolchain", "TauCeti.lean", *sources]
    packages = root / manifest["packagesDir"]
    checkout = packages / "TauCeti"
    if checkout.exists() or checkout.is_symlink():
        print(f"Keeping the existing Tau Ceti checkout at {checkout}.")
        return

    packages.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix=".tauceti-", dir=packages) as work:
        stage = Path(work)
        git(stage, "init", "--quiet")
        git(stage, "remote", "add", "origin", dependency["url"])
        git(stage, "config", "remote.origin.promisor", "true")
        git(stage, "config", "remote.origin.partialclonefilter", "blob:none")
        git(stage, "fetch", "--depth=1", "--filter=blob:none", "--no-tags", "origin", revision)
        git(stage, "sparse-checkout", "set", "--no-cone", "--stdin",
            input="".join(f"/{path}\n" for path in paths), text=True)
        git(stage, "checkout", "--quiet", "--detach", revision)
        git(stage, "diff", "--exit-code", "HEAD")
        missing = [path for path in paths if not (stage / path).is_file()]
        if missing:
            raise SystemExit("Missing paths in the sparse checkout: " + ", ".join(missing))
        if checkout.exists() or checkout.is_symlink():
            raise SystemExit("Lake created a Tau Ceti checkout while this command ran. Keeping it.")
        stage.rename(checkout)

    print(f"Prepared {len(sources)} Tau Ceti modules at {revision}.")


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as error:
        raise SystemExit("Tau Ceti setup failed. You can still use the regular Lake build.") from error
