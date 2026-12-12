# OpenTimestamps receipt

The [latest receipt](3887d0c2c8c2c73a97af33ae8663eac3d7fae934.commit.ots) timestamps [revision `3887d0c2c8c2`](https://github.com/ariahala/analytic-cylinderical-singular-set/tree/3887d0c2c8c2c73a97af33ae8663eac3d7fae934). The commit identifies the exact [article PDF](../paper.pdf), Lean sources and proof maps in that revision.

## Verify the timestamp

From the repository root in a full clone, run these commands with the [OpenTimestamps client](https://github.com/opentimestamps/opentimestamps-client). They work on a copy of the receipt.

```sh
rev=3887d0c2c8c2c73a97af33ae8663eac3d7fae934
work=$(mktemp -d)
git cat-file commit "$rev" > "$work/$rev.commit"
git hash-object -t commit "$work/$rev.commit"
cp "timestamps/$rev.commit.ots" "$work/"
ots info "$work/$rev.commit.ots"
```

The Git hash should equal `$rev`. The receipt’s SHA-256 digest of the commit should be `d4270d23429bff5d9cbc0fd0fba70200605060836cf8df657ae27e1ecea71113`.

A pending attestation means a calendar accepted the commitment. Once the Bitcoin proof is available, run the following in the same shell.

```sh
ots upgrade "$work/$rev.commit.ots"
ots verify "$work/$rev.commit.ots"
```

The command-line verifier uses a synced local Bitcoin node. You can also use the [web verifier](https://opentimestamps.org/) with the extracted commit file and its receipt.

The library moved into `LEAN/` after this timestamp. Run these commands from the repository root to compare the PDF, the check script and all library sources across the move. Each command exits successfully with no output when the files match.

```sh
git diff --exit-code "$rev" -- paper.pdf Check.lean
git diff --exit-code "$rev:Schauder.lean" HEAD:LEAN/Schauder.lean
git diff --exit-code "$rev:Schauder" HEAD:LEAN/Schauder
git diff --exit-code HEAD -- LEAN/
```
