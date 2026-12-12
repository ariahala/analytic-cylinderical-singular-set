# OpenTimestamps receipt

The [latest receipt](20cc715012a89c219f75a0373852bf4e459ff617.commit.ots) timestamps [revision `20cc715012a8`](https://github.com/ariahala/analytic-cylinderical-singular-set/tree/20cc715012a89c219f75a0373852bf4e459ff617). The commit identifies the exact [article PDF](../paper.pdf), Lean sources and proof maps in that revision.

## Verify the timestamp

From the repository root in a full clone, run these commands with the [OpenTimestamps client](https://github.com/opentimestamps/opentimestamps-client). They work on a copy of the receipt.

```sh
rev=20cc715012a89c219f75a0373852bf4e459ff617
work=$(mktemp -d)
git cat-file commit "$rev" > "$work/$rev.commit"
git hash-object -t commit "$work/$rev.commit"
cp "timestamps/$rev.commit.ots" "$work/"
ots info "$work/$rev.commit.ots"
```

The Git hash should equal `$rev`. The receipt’s SHA-256 digest of the commit should be `2ee068bf434650ed95d356d91ebcf7d42f9af7cef0ef0f3e6ab337bf450af836`.

A pending attestation means a calendar accepted the commitment. Once the Bitcoin proof is available, run the following in the same shell.

```sh
ots upgrade "$work/$rev.commit.ots"
ots verify "$work/$rev.commit.ots"
```

The command-line verifier uses a synced local Bitcoin node. You can also use the [web verifier](https://opentimestamps.org/) with the extracted commit file and its receipt.

To compare the current article and Lean sources with the timestamped revision, run the following command. An empty diff means they match.

```sh
git diff --exit-code "$rev" -- paper.pdf LEAN/ Check.lean
```
