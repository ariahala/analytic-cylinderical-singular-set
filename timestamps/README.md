# OpenTimestamps receipt

The [latest receipt](921139013b562615e8a49aa70d41c3d477f901af.commit.ots) timestamps [revision `921139013b56`](https://github.com/ariahala/analytic-cylinderical-singular-set/tree/921139013b562615e8a49aa70d41c3d477f901af). The commit identifies the exact [article PDF](../paper.pdf), Lean sources and proof maps in that revision.

## Verify the timestamp

From the repository root in a full clone, run these commands with the [OpenTimestamps client](https://github.com/opentimestamps/opentimestamps-client). They work on a copy of the receipt.

```sh
rev=921139013b562615e8a49aa70d41c3d477f901af
work=$(mktemp -d)
git cat-file commit "$rev" > "$work/$rev.commit"
git hash-object -t commit "$work/$rev.commit"
cp "timestamps/$rev.commit.ots" "$work/"
ots info "$work/$rev.commit.ots"
```

The Git hash should equal `$rev`. The receipt’s SHA-256 digest of the commit should be `891b197960b6880acda17271e1d38d87fab5048d59828c5bdb6d3d8e526b6a7a`.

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
