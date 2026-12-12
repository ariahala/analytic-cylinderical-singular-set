# OpenTimestamps receipt

The [latest receipt](fd97c17701c8649a2a03997050d19c474a189b8f.commit.ots) timestamps [revision `fd97c17701c8`](https://github.com/ariahala/analytic-cylinderical-singular-set/tree/fd97c17701c8649a2a03997050d19c474a189b8f). The commit identifies the exact [article PDF](../paper.pdf), Lean sources and proof maps in that revision.

## Verify the timestamp

From the repository root in a full clone, run these commands with the [OpenTimestamps client](https://github.com/opentimestamps/opentimestamps-client). They work on a copy of the receipt.

```sh
rev=fd97c17701c8649a2a03997050d19c474a189b8f
work=$(mktemp -d)
git cat-file commit "$rev" > "$work/$rev.commit"
git hash-object -t commit "$work/$rev.commit"
cp "timestamps/$rev.commit.ots" "$work/"
ots info "$work/$rev.commit.ots"
```

The Git hash should equal `$rev`. The receipt’s SHA-256 digest of the commit should be `65ec88f7387746d7d1c3f687ef27e247765ceb70cbb55dbd3f4a47cd2137c1b4`.

A pending attestation means a calendar accepted the commitment. Once the Bitcoin proof is available, run the following in the same shell.

```sh
ots upgrade "$work/$rev.commit.ots"
ots verify "$work/$rev.commit.ots"
```

The command-line verifier uses a synced local Bitcoin node. You can also use the [web verifier](https://opentimestamps.org/) with the extracted commit file and its receipt.

To check that the current PDF and Lean sources match the timestamped revision, run the following command. An empty diff means they match.

```sh
git diff --exit-code "$rev" -- paper.pdf Schauder Schauder.lean Check.lean
```
