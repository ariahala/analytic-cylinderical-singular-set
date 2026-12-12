# OpenTimestamps receipts

[Article](../paper.pdf) · [Lean project](../README.md) · [Timestamped revision](https://github.com/ariahala/analytic-cylinderical-singular-set/tree/91ec21a6a68b7de28fb7e4c6a856e50d612f6f18)

Two detached receipts cover this release. The PDF receipt applies to the downloaded file itself. The Git receipt covers the exact commit contents, including the tree identifier that commits to every tracked path and its contents. It was added in a follow-up commit so the receipt stays separate from the revision it covers.

| Object | Receipt | SHA-256 of the stamped bytes |
| --- | --- | --- |
| Article PDF | [paper.pdf.ots](paper.pdf.ots) | `7df2dfa89c3bc6f76c5a29463c49d19bc343ee93b8e72281eb18b4deadf5802b` |
| Git commit body | [91ec21a6a68b.commit.ots](91ec21a6a68b7de28fb7e4c6a856e50d612f6f18.commit.ots) | `09118ea1aebe8dc97bb62ad77c81cc2abb3a13bb228ccf2fa389839da80fb86c` |

## Check the receipts

Use [OpenTimestamps](https://opentimestamps.org/) with the original PDF and its receipt, or install the [command-line client](https://github.com/opentimestamps/opentimestamps-client). The commands below run from the project root in a POSIX shell such as Bash or Git Bash. Use a full Git clone to retrieve the original commit.

```sh
rev=91ec21a6a68b7de28fb7e4c6a856e50d612f6f18
work=$(mktemp -d)
git cat-file commit "$rev" > "$work/$rev.commit"
git hash-object -t commit "$work/$rev.commit"
cp timestamps/*.ots "$work/"
ots info "$work/paper.pdf.ots"
ots info "$work/$rev.commit.ots"
```

The Git hash should equal `$rev`. The two `ots info` commands display the SHA-256 digests and attestations. A pending calendar attestation means the calendar accepted the commitment. Bitcoin confirmation can take several hours. Once available, upgrade the working copies and verify both objects.

```sh
ots upgrade "$work/paper.pdf.ots"
ots upgrade "$work/$rev.commit.ots"
ots verify -f paper.pdf "$work/paper.pdf.ots"
ots verify "$work/$rev.commit.ots"
```

The command-line verifier uses a synced local Bitcoin node to check the block. The [web verifier](https://opentimestamps.org/) is an alternative. A completed timestamp establishes that the committed data existed by the attested block time. It does not establish authorship or mathematical correctness.
