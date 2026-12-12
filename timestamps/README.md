# OpenTimestamps receipts

[Current article](../paper.pdf) · [Lean project](../README.md) · [Proof maps](../PROOF_MAP.md)

The PDF receipt covers the exact bytes of the article. The commit receipt covers the raw Git commit body, including its tree identifier. This binds the proofs, paper and documentation to the same revision. A separate commit stores that receipt.

## Article with the AI statement and acknowledgments

| Object | Receipt | SHA-256 of stamped bytes |
| --- | --- | --- |
| [Article PDF](../paper.pdf) | [paper.pdf.ots](paper.pdf.ots) | `b4a12c1b44044b39716d6be55642d2f72a8da0b95f5581ce769ba0c98e55601e` |
| [Source revision fd97c17701c8](https://github.com/ariahala/analytic-cylinderical-singular-set/tree/fd97c17701c8649a2a03997050d19c474a189b8f) | [fd97c17701c8.commit.ots](fd97c17701c8649a2a03997050d19c474a189b8f.commit.ots) | `65ec88f7387746d7d1c3f687ef27e247765ceb70cbb55dbd3f4a47cd2137c1b4` |

## First article with margin links

| Object | Receipt | SHA-256 of stamped bytes |
| --- | --- | --- |
| [Earlier PDF](https://github.com/ariahala/analytic-cylinderical-singular-set/blob/1efb3c362bdca6ea812a067a69df7b8c19cb5653/paper.pdf) | [1efb3c362bdc.paper.pdf.ots](1efb3c362bdca6ea812a067a69df7b8c19cb5653.paper.pdf.ots) | `90e9e74c46c6f5b075d2668d2b120f63e3f815e1c6761f42c80d92ed9497261f` |
| [Source revision 1efb3c362bdc](https://github.com/ariahala/analytic-cylinderical-singular-set/tree/1efb3c362bdca6ea812a067a69df7b8c19cb5653) | [1efb3c362bdc.commit.ots](1efb3c362bdca6ea812a067a69df7b8c19cb5653.commit.ots) | `ae123346bda54ae7b7b6f2efd190b0337318bd8c2cae7f13e9c1554288bb5227` |

## Original article and Lean sources

The **Lean ↗** links in the current article point to this fixed source revision. The Lean files are unchanged. The earlier PDF has its own receipt because adding clickable links changes the file.

| Object | Receipt | SHA-256 of stamped bytes |
| --- | --- | --- |
| [Original PDF](https://github.com/ariahala/analytic-cylinderical-singular-set/blob/91ec21a6a68b7de28fb7e4c6a856e50d612f6f18/paper.pdf) | [91ec21a6a68b.paper.pdf.ots](91ec21a6a68b7de28fb7e4c6a856e50d612f6f18.paper.pdf.ots) | `7df2dfa89c3bc6f76c5a29463c49d19bc343ee93b8e72281eb18b4deadf5802b` |
| [Source revision 91ec21a6a68b](https://github.com/ariahala/analytic-cylinderical-singular-set/tree/91ec21a6a68b7de28fb7e4c6a856e50d612f6f18) | [91ec21a6a68b.commit.ots](91ec21a6a68b7de28fb7e4c6a856e50d612f6f18.commit.ots) | `09118ea1aebe8dc97bb62ad77c81cc2abb3a13bb228ccf2fa389839da80fb86c` |

## Verify a receipt

Use the [OpenTimestamps client](https://github.com/opentimestamps/opentimestamps-client) in a full clone of this project. The following commands run from the project root in Bash or Git Bash. They work on copies so the tracked receipts stay unchanged.

```sh
rev=fd97c17701c8649a2a03997050d19c474a189b8f
work=$(mktemp -d)
git cat-file commit "$rev" > "$work/$rev.commit"
git hash-object -t commit "$work/$rev.commit"
cp timestamps/*.ots "$work/"
ots info "$work/paper.pdf.ots"
ots info "$work/$rev.commit.ots"
```

The Git hash should equal `$rev`. Compare the SHA-256 digests with the table above. A pending attestation means a calendar accepted the commitment. Bitcoin confirmation can take several hours. Once confirmed, run the following in the same shell.

```sh
ots upgrade "$work/paper.pdf.ots"
ots upgrade "$work/$rev.commit.ots"
ots verify -f paper.pdf "$work/paper.pdf.ots"
ots verify "$work/$rev.commit.ots"
```

For either earlier article, retrieve the matching PDF and commit from Git. The example uses the original revision. Set `old=1efb3c362bdca6ea812a067a69df7b8c19cb5653` to check the first article with margin links.

```sh
old=91ec21a6a68b7de28fb7e4c6a856e50d612f6f18
git show "$old:paper.pdf" > "$work/$old.paper.pdf"
git cat-file commit "$old" > "$work/$old.commit"
ots upgrade "$work/$old.paper.pdf.ots"
ots upgrade "$work/$old.commit.ots"
ots verify "$work/$old.paper.pdf.ots"
ots verify "$work/$old.commit.ots"
```

The command-line verifier uses a synced local Bitcoin node to check the block. The [web verifier](https://opentimestamps.org/) is an alternative. A completed timestamp establishes that the committed data existed by the attested block time. It does not establish authorship or mathematical correctness.
