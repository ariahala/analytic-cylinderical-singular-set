# Higher regularity and analyticity of $C^{1,\alpha}$ singular strata

**Aria Halavati and Luca Spolaor**

[![DOI for all versions](https://zenodo.org/badge/DOI/10.5281/zenodo.25632753.svg)](https://doi.org/10.5281/zenodo.25632753)

[Read the paper (PDF)](paper.pdf) · [arXiv source (TeX)](paper.tex) · [Lean sources](LEAN/) · [Theorem A proof map](PROOF_MAP.md) · [Schauder proof map](SCHAUDER_PROOF_MAP.md) · [Install and build](INSTALL.md) · [Check the axioms](Check.lean)

How smoothly can a singular set vary near a cylindrical tangent cone? Under the hypotheses of **Theorem A** for minimal submanifolds, the singular set is locally a real-analytic graph and the tangent cylinders vary real analytically along it.

At a point $(\Phi_0(y),y)$, the tilt of the cylinder is determined by the derivative of the graph. The parameter $b_y$ describes the cross-section, which the tilt alone need not determine. The Lean proof establishes real analyticity of both maps on a smaller ball.

$$
y \longmapsto \Phi_0(y)
\qquad\text{and}\qquad
y \longmapsto \bigl(D\Phi_0(y), b_y\bigr).
$$

## What Lean proves

| Paper | Formalization |
| --- | --- |
| [Theorem A, p. 4](paper.pdf#page=4) | [Proof of the analytic upgrade](LEAN/Schauder/Analyticity/TheoremAProof.lean#L14) for a multiplicity-one stationary varifold under the stated geometric hypotheses. |
| [Proposition 2.6, p. 18](paper.pdf#page=18) | Simon’s geometric conclusions enter as explicit [hypotheses](LEAN/Schauder/Analyticity/GeometricParametrization/SimonInput/SimonData.lean#L47). These include the initial graph, unique tangent cylinders and quantitative decay. |
| [Proposition 6.9, p. 68](paper.pdf#page=68) and [Remark 8.2, p. 77](paper.pdf#page=77) | [Fixed-domain estimate for harmonic maps](LEAN/Schauder/Proposition69Proof.lean#L9), including spine traces and the [Neumann estimate](LEAN/Schauder/Remark82Proof.lean#L17). The full proof of [Theorem B, p. 6](paper.pdf#page=6) remains outside the formalization. |

## Read the proof

Start with [Figure 1.2 and §1.5 on page 7](paper.pdf#page=7). The [proof map](PROOF_MAP.md) follows the argument from the geometric coordinates through the weighted Schauder estimates to analytic traces. Its [index by proposition number](PROOF_MAP.md#results-by-number) links directly to the Lean declarations.

The [Schauder proof map](SCHAUDER_PROOF_MAP.md) follows each spectral block and explains how the estimates combine for minimal submanifolds and harmonic maps. Both maps link each result to its page in the PDF. In the other direction, the **Lean ↗** links in the margins open the corresponding declarations in the pinned source revision.

For a short route through the code, open [the conclusion](LEAN/Schauder/Analyticity/TheoremA.lean#L23-L40), then [the hypotheses and quantified statement](LEAN/Schauder/Analyticity/TheoremA.lean#L45-L61), then [the proof](LEAN/Schauder/Analyticity/TheoremAProof.lean#L14). The fields `analytic_graph` and `analytic_parameters` correspond to the two maps above.

## Build and verify

The [article source](paper.tex) includes the figures and bibliography. To build it, put the file in an empty directory and run `latexmk -pdf paper.tex`.

The [library entry point](LEAN/Schauder.lean) and [proofs](LEAN/Schauder/) live in `LEAN/`. The library name is `Schauder`, so existing code can still use `import Schauder`.

With [Git](https://git-scm.com/downloads) and [Elan](https://lean-lang.org/install/) installed, run these commands from a terminal.

```sh
git clone https://github.com/ariahala/analytic-cylinderical-singular-set.git
cd analytic-cylinderical-singular-set
lean --version
lake exe cache get
lake build
lake env lean Check.lean
```

The [installation guide](INSTALL.md) covers Windows, macOS and Linux, a smaller Tau Ceti download, the first build, and how to interpret the axiom reports. For the smaller download, follow that guide **before running Lake**.

The project uses [Lean 4.36.0](lean-toolchain), [Mathlib 4.36.0](https://github.com/leanprover-community/mathlib4/tree/v4.36.0) and [Tau Ceti](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0). The [Lake manifest](lake-manifest.json) pins the exact dependency revisions.

## Citation and timestamp

Aria Halavati and Luca Spolaor (2026). *Higher regularity and analyticity of $C^{1,\alpha}$ singular strata*. Lean 4 formalization and manuscript, version 1.0.0. Zenodo. [10.5281/zenodo.25632754](https://doi.org/10.5281/zenodo.25632754).

Use the DOI above for [v1.0.0](https://github.com/ariahala/analytic-cylinderical-singular-set/releases/tag/v1.0.0) or [10.5281/zenodo.25632753](https://doi.org/10.5281/zenodo.25632753) for the project across all versions. If you checked a different Git revision, include its commit hash.

[BibTeX file](CITATION.bib) · [Citation File Format](CITATION.cff)

```bibtex
@misc{HalavatiSpolaor2026SingularStrata,
  author       = {Halavati, Aria and Spolaor, Luca},
  title        = {Higher regularity and analyticity of {$C^{1,\alpha}$} singular strata},
  year         = {2026},
  howpublished = {Zenodo},
  note         = {Lean 4 formalization and manuscript, version v1.0.0},
  doi          = {10.5281/zenodo.25632754},
  url          = {https://doi.org/10.5281/zenodo.25632754}
}
```

The [OpenTimestamps receipt](timestamps/) covers the Git revision containing the article and Lean formalization. Follow the verification instructions there to check both.

## License

The authors’ manuscript, Lean formalization and documentation are available under the [Creative Commons Attribution 4.0 International license](LICENSE), matching the Zenodo archive. Third-party dependencies retain their own licenses.
