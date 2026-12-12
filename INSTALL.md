# Build and check the Lean proofs

[Overview](README.md) · [Theorem A proof map](PROOF_MAP.md) · [Schauder proof map](SCHAUDER_PROOF_MAP.md) · [Paper](paper.pdf)

To read the mathematics, start with [§1.4, p. 7](paper.pdf#page=7) and the [proof map](PROOF_MAP.md). To check the formalization on your computer, follow the steps below. The first build needs an internet connection and space for the Lean toolchain, the libraries and their compiled files. Later builds reuse those files.

## 1. Install Git and Elan

[Git](https://git-scm.com/downloads) downloads the source code. [Elan](https://lean-lang.org/install/) selects the project's version of Lean, which includes the package manager **Lake**.

- **macOS or Linux** — Follow the [Lean installation guide](https://lean-lang.org/install/) for your platform. Use Terminal for the commands below.
- **Windows** — Install Git for Windows and follow the Windows instructions in the same guide. Use PowerShell and choose a short parent directory such as `C:\src` to leave room for long module names. If you prefer WSL, install Git and Elan inside Linux and keep the checkout there.

Open a new terminal and confirm that both programs are available.

```sh
git --version
elan --version
```

## 2. Get the project

```sh
git clone https://github.com/ariahala/analytic-cylinderical-singular-set.git
cd analytic-cylinderical-singular-set
lean --version
```

Run all remaining commands in this directory, alongside [lean-toolchain](lean-toolchain) and [lakefile.toml](lakefile.toml). On first use, Elan downloads the requested compiler. The version should be **4.36.0**. If Elan asks you to install the toolchain explicitly, run `elan toolchain install leanprover/lean4:v4.36.0` and try again.

| Component | Pinned version |
| --- | --- |
| [Lean](https://github.com/leanprover/lean4/releases/tag/v4.36.0) | `leanprover/lean4:v4.36.0` |
| [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) | `v4.36.0` at `fc4f59e577fe` |
| [Tau Ceti](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0) | `d91980bdc255` |

[lake-manifest.json](lake-manifest.json) records the full revisions of every dependency. Keep it unchanged to reproduce this version. Running `lake update` can change the revisions.

## 3. Download dependencies and build

**Standard setup.** Lake fetches the packages into `.lake/packages/`. The first command downloads precompiled Mathlib files to save time. The second builds the [Schauder library](LEAN/Schauder.lean) and any dependencies that still need compilation.

```sh
lake exe cache get
lake build
```

Wait for the build to finish successfully before proceeding. A first build can take considerable time even with Mathlib cached. If the cache service is unreachable, run `lake build` directly. Compiling from source still requires access to the dependency repositories.

<details>
<summary>Optional smaller Tau Ceti download on a fresh clone</summary>

Choose this route **before the first Lake command** if you want to reduce the size of the Tau Ceti checkout. It requires Python 3 and a recent Git with sparse checkout support.

```sh
python3 prepare-tauceti.py
lake exe cache get
lake --no-cache build
```

On Windows, use `py -3 prepare-tauceti.py` if Python is installed through the Python launcher.

The [helper](prepare-tauceti.py) fetches the pinned commit and checks out the source modules listed in [TauCeti.imports](TauCeti.imports). It leaves any existing Tau Ceti checkout intact. If a later change requires other modules, expand the checkout and rebuild.

```sh
git -C .lake/packages/TauCeti sparse-checkout disable
lake build
```

</details>

## 4. Inspect the proofs and axioms

```sh
lake env lean Check.lean
```

[Check.lean](Check.lean) prints the statement of Theorem A, including its hypotheses, then asks Lean to list the axioms used by selected proofs. For the main result, look for a line like this. The order of the names may vary.

```text
'Schauder.Analyticity.theoremA_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are standard Lean axioms. An unexpected `sorryAx` would indicate reliance on an admitted step. Read the output even if the command exits successfully. The diagnostic reports dependencies without enforcing a list of allowed axioms.

**Mathematical hypotheses are separate.** In [the statement of Theorem A](LEAN/Schauder/Analyticity/TheoremA.lean), read `theoremAFromSimon` alongside [SimonData](LEAN/Schauder/Analyticity/GeometricParametrization/SimonInput/SimonData.lean). The proof assumes the geometric conclusions of Proposition 2.6. These enter as hypotheses, so they do not appear in the axiom list. The [proof map](PROOF_MAP.md) describes the scope of the harmonic-map results.

## 5. Explore an individual file

In [VS Code](https://code.visualstudio.com/), install the [Lean 4 extension](https://marketplace.visualstudio.com/items?itemName=leanprover.lean4) and use **File → Open Folder** to open the repository root. Open [TheoremAProof.lean](LEAN/Schauder/Analyticity/TheoremAProof.lean), place the cursor inside the proof and watch the goals in the Lean Infoview. Use **Go to Definition** on a lemma name to follow the argument.

Lake uses `LEAN/` as its source directory. To check this file after building its imports, pass the same root to Lean with `-R LEAN`. This preserves the module name `Schauder.Analyticity.TheoremAProof`.

```sh
lake env lean -R LEAN LEAN/Schauder/Analyticity/TheoremAProof.lean
```

## Troubleshooting

| Symptom | What to do |
| --- | --- |
| `lean` or `lake` is missing | Reopen the terminal after installation. Run `elan show` in the project directory and check that Elan's bin directory is on your PATH. |
| The compiler version differs | Check that the current folder contains `lean-toolchain`. Run `elan show` to identify any local toolchain override. |
| Git cannot fetch a package | Check access to the repository URL in the error. Retry the build after the connection recovers. |
| Lean cannot find an import or an `.olean` file | Run `lake build` from the root, fix the first reported error, then retry with `lake env lean`. In VS Code, restart the Lean server after a successful build. |
| The build stops for lack of resources | Check free disk space and memory. Close other large applications and rerun `lake build` to reuse completed work. |
