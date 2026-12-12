# Proof map

[Paper](paper.pdf) · [Schauder proof map](SCHAUDER_PROOF_MAP.md) · [Results by number](#results-by-number) · [Build instructions](INSTALL.md) · [Lean checks](Check.lean)

**How do tangent cylinders vary along the singular set?**

The graph of the singular set determines the tilt of each cylinder. When nearby minimal links form a nontrivial family, the cross-section carries additional information. In [Theorem A, p. 4](paper.pdf#page=4), the [Lean proof](LEAN/Schauder/Analyticity/TheoremAProof.lean#L14) shows that both the graphing function $\Phi_0$ and the full parameter map
$y \mapsto (D\Phi_0(y), b_y)$ are real analytic on a smaller ball.

## Where the proof begins

The [formal statement](LEAN/Schauder/Analyticity/TheoremA.lean#L45-L61) separates the model cone from the particular surface. For a minimal cone with [integrable degree-one Jacobi fields](LEAN/Schauder/Analyticity/Foundations/StandingHypotheses/LinkModel.lean#L43), Lean constructs a normalized analytic family of nearby minimal links. For fixed constants in Simon’s estimates, the smallness threshold for the excess is uniform over the admissible multiplicity-one stationary varifolds.

**Simon’s cylindrical theorem ([Proposition 2.6, p. 18](paper.pdf#page=18)) is an input.** Along with [initial closeness](LEAN/Schauder/Analyticity/GeometricParametrization/SimonInput/SimonData.lean#L38), the proof assumes [`SimonData`](LEAN/Schauder/Analyticity/GeometricParametrization/SimonInput/SimonData.lean#L47). This gives a $C^{1,\sigma}$ graph of the density stratum, unique tangent cylinders with Hölder continuous parameters, power decay of the excess, and annular graph estimates away from the stratum.

The [conclusion](LEAN/Schauder/Analyticity/TheoremA.lean#L23-L40) concerns the **same** graph and cylinder parameters. It also identifies the graph locally with the entire singular set.

## From geometry to analyticity

Arrows indicate how the results enter the argument. Compare [Figure 1.2, p. 7](paper.pdf#page=7). Each result in the diagram appears in the [linked index](#results-by-number).

```mermaid
flowchart TD
    links["Analytic family of minimal links<br/>Lemma 3.1"] --> slice
    simon(["Simon data · assumed<br/>Proposition 2.6"]) --> slice
    slice["Nonlinear slice and initial bounds<br/>Lemma 2.7 and Corollary 2.8"] --> system
    system["Projected equations and analytic source<br/>Proposition 2.9"] --> bounds
    blocks["Four spectral estimates<br/>Propositions 4.2, 4.3, 4.4 and 4.7"] --> fixed
    fixed["Fixed-domain estimate<br/>Proposition 2.10"] --> localize
    localize["Localization along the spine<br/>Lemma 2.11"] --> bounds
    bounds["Factorial bounds for tangential derivatives<br/>Section 2.7.1"] --> traces
    traces["Analytic traces and recovery of the link<br/>Section 2.7.2"] --> result
    result(["Theorem A · Analytic cylindrical strata"])
```

**1. Choose coordinates on each slice.** At radius $r$ and spine point $y$, write the surface using a translation $A$, a nearby minimal link with parameter $B$, and a residual normal height $h$. The [annular covering argument](LEAN/Schauder/Analyticity/GeometricParametrization/AnnularCoverage/SimonAnnulusUniformMass.lean#L60) ensures that these coordinates cover the regular part near the origin. The initial estimates control all three fields together.

**2. Estimate derivatives along the spine.** Stationarity gives three projected equations. The nonlinear source $Q$ is analytic and satisfies $Q(0)=DQ(0)=0$. Splitting the complementary modes into superlinear and exceptional modes gives [four linear estimates](SCHAUDER_PROOF_MAP.md). Their combination controls the solution on a smaller cylinder. Localization costs just one factor of $(R'-R)^{-1}$ per tangential derivative, so Cauchy majorization gives a [factorial bound](LEAN/Schauder/Analyticity/Deduction/SpineTraces/SimonUnitAnalyticTracesFromFactorials.lean#L84) of the form $C L^m m!$ for derivatives of order $m$.

**3. Recover the actual tangent cylinder.** The four traces of $A$, $\partial_r A$, $B$ and $h/r$ at $r=0$ are analytic in $y$. The first is $\Phi_0$. The other three describe a horizontal section of the tangent cylinder. A tilt distorts this section, so the trace of $B$ can differ from $b_y$. The proof undoes the distortion using $D\Phi_0(y)$ and recovers $b_y$ from [finitely many polynomial area moments](LEAN/Schauder/Analyticity/Deduction/TangentCylinderRecovery/SimonTiltedLabelAnalytic.lean#L99) of the resulting link. [Figure 2.12, p. 30](paper.pdf#page=30) illustrates this step.

## Results by number

Each result links to its first page in the PDF. If GitHub opens the paper at the beginning, use the page number shown in the link. The second column links to the corresponding Lean declarations.

For the proof of each estimate, see the [Schauder proof map](SCHAUDER_PROOF_MAP.md#results-and-lean-proofs).

| Result in the paper | Lean entry point |
| --- | --- |
| [Theorem A, p. 4](paper.pdf#page=4) | [Statement](LEAN/Schauder/Analyticity/TheoremA.lean#L57) · [Proof from Simon data](LEAN/Schauder/Analyticity/TheoremAProof.lean#L14) |
| [Proposition 2.6, p. 18](paper.pdf#page=18) | [Geometric hypotheses supplied to Lean](LEAN/Schauder/Analyticity/GeometricParametrization/SimonInput/SimonData.lean#L47) |
| [Lemma 2.7, p. 20](paper.pdf#page=20) | [Restricted support identity from Simon data](LEAN/Schauder/Analyticity/GeometricParametrization/InitialMixedControl/SimonSliceFromAnnularCoverage.lean#L16) |
| [Corollary 2.8, p. 22](paper.pdf#page=22) | [Initial mixed bounds and spine traces](LEAN/Schauder/Analyticity/GeometricParametrization/InitialMixedControl/SimonSliceFromAnnularCoverage.lean#L48) |
| [Proposition 2.9, p. 24](paper.pdf#page=24) | [System on the unit cylinder](LEAN/Schauder/Analyticity/ProjectedSystem/StationarySystem/SimonStationaryTangentialSystemSource.lean#L33) · [Analytic source](LEAN/Schauder/Analyticity/ProjectedSystem/JointAnalyticSource/SimonAnalyticMixedSource.lean#L73) |
| [Proposition 2.10, p. 25](paper.pdf#page=25) | [Fixed-domain estimate for minimal submanifolds](LEAN/Schauder/Proposition210Proof.lean#L17) |
| [Lemma 2.11, p. 26](paper.pdf#page=26) | [Localization in the spine variables](LEAN/Schauder/Analyticity/SpineLocalization/TangentialLocalizationEstimate.lean#L20) |
| [Section 2.7.1, p. 27](paper.pdf#page=27) | [Factorial bounds on the stationary slice](LEAN/Schauder/Analyticity/Deduction/StationaryFactorialBounds/SimonStationaryTangentialPhysicalFactorial.lean#L17) |
| [Section 2.7.2, p. 29](paper.pdf#page=29) | [Analytic traces](LEAN/Schauder/Analyticity/Deduction/SpineTraces/SimonUnitAnalyticTracesFromFactorials.lean#L108) · [Recovery of the link parameter](LEAN/Schauder/Analyticity/Deduction/TangentCylinderRecovery/SimonTiltedLabelAnalytic.lean#L99) |
| [Lemma 3.1, p. 34](paper.pdf#page=34) | [Analytic family of minimal links](LEAN/Schauder/Analyticity/GeometricParametrization/LinkFamily/AnalyticCharts/LinkFamilyAnalyticMinimalLinks.lean#L29) · [Normalized analytic family of minimal links](LEAN/Schauder/Analyticity/GeometricParametrization/LinkFamily/AnalyticCharts/LinkFamilyTheoremA.lean#L98) |
| [Lemma 4.1, p. 42](paper.pdf#page=42) | [Analytic area density](LEAN/Schauder/Analyticity/ProjectedSystem/AreaVariation/SimonSliceEuclideanJetDensity.lean#L41) · [Second variation](LEAN/Schauder/Analyticity/ProjectedSystem/AreaVariation/SimonCompactJacobiArea.lean#L64) |
| [Proposition 4.2, p. 44](paper.pdf#page=44) | [Translation modes](LEAN/Schauder/Proposition42Proof.lean#L20) |
| [Proposition 4.3, p. 47](paper.pdf#page=47) | [Degree-one modes](LEAN/Schauder/Proposition43Proof.lean#L49) |
| [Proposition 4.4, p. 49](paper.pdf#page=49) | [Superlinear modes for both models](LEAN/Schauder/Proposition44Proof.lean#L24) |
| [Lemma 4.5, p. 49](paper.pdf#page=49) | [Uniform interior estimate on the full spectrum](LEAN/Schauder/Estimates/Superlinear/Spectral/SuperlinearSpectralInterior.lean#L34) |
| [Remark 4.6, p. 54](paper.pdf#page=54) | Spectral endpoint example in the paper |
| [Proposition 4.7, p. 54](paper.pdf#page=54) | [Exceptional modes](LEAN/Schauder/Proposition47Proof.lean#L9) |
| [Lemma 4.8, p. 54](paper.pdf#page=54) | [Liouville lemma for bounded strips](LEAN/Schauder/Estimates/Exceptional/ExceptionalLiouville.lean#L14) |
| [Proposition 6.9, p. 68](paper.pdf#page=68) | [Fixed-domain estimate for harmonic maps](LEAN/Schauder/Proposition69Proof.lean#L9) |
| [Remark 8.2, p. 77](paper.pdf#page=77) | [Translation estimate in radial dimension one](LEAN/Schauder/Remark82Proof.lean#L17) |

## Harmonic maps and further results

For harmonic maps, the translation equation has effective radial dimension one. On the unit interval, the bounded function $A(r)=r$ illustrates why a condition at the spine matters. Its even extension is $|x|$, whose second derivative has a point mass at zero. The weak equation in [Proposition 6.9, p. 68](paper.pdf#page=68) rules out this behavior. The formalized estimate includes the Neumann trace $\partial_r A(0,y)=0$.

The harmonic-map localization lemma ([Lemma 6.10, p. 69](paper.pdf#page=69)) and [Theorem B, p. 6](paper.pdf#page=6) remain outside the formalization. The same holds for the additional conormal regularity in [Proposition 2.12, p. 32](paper.pdf#page=32) and the extensions A′ and B′ in [Section 10, p. 79](paper.pdf#page=79).
