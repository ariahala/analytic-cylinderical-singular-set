# Weighted Schauder estimates

[Paper](paper.pdf) · [Results and Lean proofs](#results-and-lean-proofs) · [Theorem A proof map](PROOF_MAP.md) · [Build and check](INSTALL.md)

**Why do three equations need four estimates?** Two equations govern translations and degree-one modes. The third governs the complementary height $z_H$. After dividing it by $r$, the angular spectrum splits into two parts. On one part a barrier gives decay. On the other the sign changes, so the proof uses a Liouville lemma.

The article’s [Figure 2.10](paper/README.md#figure-210) compares the four arguments row by row. Read down a column to follow one mode from its equation to its trace on the spine $r=0$.

[![Figure 2.10. The four equations, the conditions selecting a solution, the lifts, the estimates for the remainders and the resulting traces.](paper/figure-210.png)](paper/README.md#figure-210)

## Results and Lean proofs

Select a **result** to read the exact passage on GitHub. **PDF** links open the corresponding page in viewers that support page navigation. The Lean links lead to the formal statements and proofs. For lemmas with a single declaration, the last column highlights a step in the argument.

| Result | PDF | Mode or step | Lean statement | Proof or related step |
| --- | ---: | --- | --- | --- |
| [Proposition 4.2](paper/README.md#proposition-42) | [44](paper.pdf#page=44) | Translations | [Statement](Schauder/Basic.lean#L103) | [Proof](Schauder/Proposition42Proof.lean#L20) |
| [Proposition 4.3](paper/README.md#proposition-43) | [47](paper.pdf#page=47) | Degree one | [Statement](Schauder/Basic.lean#L169) | [Proof](Schauder/Proposition43Proof.lean#L49) |
| [Proposition 4.4](paper/README.md#proposition-44) | [49](paper.pdf#page=49) | Superlinear modes | [Statement](Schauder/SuperlinearEstimate.lean#L124) | [Both models](Schauder/Proposition44Proof.lean#L24) |
| [Lemma 4.5](paper/README.md#lemma-45) | [49](paper.pdf#page=49) | Uniform interior estimate | [Full spectrum](Schauder/Estimates/Superlinear/Spectral/SuperlinearSpectralInterior.lean#L34) | [Finite truncations](Schauder/Estimates/Superlinear/Interior/SuperlinearInteriorEstimate.lean#L24) |
| [Remark 4.6](paper/README.md#remark-46) | [54](paper.pdf#page=54) | Sharpness of the exponent | Paper only | — |
| [Proposition 4.7](paper/README.md#proposition-47) | [54](paper.pdf#page=54) | Exceptional modes | [Statement](Schauder/ExceptionalEstimate.lean#L75) | [Proof](Schauder/Proposition47Proof.lean#L9) |
| [Lemma 4.8](paper/README.md#lemma-48) | [54](paper.pdf#page=54) | Liouville lemma | [Theorem and proof](Schauder/Estimates/Exceptional/ExceptionalLiouville.lean#L14) | [Use in decay](Schauder/Estimates/Exceptional/ExceptionalZeroTraceDecay.lean#L18) |
| [Proposition 2.10](paper/README.md#proposition-210) | [25](paper.pdf#page=25) | Minimal submanifolds | [Statement](Schauder/MinimalFixedEstimate.lean#L144) | [Proof](Schauder/Proposition210Proof.lean#L17) |
| [Lemma 2.11](paper/README.md#lemma-211) | [26](paper.pdf#page=26) | Spine localization | [Theorem and proof](Schauder/Analyticity/SpineLocalization/TangentialLocalizationEstimate.lean#L20) | [Difference quotients](Schauder/Analyticity/SpineLocalization/MollificationAndDifferences/TangentialLocalizationDifferenceEstimate.lean) |
| [Remark 8.2](paper/README.md#remark-82) | [77](paper.pdf#page=77) | Dimension-one translations | [Statement](Schauder/Basic.lean#L130) | [Proof](Schauder/Remark82Proof.lean#L17) |
| [Proposition 6.9](paper/README.md#proposition-69) | [68](paper.pdf#page=68) | Harmonic maps | [Statement](Schauder/HarmonicMapFixedEstimate.lean#L141) | [Proof](Schauder/Proposition69Proof.lean#L9) |

## How the estimates fit together

Arrows point from an estimate to the argument that uses it. Both models use the degree-one and superlinear estimates.

```mermaid
flowchart TD
    T["Translations<br/>Prop. 4.2"] --> M
    D["Degree one<br/>Prop. 4.3"] --> M
    D --> H
    I["Uniform interior bound<br/>Lemma 4.5"] --> S
    S["Superlinear<br/>Prop. 4.4"] --> C
    S --> H
    L["Liouville lemma<br/>Lemma 4.8"] --> E
    E["Exceptional<br/>Prop. 4.7"] --> C
    C["Recover conical derivatives"] --> M
    N["Neumann translations<br/>Remark 8.2"] --> H
    M["Minimal submanifolds<br/>Prop. 2.10"] --> Y["Spine localization<br/>Lemma 2.11"]
    H["Harmonic maps<br/>Prop. 6.9"]
```

Write $D=(\partial_r,D_y)$, where $y$ runs along the spine. Each estimate controls a joint Hölder norm in $(r,y)$ on the half-cylinder using the forcing and a lower-order bound on the unit cylinder. The weights on derivatives and the choice of lower-order bound depend on the mode.

### Translations

For $k\geq 2$, the source $f_0$ can be nonzero at the spine. Smooth its trace in $y$ at scale $r$ using $S_r$ and subtract the [correction](Schauder/Estimates/Translation/Trace/TranslationTraceCorrectionBounds.lean#L374)

$$
a(r,y)=\frac{r}{k-1} S_r\bigl(f_0(0,\cdot)\bigr)(y).
$$

The corrected forcing is $O(r^\alpha)$ before division by $r$. Lift the remainder radially to Euclidean space and estimate its [gradient](Schauder/Estimates/Translation/TranslationLiftedGradientEstimate.lean#L16). Multiplication by a Cartesian coordinate gives the [weighted Hessian estimate](Schauder/Estimates/Translation/TranslationWeightedHessianEstimate.lean#L100). Restoring the correction gives a $C^{1,\alpha}$ trace of $z_0$, with $\partial_r z_0(0,y)=f_0(0,y)/(k-1)$ and $rD^2z_0$ vanishing on the spine.

### Degree one

Here the [vanishing of the forcing trace](Schauder/Estimates/DegreeOne/Reduction/DegreeOneCompatibility.lean#L801) is a conclusion. The paper rules out logarithmic growth of radial averages. Lean obtains the same compatibility by testing the weak identity at shrinking scales.

For $r=|x|$, the lifted fields $W_i=x_i z_1$ satisfy a Poisson equation. Estimate the [gradients of the lifts](Schauder/Estimates/DegreeOne/Reduction/DegreeOneInteriorGradient.lean#L47) and the [Hessian of the sum](Schauder/Estimates/DegreeOne/Reduction/DegreeOneInteriorHessian.lean#L85) $\sum_i x_i W_i=r^2z_1$. [Restricting to a ray](Schauder/Estimates/DegreeOne/Reduction/DegreeOneWeightedRay.lean#L14) controls $z_1$, $rDz_1$ and $r^2D^2z_1$ using the lower-order bound on $rz_1$. Both weighted derivatives have zero trace.

### Why the complementary modes split

Set $q=z_H/r$. For an eigenvalue $\mu$ of the negative angular Jacobi operator, the [projected equation](Schauder/Estimates/FixedDomain/Minimal/Spectral/MinimalFixedCylinderProjection.lean#L95) reads

$$
r^2(\partial_{rr}+\Delta_y)q_\mu+(k+1)r\partial_r q_\mu+(k-1-\mu)q_\mu=f_\mu .
$$

Equality $\mu=k-1$ belongs to the degree-one block already treated. For the remaining modes the trace is $q_\mu(0,y)=f_\mu(0,y)/(k-1-\mu)$. The proof subtracts a smoothed lift of this value, then establishes decay of the remainder by two different arguments.

**Superlinear modes, $\mu>k-1$.** The smallest positive spectral gap exceeds $\alpha(\alpha+k)$ when $\alpha<\alpha_{\rm sp}$. This strict inequality makes the [barrier argument](Schauder/Estimates/Superlinear/Spine/SuperlinearSpineDecay.lean#L108) work. On rescaled balls, [Lemma 4.5](paper/README.md#lemma-45) controls derivatives uniformly in the angular eigenvalues. The [spectral estimate](Schauder/Estimates/Superlinear/Spectral/SuperlinearSpectralEstimate.lean#L50) restores the trace and gives the weighted bounds. The endpoint example in [Remark 4.6](paper/README.md#remark-46) explains the strict inequality.

**Exceptional modes, $\mu<k-1$.** After removing the translation subspace, only finitely many of these modes remain. They can include zero eigenfields orthogonal to translations. If the [decay bound](Schauder/Estimates/Exceptional/ExceptionalZeroTraceDecay.lean#L18) failed, rescaling would produce a nonzero solution of the homogeneous equation that is bounded on each strip $0<r<R$. [Lemma 4.8](paper/README.md#lemma-48) forces that limit to vanish. The [scalar estimate](Schauder/Estimates/Exceptional/ExceptionalScalarEstimate.lean#L59) then gives the [finite sum](Schauder/Estimates/Exceptional/ExceptionalAssembly.lean#L17).

In both cases $q$, $rDq$ and $r^2D^2q$ are controlled in angular Sobolev orders $s+2$, $s+1$ and $s$, respectively. Both weighted derivatives vanish at the spine. Boundedness of $q$ selects the admissible solution, while the right-hand side uses the weaker bound on $rq$.

## The two fixed-domain estimates

**Minimal submanifolds.** The [proof on page 57](paper/README.md#proof-of-proposition-210) first [recombines the two complementary estimates](Schauder/Estimates/FixedDomain/Minimal/Spectral/MinimalFixedHighEstimate.lean#L237). Recovering the [conical derivatives of the height](Schauder/Estimates/FixedDomain/Minimal/MinimalConeBlocks.lean#L291) and adding both low modes gives [Proposition 2.10](paper/README.md#proposition-210).

$$
\lVert Z\rVert_{\mathbb X(1/2)}
\le C\bigl(\lVert F\rVert_{\mathbb Y(1)}+\lVert Z\rVert_{\mathbb A_s^0(1)}\bigr).
$$

The last term controls the suprema of $z_H$ in $H^s$, $z_0$ and $rz_1$. [Lemma 2.11](paper/README.md#lemma-211) localizes the estimate with one factor of $(R'-R)^{-1}$ for a derivative along the spine. This is the step used in the [factorial bounds](paper/README.md#section-271) for [Theorem A](paper/README.md#theorem-a).

**Harmonic maps.** The [proof on pages 77–78](paper/README.md#proof-of-proposition-69) uses three blocks. At effective radial dimension one, $f_0(0,y)=0$ and the weak equation allow an [even lift](Schauder/Estimates/Translation/DimensionOne/EvenLiftGradient.lean#L14). Its differentiability forces the Neumann condition $\partial_r A(0,y)=0$. This explains why boundedness alone would fail for $A=r$, whose even lift is $|x|$.

The [assembly in Lean](Schauder/Estimates/FixedDomain/Harmonic/HarmonicFixedDomainAssembly.lean#L43) uses this translation estimate, the degree-one estimate at $k=1$ for rotations, and the [sphere specialization](Schauder/Proposition44Proof.lean#L18) for $h/r$. The complementary spectrum has gap $4$, so there is no exceptional block. The formalized result includes the spine traces of [Proposition 6.9](paper/README.md#proposition-69). [Lemma 6.10](paper/README.md#lemma-610) and [Theorem B](paper/README.md#theorem-b) remain outside this formalization.

After following the [installation guide](INSTALL.md), run `lake env lean Check.lean` to inspect the [axiom reports for the main estimates](Check.lean#L13-L26).
