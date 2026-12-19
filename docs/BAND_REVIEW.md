# Constant ceilings for bounded arity

**Statement review · pending** · [Original definitions and R1–R6](REVIEW_GUIDE.md) · [Verification record](../verification/band_2026_12_20/STATUS.md)

How large a lower bound on the maximum share can the specified inequalities certify? For a fixed arity, the answer is bounded by a constant on every access structure whose uncertain coalition sizes lie in a band of bounded width. A counting theorem of Korshunov gives such a band for almost all labelled structures.

**Lean proves the band theorem unconditionally.** It proves the almost-all conclusion with the counting theorem as an explicit input. The counting theorem itself remains external.

You can review the six items below without reading the proofs. Each Lean source link opens a definition or theorem statement. The namespace is `BoundedArity.Band` unless the linked file specifies `BoundedArity`.

| Result | Statement | Review |
| --- | --- | --- |
| R7 | An explicit witness gives a constant ceiling on a band | [V1](#v1), [V2](#v2), [V3](#v3) |
| R8 | The same witness handles finite and countable validity and every field | [V4](#v4) |
| R9 | One event of limiting fraction one works for all arities and fields, conditional on the slice count | [V5](#v5) |
| R10 | A second table has exact one-bit local models | [V6](#v6) |

<a id="v1"></a>
## V1. Which access structures qualify?

Take a proper monotone access structure $\Gamma$ on $n$ labelled participants. The empty set is private and the full set is authorised. Write $U\in\Gamma$ for authorisation. The predicate [`OnBand`](../BoundedArity/Band/Profile.lean#L28) means

```math
1\le\ell\le u\le n,\qquad
|U|<\ell\ \Longrightarrow\ U\notin\Gamma,\qquad
|U|>u\ \Longrightarrow\ U\in\Gamma.
```

Both endpoints belong to the interval. Within it the band condition adds no restrictions to the access structure axioms. The width is $w=u-\ell$, so there are $w+1$ possible sizes inside it. Width zero is allowed.

**Check** the strict inequalities at both ends. For example, on the band $[2,3]$ a pair may already be authorised and a triple may still be private.

<a id="v2"></a>
## V2. What does the bound say?

Let $F$ be a formal entropy table on the participants and a secret index $s$. Use the [whole-table polymatroid and access conditions](../BoundedArity/FormalTable.lean#L293) from the linear result. In particular $F(\{s\})=1$ and adjoining $s$ to $U$ increases its value by one precisely when $U$ is private.

Minimise the largest **physical** singleton over all feasible tables, taking the infimum. For finite-alphabet validity write this value as $R_r^{\rm fin}(\Gamma)$. For $r\ge3$, [`band_ceiling`](../BoundedArity/Band/Endpoints.lean#L41) gives

```math
R_r^{\rm fin}(\Gamma)
=\inf_{F\ {\rm feasible}}\max_{p\in P}F(\{p\})
\ \le\ B(r,w),\qquad B(r,w)=1+2^r(2^r+1)^w.
```

```lean
theorem band_ceiling (hr : 3 ≤ r) (hband : OnBand Γ lo hi) :
    finiteRelaxationValue r Γ ≤ (ceiling r (hi-lo) : ℝ)
```

The parameters $P,\Gamma,r,\ell,u$ are implicit here. [`band_ceiling_any_arity`](../BoundedArity/Band/Endpoints.lean#L51) uses $B(\max(3,r),w)$ for the finite formulation at arbitrary arity.

**Check** the direction of the inequality. It limits a lower-bound method. Real schemes must meet additional compatibility requirements across all coalitions. No upper bound on their share sizes follows.

<a id="v3"></a>
## V3. Which table is fixed?

Set $b=2^r$ and $B=B(r,u-\ell)$. The [profile](../BoundedArity/Band/Profile.lean#L19) and [table](../BoundedArity/Band/Profile.lean#L35) are

```math
f(j)=
\begin{cases}
Bj & j<\ell,\\
B\ell-(b+1)^{u-j} & \ell\le j\le u,\\
B\ell & j>u,
\end{cases}
\qquad
\begin{aligned}
F(U)&=f(|U|),\\
F(U\cup\{s\})&=f(|U|)+\mathbf 1_{\{U\notin\Gamma\}} .
\end{aligned}
```

Here $U$ contains only participants. Lean uses `none` for the secret and `some p` for a participant. The table is first defined over natural numbers, then cast to reals. [`codimension_le_capacity`](../BoundedArity/Band/Profile.lean#L45) rules out truncation in the middle subtraction.

[`band_witness`](../BoundedArity/Band/Endpoints.lean#L31) checks this **one table** for the given structure, band and arity. Then choose a field, an inequality and up to $r$ groups. Groups may overlap, repeat, be empty or contain $s$. All unions within one test use one common local model. Different tests may use different models.

**Four-participant example.** Return to the structure in V1. For $r=3$ and $[\ell,u]=[2,3]$ we have $B=73$ and $f(2)=137$. Both pairs $\{3,4\}$ and $\{1,2\}$ have value 137. Adjoining the secret leaves the authorised pair at 137 and takes the private pair to 138. See the [checked example](../BoundedArity/Band/Example.lean#L29) for related grouped values.

**Check** the order of choices. A table selected after seeing a test would give a weaker claim.

<a id="v4"></a>
## V4. Which validity conditions apply?

Both versions use real homogeneous linear inequalities on joint entropies of all subcollections of the groups. Each test reads an entry of $F$ at the union of the corresponding groups. The validity domain specifies which inequalities are imposed.

| Quantity | Validity domain | Lean definition |
| --- | --- | --- |
| $R_r^{\rm fin}$ | All finite-alphabet laws | [`finiteRelaxationValue`](../BoundedArity/Band/Relaxation.lean#L61) |
| $R_r$ | All countable-alphabet laws with finite full joint entropy | [`relaxationValue`](../BoundedArity/RelaxationCeiling.lean#L75) |
| $R_{r,K}^{\rm fin}$ | Finite validity plus all homogeneous $K$-rank inequalities | [`finiteRankRelaxationValue`](../BoundedArity/Band/Ceiling.lean#L113) |
| $R_{r,K}$ | Countable validity plus the same $K$-rank constraints | [`rankRelaxationValue`](../BoundedArity/RelaxationCeiling.lean#L85) |

Every inequality valid on the countable domain is valid on its finite subdomain. Thus a table passing the finite-validity tests passes both sets. See [`ValidFiniteInformation` and `FiniteFeasibleAtArity`](../BoundedArity/Band/Relaxation.lean#L19) and [`ValidInformation` and `ValidRank`](../BoundedArity/InformationInequalities.lean#L30).

[`band_countable_ceiling`](../BoundedArity/Band/Endpoints.lean#L46) and [`band_rank_ceilings`](../BoundedArity/Band/Endpoints.lean#L60) give the same $B(r,w)$ in the other three cases. The field may be finite or infinite. At a small field the proof may realise a positive multiple of a projection. Homogeneity makes that sufficient.

**Check** that each rank objective holds $K$ fixed when taking its infimum. The witness itself works for all $K$ simultaneously.

<a id="v5"></a>
## V5. What does almost all mean?

Give equal weight to each proper upward-closed family of subsets of the labelled set $[n]$. Isomorphic families on different labels can be distinct points. [`LabeledPopulation`](../BoundedArity/Band/TypicalPopulation.lean#L21) counts each family once. [`populationEquiv`](../BoundedArity/Band/TypicalPopulation.lean#L67) identifies this population with all access structures on `Fin n`. For $n>0$, [`populationFraction`](../BoundedArity/Band/TypicalPopulation.lean#L89) divides the number satisfying a predicate by the size of that population.

Put $h=\lfloor n/2\rfloor$. The external input is that the fraction in the following band tends to one.

| $n$ | Band | Width | Ceiling for $r=3$ |
| --- | --- | --- | --- |
| Even | $[h-1,h+1]$ | 2 | 649 |
| Odd | $[h-1,h+2]$ | 3 | 5,833 |

The boundaries in this table apply for $n\ge4$. The finitely many initial values cannot affect the limit. The constants are checked in [`arity_three_constants`](../BoundedArity/Band/Example.lean#L36).

**Two formulations of the counting input.** [`KorshunovInput`](../BoundedArity/Band/TypicalReduction.lean#L29) uses proper access structures. Alternatively [`sliceFraction`](../BoundedArity/Band/Slices.lean#L33) uses **all** monotone Boolean functions, including the two constant functions. [`sliceFraction_le`](../BoundedArity/Band/Slices.lean#L40) checks the change of population. For $n\ge4$ every family in the slice is already proper, so restricting to proper families preserves the numerator and reduces the denominator.

The exact slice convention is in [Beimel and Farràs, Definition 3.1 and Theorem 3.2](https://eprint.iacr.org/2020/664.pdf#page=16), citing Korshunov. Either counting input suffices on its own. Lean leaves the concentration theorem itself as a hypothesis.

**What Lean proves.** For fixed $r\ge3$ the [original endpoint](../BoundedArity/Band/Endpoints.lean#L72) reads

```lean
theorem almost_all_ceiling (r : ℕ) (hr : 3 ≤ r) (hK : KorshunovInput) :
    Tendsto (fun n => populationFraction n (fun Γ =>
      finiteRelaxationValue r Γ ≤ (ceiling r 3 : ℝ))) atTop (𝓝 1)
```

[`almost_all_ceiling_by_parity`](../BoundedArity/Band/Endpoints.lean#L66) retains the exponent two at even sizes. [`almost_all_any_arity`](../BoundedArity/Band/Endpoints.lean#L77) covers the smaller arities using $\max(3,r)$.

The stronger [`SimultaneousCeilings Γ 3`](../BoundedArity/Band/Simultaneous.lean#L26) means that **for every** $r\ge3$, both information objectives and their rank strengthenings over **every** field are at most $B(r,3)$. For every $n\ge4$ the following [finite comparison](../BoundedArity/Band/Simultaneous.lean#L54) holds without any counting hypothesis.

```math
\text{sliceFraction}(n)
\le \Pr_{\Gamma}\!\left[
  \forall r\ge3,\ \forall K,\quad
  \max\{R_r^{\rm fin}(\Gamma),R_r(\Gamma),R_{r,K}^{\rm fin}(\Gamma),R_{r,K}(\Gamma)\}
  \le 1+2^r(2^r+1)^3
\right].
```

Thus the probability on the right tends to one [if the left side does](../BoundedArity/Band/Simultaneous.lean#L66). The same conclusion [follows from `KorshunovInput`](../BoundedArity/Band/Simultaneous.lean#L59). The set of good structures works for all arities because being in the band is independent of $r$. The constant and the witness may depend on $r$.

**Check** the population, the endpoint conventions and the position of the quantifiers inside the event. The limit input makes no mention of entropy, inequalities, fields or witnesses.

<a id="v6"></a>
## V6. What is exact for a one-bit secret?

The [second table](../BoundedArity/Band/BitModel.lean#L21) multiplies the physical profile by $r+1$ and leaves the secret correction unchanged.

```math
F_{\rm bit}(U)=(r+1)f(|U|),\qquad
F_{\rm bit}(U\cup\{s\})=(r+1)f(|U|)+\mathbf 1_{\{U\notin\Gamma\}}.
```

For any one grouping of at most $r$ physical sets and any field $K$, [`band_bit_model`](../BoundedArity/Band/Endpoints.lean#L96) supplies [one nonzero secret vector](../BoundedArity/Band/BitModel.lean#L35) and subspaces that work for all the unions in that test. A union is authorised exactly when its span contains the vector.

Over the binary field, [`BitModel.uniformBitWitness`](../BoundedArity/Band/BitModel.lean#L211) uses one uniform random linear functional to produce a fair bit and all the observations in the test. [`band_bit_entropy`](../BoundedArity/Band/Endpoints.lean#L113) gives the exact entropy table for a grouping, including groups that contain the secret. Each [physical singleton](../BoundedArity/Band/Endpoints.lean#L118) is at most $(r+1)B(r,w)$.

**Check** where the common randomness is required. A single test gets a single law. The theorem allows different laws for different groupings. This is a local representation result.

## Verification and scope

[`BandAudit.lean`](../BandAudit.lean) checks the coverage of the new source files and the axioms of their theorem declarations. [`AxiomAudit.lean`](../AxiomAudit.lean) prints selected types and their axioms. The [verification script](../scripts/verify.sh) also audits the full project and replays the proofs in a fresh Lean kernel environment.

A theorem taking `hK : KorshunovInput` can pass all these checks. An explicit hypothesis is part of the mathematical statement. No proof of that hypothesis has been added as an axiom. The comparison with actual one-bit schemes and the sharper one-bit construction in the manuscript's appendix are outside these results.
