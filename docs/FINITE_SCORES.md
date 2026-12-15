# Approximating a native likelihood with finite observations

[Physical goals](UNIVERSAL_CLIQUE.md) · [Finite array obstruction](FINITE_ARRAY.md) · [Main Lean statement](../UniversalClique/NativeScores.lean)

The manuscript uses equation (6) to recover a likelihood involving many keys from observations involving at most two ordinary keys at a time, together with synthetic keys. Lean proves a finite approximation to that conclusion. It gives a uniform bound on the number of roles and on the alphabet of each recorded score. The construction of a finite experiment from a general countable setup remains open.

## The statement to check

Read **Native** and **approximate_native** in [NativeScores.lean](../UniversalClique/NativeScores.lean). Fix a block size $t\ge 3$, a budget $C\ge 0$ and an accuracy $\varepsilon>0$. First choose $n\ge t$ ordinary roles, $D>0$ layers of $n$ synthetic roles each, and a single rounding map $r$ with finite range on nonnegative inputs. These choices work for all the following finite experiments.

There are two laws on a common sample space, reference $p$ and native $\nu$, with $\nu\ll p$. Think of $a_S$ as the public data and the keys at the roles in $S$. It can be any family of finite observations satisfying the following conditions.

- If $S\subseteq T$, knowing $a_T$ determines $a_S$.
- Each role permutation lifts to a permutation of the sample space preserving both laws. It transports the partitions induced by the observations. The output labels themselves may change. See [Symmetric](../UniversalClique/ScoreEquivariance.lean).
- Given $a_U$ for an ordinary block $U$, revealing the remaining ordinary keys does not change the reference conditional law of the observation on $U$ and all synthetic roles. [IndependentProbes](../UniversalClique/FibreProjection.lean) tests this on every real function of that observation, at every positive reference atom.
- For every $S$, the divergence of the two laws of $a_S$ is at most $C|S|^2$ nats, with the native law first.

Write $\ell_S$ for the likelihood of $a_S$ under $\nu$ relative to $p$. For every ordinary $t$-set $B$, there is a predictor $f_B$ satisfying

$$
\mathbb E_p |\ell_B-f_B|\le\varepsilon.
$$

Its inputs are the rounded likelihoods $r(\ell_S)$ where the ordinary part of $S$ lies in $B$ and has size at most two. The synthetic part is unrestricted. [Visible](../UniversalClique/ScoreRoles.lean) and [view](../UniversalClique/ScoreDisplay.lean) specify exactly these coordinates. All other slots contain the constant zero. [Reads](../UniversalClique/FiniteScore.lean) says that equal inputs give equal predictions. The predictor may depend on the experiment and on $B$.

## How the finite proof works

1. Change $p$ by the likelihood for all ordinary keys. The resulting law $q$ has divergence at most $Cn^2$. Under $q$, a joint test of $\ell_B$ and the visible scores has the same expectation as under $\ell_B p$. [FibreTilt](../UniversalClique/FibreTilt.lean) proves the normalization and cost identities. [FibreProjection](../UniversalClique/FibreProjection.lean) proves the test identity by conditioning on ordinary keys.
2. Clip $\ell_B/K$ at one and round it down on a fixed grid. Call this bounded score $X_B$. At depth $d$, predict it by its reference conditional mean from rounded scores visible using the first $d$ synthetic layers. Subtract this predictor to obtain $u_B$. The [squared norm of the predictor](../UniversalClique/FiniteScore.lean) increases by the mean square change at each step and stays in $[0,1]$.
3. Choose a [cubic packing](../UniversalClique/Packing.lean) of $N$ blocks meeting pairwise in at most two roles. [ScoreLength](../UniversalClique/ScoreLength.lean) selects a common depth where the square root of every energy increment is at most $1/(N2^N)$. To test $u_B$ against other factors, swap ordinary roles outside $B$ with a fresh synthetic layer. This fixes $u_B$ and makes the other factors visible at the next depth.
4. [PackedScores](../UniversalClique/PackedScores.lean) uses these swaps to bound the reference expectation of $\prod_B(1+c u_B)$ by two. If every residual has mean at least $\delta$ under $q$, the [logarithmic test](../UniversalClique/FiniteProductTest.lean) gives

$$
N(c\delta-2c^2)\le D(q\Vert p)+1\le Cn^2+1.
$$

For a small fixed positive $c$ this contradicts a sufficiently large cubic packing. At least one block therefore has a small residual mean under $q$. The proof uses a bound on one product moment, avoiding a claim of exact conditional independence at finite depth.

5. [RoundedGain](../UniversalClique/RoundedGain.lean) converts this into a bound on residual variance for the clipped score before rounding. [FinitePrediction](../UniversalClique/FinitePrediction.lean) pays for the tail using the block divergence. [ScoreExperiment](../UniversalClique/ScoreExperiment.lean) transports the good predictor to every block of size $t$. [ScoreApproximation](../UniversalClique/ScoreApproximation.lean) combines the estimates.

## Where the transfer still needs work

The first application would sample distinct indices uniformly and include the public data and the sampled indices in every observation. The intended native law uses the genuine keys. The reference draws their marginals independently given those public data. [KeyCorrelation](../UniversalClique/KeyCorrelation.lean) already bounds total correlation in bits. One still has to connect it to the observed KL in nats, construct the symmetric experiment, and handle the countable alphabets allowed by [Setup](../UniversalClique/Setup.lean). Any finite truncation must preserve or control the changes in privacy, costs and decoding.

The predictor bound is under the reference law. The later argument must control changes of law involving messages, preserve one common decoder kernel while revealing outside keys, and approximate the native array by a law with the required vertex and edge structure. These are the roles of (7)–(11). In particular an error small under the reference need not be small after an arbitrary change of law. [FiniteTransfer](../UniversalClique/Transfer.lean) records the required simultaneous conclusion.
