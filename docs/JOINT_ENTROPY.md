# Joint entropy and dealer randomness for a fair bit

[Main statements](../UniversalClique/JointLowerBound.lean) · [Expanded checks](../CliqueAudit.lean) · [Original result](UNIVERSAL_CLIQUE.md)

For every natural number $c$, every sufficiently large $N$ and every perfect deal for `jointFamily N`, the two conclusions are

- `jointLowerBound` gives $H(X_1,\ldots,X_N)>cN^2$ bits.
- `dealerLowerBound` gives $H(R)>cN^2$ bits for every discrete input $R$ from which the dealer, given $S$, generates the shares.

The same new family works for both results. The proof uses the total marginal entropy bound on the original family. It leaves the joint entropy of that original family unresolved.

## Short statement review

1. [JointFamily.lean](../UniversalClique/JointFamily.lean) gives `card_jointPeople` and `jointFamily_correct`. There are exactly $N$ participants and the rule is a proper monotone access structure for all sufficiently large $N$. A block on $6n$ participants uses the original rule at size $n$. For general $N$, take $n=\lfloor N/6\rfloor$ and let each of the remaining participants qualify alone.
2. [JointGreedy.lean](../UniversalClique/JointGreedy.lean) defines `Deal.joint` as the entropy of the law of the full labelled tuple of shares. This counts shared information once. It excludes unused dealer randomness. The original definition of a [perfect deal](../UniversalClique/Scheme.lean) applies unchanged.
3. [DealerEntropy.lean](../UniversalClique/DealerEntropy.lean) defines `Deal.Generates`. One deterministic function of the secret and $R$ must give all shares on every supported outcome. An independent random tape satisfies this condition when it contains all randomness used by the dealer. The bound also applies if $R$ is correlated with the secret. The quantity measured is the Shannon entropy of a discrete variable. There is no running-time claim.

## Why the reduction works

Take any proper access structure on $n>0$ labelled players for which every perfect deal has sum of individual share entropies greater than the integer $b$. The [general theorem](../UniversalClique/JointGreedy.lean) proves a joint entropy lower bound of at least $b$ on a new rule with $6n$ players.

**Selecting a copy.** Use $2n$ data positions and a pair of controls for each position. Each set $A$ of fewer than $n$ data positions determines a pattern $C_A$ containing one control from each pair according to membership in $A$. Assign the original players, in code order, to the first $n$ unused data positions. Write $B_A$ for these positions. The [new rule](../UniversalClique/JointLift.lean) is the upward closure of all coalitions

$$
A\cup C_A\cup T
$$

where $T\subseteq B_A$ qualifies in the assigned copy. The only control pattern contained in $C_A$ is $C_A$ itself. Thus the rule on exactly these coalitions agrees in both directions with the original rule. In particular $A\cup C_A$ alone is unauthorised.

**Conditioning.** Fix a positive-probability value of $Z=(X_A,X_{C_A})$. The secret stays fair. An unauthorised subcoalition of the copy stays private because its joint view with $Z$ was private. An authorised one can hardwire the fixed value into its decoder. Thus [each conditional deal](../UniversalClique/JointCopy.lean) is perfect. The index of a large share might depend on the value of $Z$. To avoid that problem, first sum over the players and then average over $Z$. The [discrete chain rule](../UniversalClique/JointCondition.lean) and submodularity give

$$
\sum_{i\in B_A} H(X_i\mid X_A)
\geq \sum_{i\in B_A} H(X_i\mid Z)\geq b.
$$

**Growing the set.** At least one unused position adds at least $b/n$ bits of joint entropy. Starting from the empty set, repeat $n$ times. The chain rule gives at least $b$ bits in the resulting data tuple alone. If the full joint entropy is infinite the claim holds immediately. Otherwise the proof discards any unused randomness before taking differences of finite entropies.

Finally apply the original `averageLowerBound` with constant $144c+1$. For $n=\lfloor N/6\rfloor\geq 1$, the inequality $N\leq 12n$ absorbs the size change and the extra unit makes the bound strict. For randomness use $H(X_1,\ldots,X_N)\leq H(S,R)\leq 1+H(R)$ and apply the joint theorem with constant $c+1$.
