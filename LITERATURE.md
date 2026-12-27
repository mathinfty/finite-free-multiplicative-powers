# Literature and scope

Comparison of publicly accessible records checked through 27 December 2026 UTC. The polynomial in this project is

$$
F_{n,t}(z)=\sum_{k=0}^n\binom nk^{1-t}e_k(\lambda)^t z^k .
$$

A priority check needs to keep the factor depending on both the degree and the index. Real exponents act on the normalized coefficients in one fixed degree.

## Established results used here

* [Marcus, Spielman and Srivastava](https://doi.org/10.1007/s00440-021-01105-w) give the finite multiplicative convolution formula. The integer powers are covered by classical Schur–Szegő composition. See also [Wagner, Propositions 2.3 and 2.4](https://arxiv.org/pdf/0803.1659#page=5) on polarization and sectors. The two-input sector inclusion and the integer sector result follow from half-plane polarization.
* [Kostov and Shapiro, Theorem 1.6](https://arxiv.org/abs/math/0605377) and [Fujie, Propositions 3.1, 3.4 and 3.5](https://arxiv.org/pdf/2505.15575#page=13) give multiplicity, location and simplicity rules for composition. We iterate those rules at integer powers.
* [Arizmendi, Fujie, Perales and Ueda, Theorem 4.4(2)](https://arxiv.org/pdf/2408.09337#page=15) give coordinate order for binary convolution. The real-power sufficiency for order follows from binary order and the first threshold. Keep the second factor at exponent $t-1$ fixed, differentiate the first factor and multiply by $t$. A sign at a single test input gives the converse.
* For two simple positive input lists, [Eriksson, Theorem 3.1](https://airr.science/papers/ARR-2026-58BTC6TXED819AXF/ARR-2026-58BTC6TXED819AXF-v1.pdf#page=7) and [Eriksson, Theorem 1.5(i)](https://airr.science/papers/ARR-2026-13A2CEA6DA8C7R6J/ARR-2026-13A2CEA6DA8C7R6J-v1.pdf#page=7) give nonnegative doubly stochastic logarithmic Jacobians and strict positivity. We give a direct proof of the precise derivative support at a simple output allowing repeated input values. The passage from order and mass preservation to a norm bound uses the [Crandall–Tartar principle](https://doi.org/10.1090/S0002-9939-1980-0553381-X).
* The small-time result in Section 7 follows in full rank from [Wei, Theorem 1.1](https://arxiv.org/pdf/2609.26802#page=2). A diagonal semigroup with strictly positive entries has a diagonal generator. Its order is at most two with nonpositive second-order coefficient, hence the quadratic logarithms. [Koide, proof of Theorem 8.1](https://doi.org/10.6084/m9.figshare.34981318.v1) uses shifted Jensen cubics for the same classical multiplier obstruction, including short support, in the course of treating an infinite discrete multiplier problem. [Jalowy, Kabluchko and Marynych, Section 5.1.1](https://arxiv.org/pdf/2509.11248#page=25) study the resulting full-rank polynomials.
* [Bhatt and Sendov](https://doi.org/10.2140/mscand.2026.132.229) discuss a strengthening of Grace's theorem. We could check the abstract but could not compare all the statements in the subscription text. In particular, there is no claim of priority for the boundary polarization lemma.

## The one-exception family

With one exceptional positive parameter and the rest one, the normalized list is affine in the index. A positive slope gives the shifted powers $(b+k)^t$ up to scale. A negative slope is reduced by reversing the list. [Sidi and Lubinsky (1983), equation (1.5) and Theorem 2.2](https://asidi.cswp.cs.technion.ac.il/wp-content/uploads/sites/142/2023/03/P019_SINUM.zeros_.Sidi-Lubinsky.pdf#page=3) already imply sufficiency for this family. At $t>n-2$ the interval count leaves room for at most one other root, hence no conjugate pair. The integer endpoint is classical. This includes the sufficient condition proposed by [Jalowy, Kabluchko and Marynych, Remark 5.10](https://arxiv.org/pdf/2509.11248#page=26). The sharper proposal, low degrees and degenerations appear in [Schubr, LO-2026-0751](https://research.luminaryoddities.org/LO-2026-0751/v/1/read) and [LO-2026-0758, edition 3](https://research.luminaryoddities.org/LO-2026-0758/v/3/read).

The first section of the paper gives a fourth-difference obstruction in every degree $n\ge4$ to generating arbitrary positive inputs by products and limits of positive powers of these affine lists. The general sufficiency proof uses the critical values of a deformation of the entire input.

## Different power operations

* Ordinary monomial coefficients give $\sum e_k(\lambda)^t z^k$. Compare [Khare's question](https://aixiv.online/problems/khares-question-on-hadamard-powers-preserving-real-rootedness), [Wang and Zhang](https://doi.org/10.1016/j.laa.2013.08.012) and [Kabluchko and Marynych, Theorem 1.1 and Section 1.2](https://arxiv.org/pdf/2611.40129#page=1). For $t\ge2$ the extra multiplier $\binom nk^{t-1}$ preserves real-rootedness by the latter theorem and composition. Its inverse is strictly log-convex and fails the Newton test for $t>1$. We do not settle a sharp ordinary-coefficient threshold.
* The numerical thresholds $n-2$ and $n-1$ also occur for entrywise powers of positive semidefinite matrices with nonnegative entries. See [Guillot, Khare and Rajaratnam, Theorems 2.1 and 3.1](https://arxiv.org/pdf/1311.1581#page=7). In our setting $\alpha_0\alpha_2-\alpha_1^2<0$ for a nonconstant positive input, so the natural Hankel matrix already fails the first two-by-two principal minor test.
* Ultra-log-concavity alone is weaker than the root condition. For instance $(1,1,1,1/2)$ is log-concave while $(1+z)^3-z^3/2$ has two nonreal roots.

## Search limits

Searches included finite multiplier sequences, normalized and ordinary Hadamard powers, binomial and Jensen polynomials, Schur–Szegő composition, finite free probability, root order, logarithmic derivatives, stability preservers, sector bounds, total positivity and semigroup generators. Cross-checks included arXiv and scholarly citation indexes, historical scans, MathOverflow, Zenodo, Figshare, AIRR, Luminary and aiXiv. Coverage of restricted articles, very recent preprints, OCR and differently named results is incomplete.

No source located in these searches established the fixed-degree real-power sufficiency for arbitrary input lists throughout $n-2<t<n-1$ in general degree, or the sharp noninteger joint sector theorem for those powers in its own exponent range. These are the main proposed contributions. Searches and formal proof checks cannot establish the absence of an earlier proof.
