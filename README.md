# Critical exponents for finite multiplier sequences and multiplicative convolution powers

[Paper, 15 pages](powers.pdf) · [TeX source](powers.tex) · [Formal statement](FreeMain.lean) · [Verification](verification.txt) · [Prior literature](LITERATURE.md)

## The two thresholds

Fix $n\ge2$. Write the coefficients in binomial normalization,

$$
p(z)=\sum_{k=0}^{n}\binom nk a_k z^k,\qquad
P_t(z)=\sum_{k=0}^{n}\binom nk a_k^t z^k .
$$

For all $a_k\ge0$ and $t\ge0$ take $0^0=1$, and include the zero polynomial in the closed real-rooted cone. For $t<0$ it suffices to test strictly positive lists.

* **Real roots.** The implication from real-rootedness of $p$ to real-rootedness of $P_t$ holds for every list exactly when $t\in\mathbb N_0\cup[n-2,\infty)$. The single list $a_k=1+k$ detects every excluded exponent. Equivalently these are the powers preserving all nonnegative finite multiplier sequences of order $n$.
* **Coordinate order.** Write $p(z)=\prod_i(1+\lambda_i z)$ and $P_t(z)=\prod_i(1+\mu_i z)$ with positive input coordinates. For $t>0$ all output parameters are positive and their increasing list is nondecreasing in every input coordinate exactly when $t\in\{1,2,\ldots\}\cup[n-1,\infty)$. The same set controls the sharp sector theorem. Inputs with arguments in $[a,b]$ map into $[ta,tb]$ whenever $t(b-a)\le\pi$. The paper specifies the lifts of the logarithms and characterizes equality on the boundary rays.

The output in monic notation is $x^nP_t(-1/x)$. These exponents concern real powers at fixed degree for finite free multiplicative convolution. The factor $\binom nk$ is kept outside the power. Taking powers of ordinary monomial coefficients is a separate problem.

## Proof and extensions

Sections 2 and 3 give the proof of the first threshold. A common shift of the input parameters makes the derivative in the polynomial variable a power in degree $n-1$. A strict Schur–Szegő composition argument controls the sign of the derivative in the shift at each critical point. The critical values tend monotonically to zero. For the converse, three consecutive differences on the test list violate a Newton inequality. The continuous deformation also proves simplicity above the threshold for nonconstant input parameters, including repeated and zero parameters in the input.

The remaining results include the following.

* With $r+1$ consecutive nonzero terms and $2\le r<n$, positive integers and $t\ge r-1$ suffice. This is sharp uniformly over degrees and support positions.
* The sector argument allows coordinates to vanish or escape to infinity at the minimizing configuration. Boundary polarization identifies the exact support of each Jacobian row at a simple positive output, even for repeated inputs.
* For the second exponent set, the sharp Lipschitz constant in logarithmic coordinates is $t$ in every $\ell^p$ norm. Section 5 treats strictness and equality for all admissible powers greater than one, including input blocks that force repeated output roots. Section 6 gives an exact joint stability test with different powers on different inputs and different angular weights on individual coordinates.
* Section 7 includes an elementary moment proof of a small-time criterion following from previous work.

## Formal verification

The main Lean statement is `FreePower.critical_exponent` in [FreeMain.lean](FreeMain.lean). It quantifies over real exponents and arbitrary coefficient lists using ordinary finite sums of real polynomials. The strictly positive version is `FreePower.positive_exponents`. The proof of necessity uses a stronger count of real roots in the shifted binomial family.

| Modules | What is checked |
| --- | --- |
| [Statements](Statements.lean), [ExactCount](ExactCount.lean) and dependencies | The sharp criterion for shifted binomial powers, including the single test family |
| [BinomialBasis](BinomialBasis.lean) through [Residue](Residue.lean) | Normalization, the complex half-plane and the strict composition step |
| [Extrema](Extrema.lean) through [TurningPoints](TurningPoints.lean) | Sign of critical values on the compact deformation in Section 8 |
| [StrictPower](StrictPower.lean) | Powers of positive simple inputs above threshold, and integer powers |
| [ClosedCone](ClosedCone.lean), [Approximate](Approximate.lean), [Multiplier](Multiplier.lean), [FreeMain](FreeMain.lean) | Closedness, approximation, all nonnegative coefficients, and the two directions of the first threshold |

The formal theorem includes vanishing coefficients at either or both ends. The additional simplicity statement for repeated inputs, the short-support refinement, order, complex sectors and equality cases are written proofs. [verification.txt](verification.txt) records replay of 25 local modules and checks of 52,300 declarations including transitive dependencies with the Lean default kernel and Nanoda.

## Reproduction


Use Lean 4.36.0 and the following mathlib revision. With Git, elan and the toolchain available, run from this directory on Linux.

```bash
git clone https://github.com/leanprover-community/mathlib4.git mathlib
git -C mathlib checkout fc4f59e577feb1a4956671bc04ac18aaaf8cd842
(cd mathlib && lake exe cache get)
bash verify.sh "$PWD/mathlib"
```

The script also accepts a Lean project containing that checkout under `.lake/packages/mathlib`. Optional replay uses a built [Lean4Lean checkout](https://github.com/digama0/lean4lean/tree/d0d21c1f65677ea6b6cbf302e3c5f4b5d55c1436), `leanexport` (format 3.1.0), `leanchecker` and `nanoda_bin` 0.4.17 on the search path.

```bash
LEAN4LEAN_DIR="$PWD/lean4lean" EXPORT=1 bash verify.sh "$PWD/mathlib"
```


Use Python 3.11 with assertions enabled. The first command needs only the standard library. The optional second command repeats the exact checks and runs additional floating-point diagnostics with NumPy.

```bash
python3 -B checks.py
python3 -B checks.py --angles
tectonic powers.tex
```

[checks.py](checks.py) tests 704 derivative identities, 64 strict power counts, 385 counts on three intervals for the test family, 1,100 short-support examples, 55 obstructions below the support threshold, 285 coefficient contractions and 2,024 binary derivative tests. The exact checks use rationals, polynomial gcds and Sturm counts with outward-rounded dyadic intervals. Unresolved signs raise an exception. The 5,200 optional sector cases use approximate complex roots. Finite samples do not prove the general theorems.

Check the original files with `sha256sum -c SHA256SUMS` before rebuilding. TeX versions can change the rendered bytes.

## Status

Anonymous research draft of 27 December 2026. AI assisted with mathematics, writing, literature checks and verification. The manuscript has not undergone external peer review. The literature search cannot certify historical priority.
