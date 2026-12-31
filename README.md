# Quantitative Superspecial Primes for QM Surfaces of Discriminant Six

Preprint v2.1.0, December 31, 2026.

**Sole responsible author** omoriray

[Paper](paper/main.pdf) | [Source](paper/main.tex) | [Submission PDF](paper/tlms-submission.pdf) | [Repository](https://github.com/OmoriRay/Quantitative-Superspecial-QM-Primes)

[Zenodo concept DOI](https://doi.org/10.5281/zenodo.25772605)

## Results

We count rational primes with a good superspecial place for a non-CM
genus two Jacobian with maximal quaternionic multiplication of
discriminant six. Write `log_i` for the i-fold natural logarithm.

**Theorem A.** For all sufficiently large x the count is at least
`exp(c log_2(x)/(log_3(x))^2)` with an effective absolute c > 0.
Primes can exceed this same bound, avoid any fixed finite set and
give a degree-one place of the moduli field. Choose any applicable
row. Use v(p) = 1 at every place above the indicated prime.

| Some real conjugate of j | v above 2 | v above 3 | Primes |
| --- | --- | --- | --- |
| (-16/27,0) or (0,infinity) | < 3 | < 2 | 3 mod 4 |
| (-infinity,-16/27) | > -2 | > -4 | 2 mod 3 |

Other real conjugates are unrestricted. Both rows give separate
counts when both apply. The finite endpoints are CM.

**Theorem B.** For reduced j = n/d in (-infinity,-16/27) or
(0,infinity), d > 0, gcd(n,6) = 1 and v_3(27n+16d) even,
the Baba-Granath discriminants -4 ell with prime ell = 13 mod 24
in [log x, 2 log x] alone give an effective lower bound of order
`log_2(x)/log_3(x)`. This includes j = -1.

**Theorem C.** Odd inert valuation selects a fixed CM root. We compute
the determinant of the common anti-Frobenius plane and the exact
collision index. For distinct squarefree norms prime to six and
1 mod 4, the sharp lower factors are 12p and 96p for m = 3 and 6.
For discriminant -3N the selected norm is 3N. The paper includes
geometric equality cases, a triple contact, and counterexamples for
even and ramified valuations.

## Conditional transfer and auxiliary splitting

The extension received an independent AI review, not formal peer review.
Theorems A-C
remain unconditional. Assume **(ZF)**, that every primitive
nonprincipal quadratic Dirichlet L-function is nonzero for
`Re z > 31/32`, at every height and conductor. This suffices to
improve Theorem A to `exp(c log_2(x)/log_3(x))` with the same
local conditions, prime restrictions and improved lower cutoff.
Dirichlet GRH implies (ZF).

[Cureton and Thorner, v2, Corollary 1.2](https://hexagonmath.org/pdf/2610.00200v2#page=3)
states a stronger result. [Tang, Remark 1.3](https://hexagonmath.org/pdf/2611.00135v3#page=2)
reports gaps in the written proof and a
[separate revision](https://github.com/tqyqiqi1509/cureton-thorner-v2-review).
We take the needed specialization as a hypothesis. We have not
independently verified that proof, the revision or a formalization.

Under (ZF), fix `0 < delta <= 10^-5` and `A > 64`. For large s, take
up to `exp(delta s)` target primes and `k <= delta s` control primes
in S, all in `[5, exp(s)]`. The sets may overlap. One list of at most
`ceil(10(delta s + log s)) + k` primes 1 mod 24 in `[s^A, 2s^A]`
outside S realizes **every prescribed vector** of signs `(a/p)`
on S by a nonempty squarefree subproduct a. Each choice retains a
nonresidue factor at every target and the angular separation needed
for Theorem A. For fixed nonzero C coprime to S we can thus split
all of S in `Q(sqrt(Ca))`. This includes control of every prime
from 5 through `delta s log s / 2`.

The smooth explicit formula costs `O_g(R^(31/32) log(2f))` at
`R = s^A` for primitive conductor f. The single logarithm allows
arbitrary S in this range. With `sum_{p in S} log p <= s log s`,
`A > 32` suffices.

### Sharpness and scope

- **Equality.** Each spanning basis gives a unique subset per sign
  vector after the hit block is fixed. An individual negative factor
  can coexist with a positive product symbol.
- **Constants.** A common list needs at least k+1 primes since the
  empty product is excluded. The four-control example attains five
  for the sign conditions. The pool exponents and global c are sufficient
  bounds, with no claim of optimality.
- **Restrictions.** An empty angular sum forces every prescribed shift
  to be at least `exp(-s/16)/4` from zero. Splitting for a discriminant
  involving the moving q would require additional sector estimates.
- **Growth.** Up to `s^3` such shifts and linearly many controls are
  allowed. For k proportional to s the whole list has optimal log
  product order `s log s` in this pool. This does not establish the
  minimum cost for one pattern.
- **Coverage.** The transfer recovers the GRH corollary. Theorem B
  retains its single-prime witness restriction and Theorem C its
  independent local content.

The proof uses real quadratic fields of discriminants 8, 12 and 24.
No numerical onset is supplied. The paper distinguishes the qualitative
work of Baba and Granath, Chen and Xue and the author's independent
[fixed-field conductor work](https://github.com/OmoriRay/Quantitative-Quaternionic-CM-Reductions).
The unconditional results use no unpublished manuscript as a premise.

## Reproduction

From a Git checkout use Python 3.11+ (standard library), Node.js 20+,
and Tectonic 0.17.0 with its standard bundle. Run from the project root.

```sh
python -B scripts/verify_certificates.py
node .github/check.mjs
```

The second command compiles both editions, encodes the PDF streams as
ASCII, checks the public file set, metadata, logs and page content, and
reruns the certificates. CI also compares page content with the committed
PDFs. For a manual build use the following commands.

```sh
tectonic -X compile --keep-logs paper/main.tex
tectonic -X compile --keep-logs paper/tlms-submission.tex
node scripts/ascii-pdf.mjs
```

The identical TeX sources use ASCII throughout. The original
`scripts/round1_probe.py` is preserved. The extended checks replay its
17 primes, 43 orders and 16045 pairs, independently test Gram matrices,
and reject altered inputs. The separate Family T check at p = 167,
m = 6 verifies an algebraic plane witness for B_* = 17*41*97 and
q = 337, 409, including maximal-order membership of both half-integral
generators. It does not establish geometric contact.
The simultaneous example checks all 15 nonzero dual tests and
all 16 patterns at 5, 7, 11 and 13, including loss of a basis prime.
For `C = 17*41*97` it verifies that `a = 1657*1033` splits all four
primes in `Q(sqrt(Ca))` while 1657 is a nonresidue at each.
The new checks also test the strict exponent and sampling margins.
The checks also enumerate real rays and reduced
forms, test local identities and check the four polynomials tabulated in
[Baba and Granath, Section 3](https://archive.mpim-bonn.mpg.de/id/eprint/2687/1/preprint_2006_45.pdf#page=6). The four counts are

```text
independent_recomputations=19221
algebraic_identities=132331
input_mutations=74086
source_bindings=123
```

Recomputations compare calculated values with reference values or a
second calculation. Identities include exact consistency checks and
finite inequalities. Input mutations count rejected changes to data,
parameters and candidate values. Each source binding counts one exact
manuscript context once, including its occurrence check and individual
single-site mutation tests. The finite certificates and source bindings
verify selected manuscript assertions and exact algebraic checks.
They do not verify the general asymptotic proofs or construct general
CM polynomials.

## Authorship and license

omoriray directed the work and is solely responsible for the manuscript.
OpenAI Codex assisted with derivations, literature checks, writing and
computational verification. Distributed under the [MIT License](LICENSE).
