# Quantitative Superspecial Primes for QM Surfaces of Discriminant Six

Preprint v1.0.0, December 30, 2026.

**Sole responsible author** omoriray

[Paper](paper/main.pdf) | [Source](paper/main.tex) | [Submission PDF](paper/tlms-submission.pdf) | [Repository](https://github.com/OmoriRay/Quantitative-Superspecial-QM-Primes)

## Results

We count rational primes with a good superspecial place for a non-CM
genus two Jacobian with maximal quaternionic multiplication of
discriminant six. Write `log_i` for the i-fold natural logarithm.

* **Theorem A.** For all sufficiently large x the count up to x is at
  least `exp(c log_2(x)/(log_3(x))^2)` for an effective absolute c > 0.
  The Baba-Granath coordinate j satisfies v(j) <= 0 above 2 and
  v(j) < 2 above 3, with v(p) = 1. At least one real conjugate lies in
  (-16/27,0) or (0,infinity). All conjugates in this union lie in the
  same interval. This includes the single-real-embedding case.
* **Theorem B.** For positive reduced j = n/d with gcd(n,6) = 1 and
  v_3(27n+16d) even, prime parameters ell = 13 mod 24 alone give
  order at least `log_2(x)/log_3(x)` through odd inert contacts.
  This proof uses an ineffective Siegel bound.
* **Theorem C.** Odd inert valuation selects a fixed CM root. We compute
  the determinant of the common anti-Frobenius plane and the exact
  collision index. Positive even and ramified valuations can fail.

The proof combines local norm tests, simultaneous exclusions and
short arcs in the real quadratic fields of discriminants 12 and 24.
It gives no numerical onset. The paper distinguishes the qualitative
work of Baba and Granath, Chen and Xue and the author's independent
[fixed-field conductor work](https://github.com/OmoriRay/Quantitative-Quaternionic-CM-Reductions).
No unpublished manuscript is used as a premise.

## Reproduction

From a Git checkout use Python 3.11+ (standard library), Node.js 20+,
and Tectonic 0.17.0 with its standard bundle. Run from the project root.

```sh
python scripts/verify_certificates.py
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
and reject altered inputs. The four counts are

```text
independent_recomputations=5059
algebraic_identities=119614
input_mutations=42117
source_bindings=45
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
