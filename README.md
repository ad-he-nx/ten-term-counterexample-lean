# A ten-term counterexample to the Browkin–Brzeziński n-conjecture

Adam Henriksson · Revised 26 December 2026

[Preprint](paper/Ten-Term-Counterexample.pdf) · [LaTeX](paper/Ten-Term-Counterexample.tex) · [Statements](Challenge.lean) · [Proofs](Solution.lean) · [Palomar metadata](formalization.yaml)

The Browkin–Brzeziński conjecture predicts that the limit superior of $\log H/\log R$ over distinct admissible $n$-tuples is $2n-5$. An admissible tuple has nonzero integer entries, sum zero, collective gcd one and no vanishing nonempty proper subsum. For ten terms the predicted value is $15$.

The ten polynomials in equation (2) give an admissible tuple at every $t=2^k$ with $k\geq1$. The height $H$ is the largest absolute coordinate. The radical $R$ is the product of all distinct primes dividing at least one entry. The bounds are

$$
H\geq t^{32}/32,\qquad R\leq1430(t^2-1).
$$

It follows that $H/R^{15+\varepsilon}$ tends to infinity for every $0<\varepsilon<1$. The limit superior of the quality over distinct admissible ten-tuples is at least $16$. All five statements in the comparison are unconditional.

## Formal results

[Comparator](comparator.json) checks 5 declarations in the `TenTerm` namespace. The [statement file](Challenge.lean) imports only Mathlib modules. Each proof hole there corresponds to a target in the comparison. The [solution](Solution.lean) imports the proofs independently.

| Preprint | Lean declaration | Result |
|---|---|---|
| Theorem 1, equation (2) | [`height_and_radical`](Solution.lean#L42) | At each positive exponent the ten coordinates are admissible and satisfy both explicit inequalities. |
| Theorem 1 | [`ratio_diverges`](Solution.lean#L49) | The ratio $H/R^{15+ε}$ tends to infinity for every $0<ε<1$. |
| Theorem 1, equation (1) | [`no_uniform_bound`](Solution.lean#L56) | For each such ε and every real constant there is an admissible ten-tuple exceeding the proposed bound. |
| Section 1, consequence of Theorem 1 | [`quality_lower_bound`](Solution.lean#L74) | The limit superior over distinct admissible ten-tuples is at least 16. |
| Section 1, consequence of Theorem 1 | [`quality_prediction_fails`](Solution.lean#L82) | The limit superior differs from the conjectured value 15. |

Theorem 2 gives an unconditional extension to infinitely many values of n. Section 5 assumes rational abc for the exact limiting quality along each family. Both arguments are in the text. The comparison establishes a lower bound for the limit superior at n = 10 and leaves the upper bound open.

## Background and proof files

[BrowkinBrzezinski.lean](BrowkinBrzezinski.lean) defines the signed polynomials. A congruence modulo 8191 excludes vanishing proper subsums on an infinite subsequence. [TenTermTheorem.lean](TenTermTheorem.lean) uses distinct 2-adic valuations to treat every positive exponent. The [arithmetic check](verification/check_ten.py) independently verifies the polynomial and coefficient calculations using the [certificate](certificates/Ten-term-identity.json).

The conjecture is due to [Browkin and Brzeziński](https://doi.org/10.1090/S0025-5718-1994-1218341-2). The definitions of height, subsum condition and quality in the statement file follow [PaperLib](https://github.com/google-deepmind/formal-papers/tree/4573418837ba257bb7b870b5536c64527b803642/PaperLib/NumberTheory/UnitEquation/NConjecture). The lower bound uses the sequence criterion from the same source. Section 2 also describes a second argument using [Granville’s degree bound](https://arxiv.org/abs/2611.39170).

The two original proof modules use Lean 4.36.0. The comparison states the height and quality definitions in Mathlib and derives failure of the uniform bound for each allowed exponent directly from the divergence theorem.

## Reproducing the checks

The [toolchain](lean-toolchain) selects Lean 4.36.0. The [manifest](lake-manifest.json) pins [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) and its dependencies. The [three PaperLib modules](PaperLib/NumberTheory/UnitEquation/NConjecture) contain the definitions and lemmas used in the proof. They retain the original declaration names and proofs from [revision `4573418`](https://github.com/google-deepmind/formal-papers/tree/4573418837ba257bb7b870b5536c64527b803642/PaperLib/NumberTheory/UnitEquation/NConjecture). The build requires no separate checkout of FormalPapers.

Use Git, Elan, Python 3.10 or later and 64-bit Linux with Bubblewrap.

```sh
lake exe cache get
lake build
lake env lean CheckSubmission.lean
lake env leanchecker -v Solution
lake comparator --config comparator.json
python3 verification/check_ten.py
```

[CheckSubmission.lean](CheckSubmission.lean) prints the [compared statements and their axiom dependencies](Statements.txt). The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

Comparator matched all selected statements locally. Lean, Con-Ron and NanoDa accepted the solution export. The local check used prebuilt exports with nested Bubblewrap sandboxing disabled. The [Palomar preflight](.github/workflows/preflight.yml) runs separately on GitHub Actions for the selected commit.

## Authorship and review

AI tools assisted with research, programming, writing and formalization. GPT-6.2 Astra was the principal AI tool used in developing the proofs. OpenAI Codex (GPT-6) prepared the comparison, checked the theorem statements against the preprint and ran the local tests. The preprint has not undergone peer review.

[Creative Commons Attribution 4.0 International](LICENSE) applies to the original material. The PaperLib excerpts retain their Apache 2.0 license. [Third-party notices](THIRD-PARTY-NOTICES.txt) give the sources and license texts.

## Related work

Adam Henriksson · 8 December 2026

Two companion preprints develop the ten-term construction in complementary directions.

- [Radical-counterexamples](https://zenodo.org/records/24970778) extends the construction to every $n\geq34$.
- [Radical-counts](https://zenodo.org/records/24976837) establishes that $H/R^{16}$ is unbounded for admissible ten-tuples.

Both extensions lie outside the scope of the present Lean formalization.

## Versions

| Date | Zenodo | Contents |
|---|---|---|
| 8 Dec 2026 | [v1](https://zenodo.org/records/24964863) | The original construction disproves the conjectured bound for $n=10$ using $H\geq t^{32}/32$ and $R\leq1430(t^2-1)$. |
| 10 Dec 2026 | [First Lean proof](https://zenodo.org/records/25027509) | Revised preprint with a complete Lean proof of Theorem 1 for every $k\geq1$. |
| 26 Dec 2026 | [v2](https://zenodo.org/records/25649772) | Revised preprint and Lean sources used in this repository. |
