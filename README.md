# Abelian maximal pattern complexity: an answer to two questions of Zeng, Xue and Zeng

Cyrus White (whiteshade15), 31 December 2026.

For an infinite word over ℓ ≥ 3 letters, each occurring infinitely often, that is not eventually periodic, let p(k) be the largest number of different Parikh vectors (letter counts) seen through one pattern of k positions.

**Results** (proofs in [PROOF.md](PROOF.md))

1. If C(m,2) ≤ (ℓ−1)k then p(k) ≥ m. This answers **yes** to Question 7.20 of [arXiv:2609.28059v5](https://arxiv.org/abs/2609.28059): the additive term ℓ−2 of their Theorem E can be removed.
2. For k ≥ 18(ℓ−1)³ the exact minimum of p(k) over all such words is given by an explicit formula, and one single word attains it for all these k. This answers Question 7.21 for large k only.

**Still open:** the exact minimum for 2 ≤ k < 18(ℓ−1)³, hence Question 7.21 as asked (all k).

**Reservations.** The proofs were written with AI assistance and reviewed by a separate AI agent (see [review/REVIEW.md](review/REVIEW.md)), not by a human referee. They use lemmas of the preprint arXiv:2609.28059v5. The Lean file checks one key step and some inequalities, not the theorems. No earlier answer was found on 31 December 2026 in arXiv, OpenAlex, Zenodo, GitHub and the isitsolved journal; this does not prove novelty.

**Checks.** `python3 check.py` (Python 3, fixed seed, a few seconds; expected output in `check_output.txt`). `lean lean/Steps.lean` (Lean 4.37.1, no Mathlib).
