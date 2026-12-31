# Referee report on PROOF.md (md5 be1e0c93af00a7956490a4195c20ed1c)

## Verdict
No mathematical error found. Theorem 1 (Question 7.20: yes) and Theorem 2 (Question 7.21 for k >= 18g^3 only) are correct as far as I can check. There are three small gaps in the write-up (D1-D3), each repaired in one or two lines, and some wording points. This is one referee's reading plus numerical tests, not a formal verification.

| Statement | Verdict |
|---|---|
| Wording of Q7.20 / Q7.21 | Q7.20 is quoted exactly. Q7.21 asks for ALL k >= 1 and for one word optimal at every k: only partly answered, and the file says so |
| Case split N/H/U, Lemma 1, Theorem 1 in N/H | no error |
| Lemma 2, Lemma 3, moves M0-M3, Lemma 4 | no error |
| Prop 5 | no error |
| Prop 6 | small gap D2 (identification of the blocks) |
| Section 4 (a)-(d) | no error |
| Lemma 7, upper bound and explicit formula | no error |
| Lemma 7, lower bound | small gap D1 (rows with n >= 0) |
| Estimates giving 18g^3 | no error |

## Defects

**D1 (repairable). Section 5, Lemma 7, "Lower bound"; reused in case r=1, q=g.** Rows are n = ga-i >= 0. For i >= 1 this forces a >= 1, so the row a=0 of x is not available in residue -i. A set of columns that realises f(k_i) in x might need that row. Fix: choose the k_i columns so that they realise f(k_i) for the shifted word Tx, which is not eventually periodic, so Cor 5.5 applies and rows a >= 1 suffice. In case q=g, delete one period of x' likewise.

**D2 (repairable). Prop 6, last parenthesis.** "Blocks = blocks of P_*" is quoted from Lemma 7.4, which assumes q_* | T, while here T is only the least period of gamma. Fix: pi_{P*}(alpha) is periodic after deleting a prefix, and it agrees with the T-periodic pi_{P*}(gamma) on arbitrarily long intervals, so they coincide and q_* | T. Alternatively this is not needed: the short argument given uses only that the quotient by the components of G is T-periodic and that all components occur in gamma, both of which are proved in Section 2.

**D3 (repairable, near wording). (M1)/(M2).** (M2) evaluates v_e at z_mu - z, so z must exceed all older rows. (M1) says only "K larger than all existing rows". Lemma 3 gives arbitrarily large z, so add "and z larger than all existing rows".

**Wording only**
* Lemma 1(i): Q depends on k (Prop 3.6 is for fixed k). Harmless since k is fixed before (i), but "for every k-subset" could be misread.
* Lemma 1, case H: say that q_n > q_{n-1} is possible because a long run contains a far position for r_{n-1}+q_n.
* Case r=1, q>g: "the difference is an affine function of n_u" holds because the number L of blank columns is fixed. State L = k-(g+1)C(m,2) >= E.
* Lemma 7, upper bound: p(S) <= sum f(k_i) is [ZXZ, Lemma 4.1]; cite it. Membership of varpi_g in A_l is [ZXZ, Lemma 4.4].
* Section 4(c) does not need T >= 2. In (d) the count is at least m+1, one more than needed.

## Citations
Each cited result was read with its proof and is used within its hypotheses.
* Prop 3.6 / Theorem A (recurrent aperiodic): applied to y uniformly recurrent and not periodic, hence aperiodic. The proof of Theorem A does give the bound on the first k elements of N.
* Theorem 7.9 (alpha in A_l with a periodic point in the closure): true in case U.
* Lemmas 7.6, 7.7: affine independence as required. Lemma 7.12 (r >= 2, t >= 2r), Lemma 7.13 (all r, n; equality at n=2r for r >= 2), Lemma 7.14 (c >= 2, r >= 1, m >= 2g for (7.16)): ranges respected.
* Cor 5.5, Lemma 5.6, Prop 5.7, Cor 5.8: correct and correctly used.
* [ZXZ] takes its Lemmas 3.1-3.3 from its reference [7], which I did not have. I re-derived them. 3.1: take N_i = R_1+...+R_i with alpha(R_i+u)=alpha(u) for u < L_i, where L_i is so large that every factor of length N_{i-1}+1 already occurs early. 3.2: restriction. 3.3: Ramsey.

## Points examined by hand
* Lemma 3: a non-periodic omega^e gives an infinite minimal reversed subshift whose one-sided points lie in the closure of alpha, so case N. The phases rho_e-n-j are right. The two periodic words agree on a window of at least the product of the periods, so they coincide.
* (M2): older rows show gamma at q, including the (M0) rows; column residue rho_e - t is right.
* Lemma 4: C_j maps each P_i+Lambda_i to a translate with zero j-th coordinate, and later compressions keep this. Classes modulo the lattice are treated separately.
* (d): k_0 > w+j+j' holds at the extreme values r=2, i=1, r, r+1, 2r-1. For a fixed main letter y each e contributes through rho_e or through t_e, never both.
* Explicit formula: the value -1 occurs exactly at k = g(1+C(j-1,2)), j >= 3; j=2 is rescued by (3,1,2,...,2).
* 18g^3: every stated constant holds. At g=2, C=18 the margins are thin (0.53 in case r >= 2; 2.29g against 2g+0.53 in case r=1) but positive.

## Tests (own programs, written before opening check.py; no code reused)
* `ref_ineq.py`: exact integer checks of the inequalities of Sections 1, 3, 4 (r <= 40, g < 60, k < 400); U_g by its definition against the explicit formula, g=2..6, k up to 60, 48, 40, 36, 30; (E1); bounds against U_g for k >= 18g^3, g=2..12 (all k up to 54g^3 or 60000, then random k). All pass. The last k at which the proved bounds miss U_g is 47, 225, 534, 1040, 1791 for g=2..6, so 18g^3 is far from optimal.
* `ref_real.py`: the real constants of Section 5, sampled for g < 200. Pass.
* `ref_words.py` (3 seeds, 8400 runs), `ref_branches.py` (1500 runs): the constructions executed on explicit words, l=3..6, with isolated perturbations, perturbations with infinite structured left tails, finite-sums sets, several residues sharing a background letter. Real Parikh vectors were counted and compared with P_t + sum lambda_e u_e. No failure; every branch (Prop 5, Prop 6, 4a, 4b, 4c, 4d with i<=r and i>r) was exercised.
* `ref_misc.py`: Lemma 4 on 30000 random families (tight in 8226); exact p(S) for varpi_g: exhaustive in small windows, 4000 larger patterns, many rotation-symmetric, never above U_g; U_g attained for g=2..6, k<130; separation step of case r=1, q>g on random periodic quotients. Pass.
* `ref_small.py`: hill-climbing lower bounds of p(k), k <= 4, l=3,4,5, on Sturmian, period-doubling, Thue-Morse, growing runs, phase slips, periodic and constant backgrounds with sparse, paired, clustered or finite-sums extra letters. The bounds of Theorem 1 and Lemma 1, and also U_g(k) for k != 2, were always reached. No counterexample.

Limits of the tests: rows and columns were found by direct search, so Lemma 3 itself (an existence statement for all case-U words) is tested only on these families. Finite tests cannot show p(k) < m for an infinite word.

`check.py`, read afterwards: its c=1 arithmetic block ("groups r_1..r_h") belongs to a different argument from the present Section 4, and it does not execute 4(a), 4(b) or Prop 6. Its passing is weaker evidence than Section 6 of PROOF.md suggests.

## Weakest point
Lemma 3 with (M2): all of case U rests on it. I found it correct. Case N is the only part that depends essentially on Section 3 of the preprint.

## Not verified
* `lean/Steps.lean` was not examined.
* L_l(k) for 2 <= k < 18g^3 is not claimed and was not determined; Question 7.21 stays partly open, including whether one word is optimal for every k.
* Novelty was not checked.

## Final check (revised PROOF.md, md5 bde4840ae06eb28cc88fc2045c07bc9c)

Diffed against the first version (md5 be1e0c93af00a7956490a4195c20ed1c). Every change was read; no new error found.

* **D1 repaired.** Columns gs+i, rows n=ga-i with a >= 1 give n >= 0, and x(a+s)=(Tx)(a-1+s), so all rows of Tx are available and Cor 5.5 applies to Tx. Case q=g: if x' sits at residue p_0, rows are n=ga+p_0-i with a >= 1 and p_0-i > -g, so n >= 0; x' without its first letter is not eventually periodic.
* **D2 repaired.** Prop 6 indeed does not need P_*. Each A_t lies in one block and contains gamma_t, so the block words of alpha and gamma are equal and T-periodic; every block occurs (proof of Prop 5). This gives the strongly connected graph needed for (7.4) and Lemma 7.7. Residues 0 and 1 differ since c >= 2 forces T >= 2.
* **D3 repaired** in (M1).
* **Wording points repaired:** Q depends on k, q_n > q_{n-1}, L fixed and >= E, Lemmas 4.1 and 4.4 cited, scope of check.py stated correctly. The remarks on 4(c) and on the surplus in 4(d) needed no change.

### lean/Steps.lean (md5 81edb93f5e4d7910961606871b2e4cb5)
Compiles with Lean 4.37.1, exit code 0, no warnings, no sorry; the theorems use only propext, Classical.choice, Quot.sound.

* `Theorem1Statement` says exactly Theorem 1, with alphabet {0,...,l-1} (no loss) and C(m,2) <= (l-1)k written m(m-1) <= 2(l-1)k. `AtLeast` is p_alpha(k) >= m. It is a definition only: **Theorem 1 is not proved in Lean**, and Theorem 2 is not stated.
* `moveM2` matches (M2), with v i = v_e(-i) and B giving a new, arbitrarily large column. It takes as hypotheses what Lemma 3 and the choice of N_e supply. It does not conclude the residue q = rho_e - z mod T, which the text also uses (immediate from `hres`).
* `caseNH`, `caseU2`, `caseU1c`, `caseU1d`, `caseU1d'`, `pairs` match the text.
* Not in Lean: Lemmas 1-4, 7, Props 5, 6, the bounds on W_r (4(a), 4(b), Lemma 7.14) and all of Section 5. So "the integer inequalities" in Section 6 of PROOF.md should read "some integer inequalities" (wording).
