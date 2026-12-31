# Abelian maximal pattern complexity: answer to Question 7.20 and, for large k, to Question 7.21 of arXiv:2609.28059

Status tags: [P] proved here, [C] cited and read, [S] assumed, [G] conjectured.
Source: Q. Zeng, Y. Xue, C. Zeng, *Abelian maximal pattern complexity and extremal words*, arXiv:2609.28059v5 (6 Nov 2026), called [ZXZ] below.

## 0. Statements

`ℕ₀={0,1,...}`. For a word `α ∈ 𝔸^ℕ₀` and a finite `S ⊂ ℕ₀` (the *columns*), the row `n` shows `(α(n+q))_{q∈S}`; its Parikh vector is `Ψ = Σ_{q∈S} e_{α(n+q)}`. `p_α(S)` is the number of distinct Parikh vectors over all rows `n ≥ 0`, and `p(k)=p_α(k)=sup_{|S|=k} p_α(S)` (written `p*ab` in [ZXZ]). `𝒜_ℓ` is the set of words that are not eventually periodic, over ℓ letters, each occurring infinitely often. `L_ℓ(k)=inf_{α∈𝒜_ℓ} p_α(k)`. Put **g = ℓ−1**.

**Theorem 1 [P]** (Question 7.20: yes). Let ℓ ≥ 3, α ∈ 𝒜_ℓ, m,k ≥ 1. If `C(m,2) ≤ (ℓ−1)k` then `p_α(k) ≥ m`.

**Theorem 2 [P]** (Question 7.21 for large k). Let ℓ ≥ 3 and k ≥ 18g³. Then `L_ℓ(k) = U_g(k)` where, with `f(0)=1` and `f(j)=min{m : C(m,2) ≥ j}` for j ≥ 1,

`U_g(k) = max { f(k_1)+...+f(k_g) : k_i ≥ 0, Σk_i = k, the k_i not all equal }`.

Explicitly: `U_g(k)=g+k` for `1 ≤ k < g`; and if `j ≥ 2` and `g(1+C(j−1,2)) ≤ k < g(1+C(j,2))`, then `U_g(k) = gj + ⌊(k − g(1+C(j−1,2)))/(j−1)⌋ − ε`, with ε=1 if j ≥ 3 and `k = g(1+C(j−1,2))`, else ε=0. One single word ϖ_g (that of [ZXZ, §7.3]) satisfies `p(k)=U_g(k)` for **every** k ≥ 1, so it attains `L_ℓ(k)` for all k ≥ 18g³.

What stays open: whether `L_ℓ(k)=U_g(k)` also for 2 ≤ k < 18g³.

Conventions. `ρ_r(t)=min{L : C(L+r,r) ≥ t+1}`, `W_r(n)=Σ_{t=1}^{n−1} ρ_r(t)`: the vectors of `ℕ₀^r` listed by increasing weight `|λ|=Σλ_i`, starting with 0, have weights `ρ_r(0)=0, ρ_r(1), ρ_r(2),...`; so W_r(n) is the total weight of the n lightest. From [ZXZ, Lemma 7.13] [C]: `W_r(n) ≤ C(n,2)/r + r−1`, and [ZXZ, Lemma 7.14] [C]. Deleting a finite prefix does not increase p; we do it freely.

## 1. Three cases

For T ≥ 1, `α^{(s)}=(α(s+Tn))_n`. Closures are orbit closures.

* **Case N**: the closure of α contains a uniformly recurrent word that is not periodic.
* **Case H**: for some T,s there are letters b≠b' such that α^{(s)} contains arbitrarily long runs of b and arbitrarily long runs of b'.
* **Case U**: neither.

### Lemma 1 (cases N and H) [P]. `p(k) ≥ k+g` for k ≥ 3, `p(2) ≥ (g+5)/2`, `p(1)=g+1`.

*Proof.* k=1 is clear. Let k ≥ 2.

(k is fixed; Q may depend on k.) (i) *There are a set B of letters, |B| ≥ 2, and an infinite Q⊂ℕ₀ such that for every k-subset S of Q the rows of α give at least k+|B|−1 Parikh vectors supported in B.*
Case N: let y be the uniformly recurrent non-periodic word, B its set of letters; it is recurrent and not eventually periodic. By [ZXZ, Prop. 3.6] [C] there is an infinite 𝒩 with closure(y)[𝒩] k-superstationary and tail-freezing, and the proof of [ZXZ, Theorem A] [C] shows that the first k elements of 𝒩 give at least k+|B|−1 vectors; by k-superstationarity every k-subset of 𝒩 gives the same set of words. Factors of y are factors of α.
Case H: B={b,b'}. Build rows r_0,r_1,... and columns q_1<q_2<... of x=α^{(s)} with `x(r_i+q_j)=b` for j ≤ i and `=b'` for j>i. Take r_0=0. Given r_0..r_{n−1} and q_1..q_{n−1}, choose q_n>q_{n−1} so that all r_i+q_n (i<n) lie in one long run of b', then r_n so that r_n+q_1..r_n+q_n lie in one long run of b. For a k-subset S of {q_j}, the rows show h letters b and k−h letters b' for all h=0..k. Rescale by T: columns Tq_j, rows Tr_i+s.

(ii) Let q_1=min Q. For each letter d∉B choose a row n_d with α(n_d+q_1)=d; by the pigeonhole principle pass to an infinite Q'⊂Q containing q_1 such that, for every such d, α(n_d+q) is a constant letter x_d for q∈Q', q≠q_1. Let S be the k first elements of Q'. Row n_d has vector `e_d+(k−1)e_{x_d}`, not supported in B. If k ≥ 3 these vectors are pairwise distinct: the letter of multiplicity ≥ k−1 ≥ 2 is x_d, so equality of two of them forces equal x's, then equal d's. Total ≥ k+|B|−1+ℓ−|B| = k+g. If k=2, one vector contains at most two letters, so there are at least (ℓ−|B|)/2 distinct ones; total ≥ |B|+1+(ℓ−|B|)/2 ≥ 3+(ℓ−2)/2 = (g+5)/2. ∎

**Theorem 1 in cases N, H.** Let C(m,2) ≤ gk. We have `C(m,2)/g −(m−g) = ((m−g)(m−g−1)+g(g−1))/(2g) ≥ 0`, so k ≥ m−g; this settles k ≥ 3. k=1: C(m,2) ≤ g gives m ≤ g+1 (as C(g+2,2)>g). k=2: if 2m ≥ g+6 then 4m(m−1) ≥ (g+6)(g+4) = g²+10g+24 > 16g because g²−6g+24>0; so m(m−1) ≤ 4g forces 2m ≤ g+5. ∎

## 2. Case U: the background

**Lemma 2 [P].** In case U there is a periodic word γ on ℤ, of least period T, such that for every K there is N such that every interval of length N contained in [N,∞) contains K consecutive positions where α=γ.

*Proof.* The closure of α contains a minimal set; its points are uniformly recurrent, hence periodic (not N). So α agrees with some periodic γ on arbitrarily long intervals, arbitrarily far (otherwise α would be eventually periodic); let T be the least period of γ. If the claim fails for K, there are intervals I_j, with |I_j|→∞ and min I_j→∞, containing no K consecutive agreements with γ. A limit point of the words α read from min I_j has in its closure a minimal set, again made of periodic points; so, after passing to a subsequence, there is one periodic γ' on ℤ which agrees with α on intervals J_j⊂I_j with |J_j|→∞. Then γ'≠γ, so γ_s≠γ'_s for some s; with T'' a common period, α^{(s)} (mod T'') has arbitrarily long runs of γ_s and of γ'_s: case H. Contradiction. ∎

From now on α is in case U, and γ,T are as in Lemma 2. Let A_t be the set of letters occurring infinitely often in α^{(t)} (mod T), t∈ℤ/T. After deleting a prefix of length divisible by T, all letters of α^{(t)} are in A_t. γ_t∈A_t, and ∪A_t is the whole alphabet. Let G be the graph on the ℓ letters with an edge {γ_t,a} for each t and each a∈A_t∖{γ_t}. Its components are called *blocks*; c is their number, **r = ℓ−c**, so **g = r+c−1**. If r=0 then every A_t is a singleton and α is periodic: impossible, so r ≥ 1. Every A_t lies in one block.

Fix a spanning forest F of G; |F|=r. For each e∈F fix an orientation and a residue: e=(x_e,a_e;ρ_e) with x_e=γ_{ρ_e}, a_e∈A_{ρ_e}, a_e≠x_e. Put `u_e = e_{a_e} − e_{x_e}`. **The u_e, e∈F, are linearly independent** (forest).

For e∈F the letter a_e occurs at infinitely many positions Z≡ρ_e (mod T). By compactness choose an infinite set 𝒩_e of such Z and a left-infinite word v_e on ℤ_{≤0} such that, for every L, α(Z+i)=v_e(i) for −L ≤ i ≤ 0 once Z∈𝒩_e is large. So v_e(0)=a_e.

**Lemma 3 (joint windows) [P].** For every K and every residue t mod T there are arbitrarily large z≡t such that for all |i| ≤ K: α(z+i)=γ_{z+i}, and v_e(−z−i)=γ_{ρ_e−z−i} for all e∈F.

*Proof.* Consider the word Ω(j)=(α(j),(v_e(−j))_{e∈F}), j ≥ 0, over a product alphabet, and a uniformly recurrent point ω in the (closed, shift-invariant) set of limits of shifts S^{n_i}Ω, n_i→∞. Pass to a subsequence with n_i≡n constant mod T. The coordinate ω⁰ is a uniformly recurrent point of the closure of α, so it is periodic. The coordinate ω^e is uniformly recurrent, and its finite factors, reversed, are factors of α (v_e is a limit of factors of α). If ω^e were not periodic, its language, reversed, would define an infinite minimal subshift, all of whose one-sided points are non-periodic, uniformly recurrent and in the closure of α: case N. So ω^e is periodic. By Lemma 2, for each K' every long enough interval of j's contains K' consecutive j with α(j)=γ_j, and also K' consecutive j with v_e(−j)=γ_{ρ_e−j} (every factor of v_e occurs in α arbitrarily far, ending at positions ≡ρ_e). Hence ω⁰(j)=γ_{n+j} on K' consecutive j, and both sides are periodic; for K' at least the product of the two periods they coincide everywhere. In the same way ω^e(j)=γ_{ρ_e−n−j} for all j ≥ 0. So for each K' and all large i, Ω has the required form on [n_i,n_i+K']. Take K'=2K+T and choose z≡t in the middle. ∎

### Building rows and columns

We build a finite list of rows (integers z ≥ 0) and columns (integers q ≥ 0). All columns of a construction together form S. "Row z is *blank* at column q" means α(z+q)=γ_{z+q}. Moves:

* **(M0)** The first column is q=0. For e∈F the rows z=Z∈𝒩_e are ≡ρ_e and show a_e there. Do this at the very start, for the e's we want.
* **(M1) new row**, of any residue t: choose z by Lemma 3, larger than all existing rows, with K larger than all existing rows and columns. Then z is blank at all existing columns, and v_e(z_μ−z)=γ_{ρ_e+z_μ−z} for every older row z_μ and every e.
* **(M2) hit the latest row**: let z be the latest row, created by (M1). For e∈F and Z∈𝒩_e large, the new column q=Z−z satisfies α(z+q)=a_e, and for each older row, α(z_μ+q)=α(Z+(z_μ−z))=v_e(z_μ−z)=γ_{ρ_e+z_μ−z}=γ_{z_μ+q}: older rows are blank at q. Here q≡ρ_e−z (mod T). (M2) can be repeated for the same row, with the same or other e.
* **(M3) blank column**, of any residue u: q≡u large with all existing rows blank at q (Lemma 2, or 3).

Consequently, at the end, a row of residue t created by (M1) and hit λ_e times by each e∈F has Parikh vector `P_t + Σ_e λ_e u_e`, where **P_t = Σ_{q∈S} e_{γ_{t+q}}**. (A hit by e at column q≡ρ_e−t replaces γ_{t+q}=x_e by a_e.) The same holds for the rows of (M0), with one hit. At the end, for each residue t, we also add a row with no hit (M1): vector P_t. A row with vector P_t+Σλ_eu_e is said to have *type* (t,λ); it costs |λ| columns, of residues ρ_e−t; types of weight 1 at column 0 cost altogether one column.

**Lemma 4 (compression) [P].** Let u_1..u_r be linearly independent, let P_i (i∈I, finite) be vectors, and Λ_i⊂ℕ₀^r finite sets that are down-closed (λ∈Λ_i, 0 ≤ μ ≤ λ ⇒ μ∈Λ_i). Then `X=∪_i {P_i+Σλ_ju_j : λ∈Λ_i}` has at least |∪_iΛ_i| elements.

*Proof.* Split X according to the classes of the P_i modulo the lattice generated by the u_j. In each class use coordinates in ℤ^r. For a finite X⊂ℤ^r let C_j(X) be obtained by replacing, on every line parallel to the j-th axis, the points of X by the same number of points with j-th coordinate 0,1,2,... Then |C_j(X)|=|X|. If X⊃P+Λ with Λ down-closed, then C_j(X)⊃P'+Λ, where P' is P with j-th coordinate 0: the section of P+Λ on a line is empty or an interval of the form {P_j,...,P_j+s}. After C_1,...,C_r we get a set of the same size containing Λ_i for every i of the class. Sum over classes. ∎

## 3. Case U with c ≥ 2

**Proposition 5 [P].** If c ≥ 2, 0 ≤ n ≤ g−1 and k ≥ 2n+1, then p(k) ≥ ℓ+n.

*Proof.* For each block h choose a residue s_h with γ_{s_h}∈h (the block contains such a letter: a block with an edge contains some x_e; an isolated letter a belongs to some A_t, and A_t={a} since otherwise a would be adjacent to another letter, so γ_t=a). There are (c−1)r pairs (h,e) with e∈F not contained in h, and (c−1)r=(g−r)r ≥ g−1 ≥ n since 1 ≤ r ≤ g−1. Choose n such pairs.
Construction: (M0) at column 0 for every e∈F. Then for each chosen (h,e): a new row of residue s_h (M1), hit once by e (M2). Then k−n−1 blank columns of residue 0 (M3). Then a blank row for each residue. The column for (h,e) has residue ρ_e−s_h≢0 because γ_{ρ_e} and γ_{s_h} are in different blocks. So S has k_0=k−n columns of residue 0 and n others, and k_0 ≥ n+1.
*Vectors of rows whose residue t has γ_t in different blocks are different*: in columns of residue 0 the row shows letters of A_t, all in the block of γ_t; so its vector gives this block total weight ≥ k_0 ≥ n+1, and any row belonging to another block gives it at most n.
*Rows of block h.* All types (t,λ) in question have weight ≤ 1, and Λ_t={0}∪{units}. By Lemma 4 the number of vectors is at least 1+#{e : e occurs}: here every e∈F inside h occurs (residue ρ_e, from M0), and every e with (h,e) chosen (residue s_h). Summing over the blocks: c+r+n=ℓ+n. ∎

**Proposition 6 [P]** (the bound of [ZXZ, Thm 7.9], in our setting). If m_1,...,m_c ≥ 1 and k ≥ Σ_h W_r(m_h)+c−1, then p(k) ≥ Σm_h.

*Proof.* This is [ZXZ, Theorem 7.9] [C]; short argument here: for each block h take m_h rows of residue s_h, with the m_h lightest λ∈ℕ₀^r (cost W_r(m_h)). In one block the vectors P_{s_h}+Σλ_eu_e are distinct. Blocks: let Q map a letter to its block; Q(vector) is constant on block h. Choose the s_h as in [ZXZ, (7.4)] [C], fill with L=k−ΣW_r(m_h) ≥ c−1 blank columns, i of residue 0 and L−i of residue 1; by [ZXZ, Lemmas 7.6, 7.7] [C] at most c−1 values of i make two blocks coincide, and L+1 ≥ c values are available. ∎ This argument uses only that the word of blocks of α is T-periodic, equal to that of γ, and that every block occurs in it (Section 2 and the proof of Prop. 5); so we need not compare our blocks with the partition 𝒫_* of [ZXZ].

**Theorem 1 in case U, c ≥ 2.** Let C(m,2) ≤ gk. If m ≤ ℓ: Prop. 5 with n=0. If m=ℓ+n with 1 ≤ n ≤ g−1 (so m ≤ 2g): `C(m,2)−2ng = ((g+n)(g+n+1)−4ng)/2 = ((g−n)²+g+n)/2>0`, so k>2n, and Prop. 5 applies. If m ≥ 2g: [ZXZ, Lemma 7.14] gives sizes m_h with Σm_h=m and ΣW_r(m_h)+c−1 ≤ C(m,2)/g ≤ k; Prop. 6 applies. ∎

## 4. Case U with c = 1 (so r = g ≥ 2)

Let C(m,2) ≤ rk. If m ≤ r+1=ℓ, then p(k) ≥ ℓ ≥ m for every k (k=1 clear; k ≥ 2: (M0) for all e, blank columns of residue 0, blank rows; Lemma 4 gives 1+r). Let m=1+n, n ≥ r+1; then `k ≥ n(n+1)/(2r)`, and k ≥ 2.

**(a) One residue.** Taking all rows of one residue t, with the m lightest λ∈ℕ₀^r, gives p(k) ≥ m as soon as k ≥ W_r(m) (independence of the u_e; complete by blank columns). And W_r(m) ≤ C(m,2)/r for m ≥ 4r+1. Indeed D(m)=W_r(m)−C(m,2)/r satisfies D(2r)=r−1 and D(m+1)−D(m)=ρ_r(m)−m/r ≤ 0 for m ≥ 2r ([ZXZ, Lemmas 7.12, 7.13] [C]), and D(4r) ≤ 0: Σ_{m=2r}^{4r−1} m/r = 6r−1, while Σ_{m=2r}^{4r−1} ρ_r(m) equals 10, 14, 17 for r=2,3,4 and 4r for r ≥ 5 (ρ_r(m)=2 for r<m ≤ C(r+2,2)−1, and C(r+2,2)−1 ≥ 4r−1 for r ≥ 5); so D(4r)=0, −1, −3 for r=2,3,4, and −r for r ≥ 5. So the case n ≥ 4r is settled.

**(b) T=1, n<4r.** All rows have the same residue and all ρ_e=0. Use (M0) for all e, then the vectors of weight ≥ 2 in increasing weight. Total cost 1+(W_r(m)−r) ≤ C(m,2)/r ≤ k by [ZXZ, Lemma 7.13]. All vectors P+Σλ_eu_e are distinct.

**(c) T ≥ 2, r+1 ≤ n ≤ 2r.** Use (M0) for all e∈F, then n−r of the types (ρ_e, 2 hits by e), then blank columns of residue 0 and blank rows. All columns have residue 0. Cost 1+2(n−r) ≤ n(n+1)/(2r) ≤ k because (n−2r)(n−2r+1) ≥ 0. Lemma 4: at least 1+r+(n−r)=1+n=m vectors.

**(d) T ≥ 2, 2r<n<4r.** Since γ has least period T ≥ 2, it uses at least two letters. Then for each e∈F there is a residue t_e with γ_{t_e}≠x_e. Let i=n−2r, w=min(i,r), i'=i−w ≤ r−1. Rows:
 (M0) for all e; the r types (ρ_e; 2 hits by e); if i'>0, i' types (ρ_e; 3 hits by e) for i' distinct e; and w types (t_e; 1 hit by e) for w distinct e, each using one column of residue ρ_e−t_e≢0. Then blank columns of residue 0, blank rows.
 Cost: 1+2r+3i'+w. We have `n(n+1)/(2r) = 2r+1+2i+i(i+1)/(2r)`. If i ≤ r the cost is 2r+1+i, fine. If i=r+i': the cost is 3r+1+3i' and the bound is ≥ 4r+1+2i', fine since i' ≤ r. So the cost is ≤ k.
 *Main letters.* Let k_0=k−w be the number of columns of residue 0. A row of residue t with j hits in these columns shows there γ_t at least k_0−j times. If two rows with γ_t≠γ_{t'} and j,j' hits in the columns of residue 0 have equal vectors, compare the coefficient of γ_t: at least k_0−j for the first, at most j'+w for the second. So k_0 ≤ w+j+j'. If i ≤ r: j,j' ≤ 2, w=i, and k_0 ≥ 2r+1+2i−i ≥ i+5: impossible. If i>r: j,j' ≤ 3, w=r and k_0 ≥ 4r+1+2i'−r ≥ 3r+3 ≥ r+7: impossible. So rows with different main letters γ_t have different vectors.
 *Fixed main letter y.* The rows with γ_t=y have types: from residues ρ_e with x_e=y, the sets {0,1,2} or {0,1,2,3} times the unit vector of e; from residues t_e with γ_{t_e}=y (then x_e≠y), {0, unit of e}. (Several e may share a residue: then Λ_t contains the union of these sets, which is down-closed.) By Lemma 4 the number of vectors is at least 1+(number of non-zero types with main letter y), these non-zero types being distinct elements of ℕ₀^F. If no row at all had main letter y there is nothing to count; γ takes the value y so the blank row gives the 1.
 Sum over y: at least 2+r+r+i'+w=2+n>m. ∎

This completes the proof of Theorem 1.

## 5. Theorem 2

Put κ(1)=0, κ(j)=1+C(j−1,2) for j ≥ 2. For j ≥ 1: `f(j)=max{m : κ(m) ≤ j}`, and also f(0)=1.

**Lemma 7 [P].** For every k ≥ 1, p_{ϖ_g}(k)=U_g(k), and U_g(k) has the explicit form stated.

ϖ_g ∈ 𝒜_ℓ ([ZXZ, Lemma 4.4] [C]): residue 0 mod g carries x=1_{{3^j}}, residue i (1 ≤ i ≤ g−1) carries a constant letter c_i; the letters 0,1,c_1..c_{g−1} are distinct. For S with k_i columns of residue i, a row n≡−i sees the columns of residue i in x and the others in constants. Identify 0 and 1: row n≡−i then gives the cyclic shift by i of (k_0..k_{g−1}). [ZXZ, Lemma 5.6, Prop. 5.7, Cor. 5.8] [C]: the bipartite graph rows/columns of the 1's of x is a forest, and p_x(j)=f(j).
*Upper bound.* If the cyclic sequence (k_i) has no rotation symmetry, p(S) ≤ Σf(k_i) ([ZXZ, Lemma 4.1] [C]), and the k_i are not all equal (g ≥ 2). If it has a rotation symmetry of order d ≥ 2 (d maximal), rows in the d residues exchanged by it can have equal vectors only if they show the same number of 1's; let i run over a fundamental domain D={0..g/d−1}. The rows of the class of i show numbers of 1's; let b_1<...<b_R be the distinct positive ones, choose one row for each: these rows and the dk_i columns concerned span a forest (each row being joined only to the columns of its own residue), so R(R+1)/2 ≤ Σb ≤ R+dk_i−1 if R ≥ 1, i.e. κ(R+1) ≤ dk_i and R+1 ≤ f(dk_i). So p(S) ≤ Σ_{i∈D} f(dk_i) (also if R=0) < Σ_{i∈D} f(dk_i) + (g−g/d)f(0), which is the value of the sum for the g-tuple (dk_i (i∈D), 0,...,0), not all equal, with sum k. So p(S)<U_g(k).
*Lower bound.* Let (k_i) realise U_g(k); arrange it in non-increasing order. A non-increasing sequence, not constant, has no rotation symmetry. The word Tx (x without its first letter) is not eventually periodic, so by [ZXZ, Cor. 5.5] [C] p_{Tx}(j) ≥ f(j). Choose for each i a set of k_i columns gs+i, where the s form a pattern giving at least f(k_i) vectors in Tx; the corresponding rows are n=ga−i with a ≥ 1, so n ≥ 0. The rows of different residues have different vectors after identifying 0 and 1. So p ≥ Σf(k_i).
*Explicit form.* Without the condition "not all equal", the maximum M_g(k) of Σf(k_i) is the maximum of Σm_i with m_i ≥ 1, Σκ(m_i) ≤ k. The increments of κ are 1,1,2,3,4,... (from m to m+1: 1 for m=1, m−1 for m ≥ 2), non-decreasing, so the greedy choice is optimal: M_g(k)=g+k for k<g, then the formula with ε=0. Suppose all optimal choices are constant k_i=k/g. If a constant optimal choice has slack (k/g>κ(m)), move one unit: same or larger sum and not constant. So k=gκ(j), M=gj. For j=2, (3,1,2,...,2) has cost 2+0+(g−2)=g: not constant, same sum. For j ≥ 3 every choice with Σm_i=gj and not all m_i equal costs more than gκ(j) (κ(j+1)+κ(j−1)−2κ(j)=1 for j ≥ 3 and convexity), so there U_g=gj−1, reached with one m_i=j−1. (For j=1 one would have k=0.) ∎

**Upper estimate.** κ(m) ≥ C(m−1,2)=(m²−3m+2)/2, so by convexity M=M_g(k) satisfies 2k ≥ M²/g−3M+2g, i.e. `U_g(k) ≤ M ≤ (3g+√(g²+8gk))/2`. (E1)
Also M_g(k) ≤ g+k (each step costs at least 1).

**Lower bound for all α∈𝒜_ℓ, k ≥ 18g³.**

*Cases N, H*: p(k) ≥ k+g ≥ U_g(k).

*Case U, r ≥ 2.* One residue, two edges of F: p(k) ≥ m when k ≥ W_2(m). As L=ρ_2(t) satisfies L(L+1)/2 ≤ t, ρ_2(t)<√(2t) for t ≥ 1 and W_2(m) ≤ ∫_1^m √(2t)dt ≤ (2√2/3)m^{3/2}. So p(k) ≥ (9k²/8)^{1/3}−1. For k=Cg³, C ≥ 18, (E1) and √(g²+8gk) ≤ √(8gk)+g²/(2√(8gk)) give U ≤ √(2C)g²+1.5g+0.03, while p ≥ 1.04 C^{2/3}g²−1. The difference is g²√(2C)(1.04C^{1/6}/√2−1)−1.5g−1.03; it increases with C, and for C=18 it is ≥ 1.14g²−1.5g−1.03 ≥ 0.5 for g ≥ 2.

*Case U, r=1.* Then c=g ≥ 2, F={e}, e=(x,a;ρ), the blocks are {x,a} and singletons. Let η be the quotient word (letters → blocks) of α; it is T-periodic; let q be its least period. All g blocks occur, so q ≥ g.
 – *q=g.* Every block occurs exactly once per period. So α is, mod g, constant on g−1 residues with distinct letters outside {x,a}, and on the last one is a word x' over {x,a}, not eventually periodic. By [ZXZ, Cor. 5.5] [C] p_{x'}(j) ≥ f(j). The same holds for x' without its first letter. Exactly as in the lower bound of Lemma 7 (rows with a ≥ 1), p_α(k) ≥ U_g(k).
 – *q>g.* Choose g+1 residues t_0..t_g mod T, distinct mod q. Let 𝐦 be the largest integer with (g+1)C(𝐦,2) ≤ k−E, E=g(g+1)/2. For each i take 𝐦 rows of residue t_i with 0,1,...,𝐦−1 hits by e. Cost (g+1)C(𝐦,2). For fixed i the vectors are distinct. Let Q be the quotient map to blocks; Q(vector) depends only on i, as Q(u_e)=0. We complete by L=k−(g+1)C(𝐦,2) ≥ E blank columns (L is fixed): n_u columns of residue u, for u=1..T−1, and the rest (so that |S|=k) of residue 0. For a pair i≠i' put d(u)=e_{η(t_i+u)}−e_{η(t_{i'}+u)}. Not all d(u) are equal: if d(u)=d for all u, then either d=0 and t_i≡t_{i'} mod q, no; or d≠0 and η(t_i+u) is constant in u, so η is constant, no since g ≥ 2. Hence some u ≥ 1 has d(u)≠d(0); assign the pair to the last such u. Choose n_1,n_2,... in this order: for each pair assigned to u, the difference of the Q-vectors is, up to later choices which no longer change it, an affine function of n_u with coefficient d(u)−d(0)≠0, so one value of n_u at most is bad. (Changing n_u changes the number of columns of residue 0 by the opposite amount; for u' after the assigned u, d(u')=d(0).) So n_u ≤ number of pairs assigned to u works, and Σn_u ≤ C(g+1,2)=E. Then all vectors are distinct and p(k) ≥ (g+1)𝐦.
 By maximality (𝐦+1)𝐦>2(k−E)/(g+1), so 𝐦>√(2(k−E)/(g+1))−1/2, and p(k) ≥ √(2(g+1)(k−E))−(g+1)/2. Compare with (E1): it is enough that √(2(g+1)(k−E))−√(2gk) ≥ 2g+0.53. The left side is at least (2k−2(g+1)E)/(2√(2(g+1)k)); with 2(g+1)E=g(g+1)² ≤ 2.25g³ and g+1 ≤ 1.5g it is ≥ g(2C−2.25)/(2√(3C)) for k=Cg³, increasing in C, ≥ 2.29g for C=18, and 2.29g ≥ 2g+0.53 for g ≥ 2. ∎

With Lemma 7, L_ℓ(k)=U_g(k) for k ≥ 18g³. ∎

## 6. Most fragile points and dependencies
* Lemma 3 and move (M2): everything in case U rests on the exact control of all rows at each new column.
* Cited from [ZXZ], a preprint: Prop. 3.6 and Theorem A (case N), Lemmas 7.6, 7.7, 7.12, 7.13, 7.14 (case U), Lemmas 4.1, 4.4, Cor. 5.5, Lemma 5.6 to Cor. 5.8 (Theorem 2). If Theorem A failed, only case N would be affected.
* `check.py` checks integer inequalities on ranges and executes Prop. 5 and Section 4 (c), (d) on random words; it does not execute Section 4 (a), (b) or Prop. 6. The reviewer's own programs (`review/ref_*.py`) do. Tests are not part of the proof.
* Lean (`lean/Steps.lean`) checks move (M2), given what Lemma 3 supplies, and some of the integer inequalities (not the W_r bounds, nothing of Section 5); it does not prove the theorems.
