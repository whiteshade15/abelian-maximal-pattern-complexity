/-! Partial formal check for PROOF.md (Lean 4 core, no Mathlib). NOT the full theorems.
Contains: the exact statement of Theorem 1 as a definition (not proved here), the key move (M2)
of Section 2, and the integer inequalities of the counting steps. -/

/-- number of columns of S (a list) at which row n of α shows the letter a -/
def cnt (α : Nat → Nat) (S : List Nat) (n a : Nat) : Nat :=
  (S.filter (fun q => α (n + q) == a)).length

/-- "p_α(k) ≥ m": some k columns and m rows with pairwise different contents -/
def AtLeast (α : Nat → Nat) (k m : Nat) : Prop :=
  ∃ S : List Nat, S.Nodup ∧ S.length = k ∧ ∃ rows : Nat → Nat,
    ∀ i j, i < m → j < m → i ≠ j → ∃ a, cnt α S (rows i) a ≠ cnt α S (rows j) a

def InA (l : Nat) (α : Nat → Nat) : Prop :=
  (∀ n, α n < l) ∧ (∀ a, a < l → ∀ N, ∃ n, N ≤ n ∧ α n = a) ∧
  ¬ ∃ N p, 0 < p ∧ ∀ n, N ≤ n → α (n + p) = α n

/-- Statement of Theorem 1 (a definition, no proof in this file). -/
def Theorem1Statement : Prop :=
  ∀ l, 3 ≤ l → ∀ α, InA l α → ∀ m k, 1 ≤ m → 1 ≤ k →
    m * (m - 1) ≤ 2 * ((l - 1) * k) → AtLeast α k m

/-- Move (M2). `v i` is the letter of the limit word i places to the left of an occurrence of a.
Older rows zs are at distance good for v (blank), so the new column hits only the row z. -/
theorem moveM2 (α : Nat → Nat) (γ : Int → Nat) (T : Int) (v : Nat → Nat) (a : Nat) (ρ : Int)
    (hper : ∀ i j : Int, γ (i + T * j) = γ i)
    (occ : Nat → Prop)
    (hocc : ∀ N, ∃ Z, N ≤ Z ∧ occ Z)
    (hres : ∀ Z, occ Z → ∃ j : Int, (Z : Int) = ρ + T * j)
    (hlim : ∀ L, ∃ N, ∀ Z, occ Z → N ≤ Z → ∀ i, i ≤ L → α (Z - i) = v i)
    (hv0 : v 0 = a)
    (z : Nat) (zs : List Nat) (hlt : ∀ y ∈ zs, y < z)
    (hgood : ∀ y ∈ zs, v (z - y) = γ (ρ - ((z : Int) - y))) (B : Nat) :
    ∃ q, B ≤ q ∧ α (z + q) = a ∧ ∀ y ∈ zs, α (y + q) = γ ((y : Int) + q) := by
  obtain ⟨N, hN⟩ := hlim z
  obtain ⟨Z, hZ, ho⟩ := hocc (N + z + B)
  obtain ⟨j, hj⟩ := hres Z ho
  refine ⟨Z - z, by omega, ?_, ?_⟩
  · have h := hN Z ho (by omega) 0 (by omega)
    have e : z + (Z - z) = Z - 0 := by omega
    rw [e, h, hv0]
  · intro y hy
    have hy1 := hlt y hy
    have h := hN Z ho (by omega) (z - y) (by omega)
    have e : y + (Z - z) = Z - (z - y) := by omega
    rw [e, h, hgood y hy]
    have e2 : (y : Int) + ((Z - z : Nat) : Int) = (ρ - ((z : Int) - y)) + T * j := by omega
    rw [e2, hper]

/-! Counting inequalities (C(m,2) ≤ g k written m(m-1) ≤ 2 g k, over Int). -/

theorem sq_step (x : Int) : 0 ≤ x * (x - 1) := by
  rcases Int.lt_or_le x 1 with h | h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact Int.mul_nonneg (by omega) (by omega)

/-- cases N, H: k ≥ m - g -/
theorem caseNH (g m k : Int) (hg : 1 ≤ g) (h : m * (m - 1) ≤ 2 * (g * k)) : m - g ≤ k := by
  apply Int.not_lt.mp; intro hk
  have h1 : g * k ≤ g * (m - g - 1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have h2 := sq_step (m - g)
  have h3 : 0 ≤ g * (g - 1) := Int.mul_nonneg (by omega) (by omega)
  have h4 : m * (m - 1) - 2 * (g * (m - g - 1)) = (m-g)*((m-g)-1) + g*(g-1) + 2*g := by grind
  omega

/-- case U, c ≥ 2: m = g+1+n forces k ≥ 2n+1 -/
theorem caseU2 (g n k : Int) (hg : 1 ≤ g)
    (h : (g + 1 + n) * (g + n) ≤ 2 * (g * k)) : 2 * n + 1 ≤ k := by
  apply Int.not_lt.mp; intro hk
  have h1 : g * k ≤ g * (2 * n) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have h2 := sq_step (g - n)
  have h4 : (g+1+n)*(g+n) - 2*(g*(2*n)) = (g-n)*((g-n)-1) + 2*g := by grind
  omega

/-- case U, c = 1, (c): cost 1+2(n-r) -/
theorem caseU1c (r n k : Int) (hr : 1 ≤ r) (h : (n + 1) * n ≤ 2 * (r * k)) :
    1 + 2 * (n - r) ≤ k := by
  apply Int.not_lt.mp; intro hk
  have h1 : r * k ≤ r * (2 * (n - r)) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have h2 := sq_step (n - 2 * r + 1)
  have h4 : (n+1)*n - 2*(r*(2*(n-r))) = (n-2*r+1)*((n-2*r+1)-1) + 2*r := by grind
  omega

/-- (d), i ≤ r : n = 2r+i, k ≥ 2r+1+2i (hence cost 2r+1+i ≤ k and k - i ≥ i+5 for r ≥ 2) -/
theorem caseU1d (r i k : Int) (hr : 2 ≤ r) (hi : 0 ≤ i)
    (h : (2*r + i + 1) * (2*r + i) ≤ 2 * (r * k)) :
    2 * r + 1 + 2 * i ≤ k ∧ 2 * r + 1 + i ≤ k ∧ i + 5 ≤ k - i := by
  have key : 2 * r + 1 + 2 * i ≤ k := by
    apply Int.not_lt.mp; intro hk
    have h1 : r * k ≤ r * (2 * r + 2 * i) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    have h2 : 0 ≤ i * (i + 1) := Int.mul_nonneg hi (by omega)
    have h4 : (2*r+i+1)*(2*r+i) - 2*(r*(2*r+2*i)) = i*(i+1) + 2*r := by grind
    omega
  omega

/-- (d), i = r + j, 1 ≤ j ≤ r : cost 3r+1+3j ≤ k and k - r ≥ r + 7 -/
theorem caseU1d' (r j k : Int) (hr : 2 ≤ r) (hj : 1 ≤ j) (hjr : j ≤ r)
    (h : (2*r + (r+j) + 1) * (2*r + (r+j)) ≤ 2 * (r * k)) :
    3 * r + 1 + 3 * j ≤ k ∧ r + 7 ≤ k - r := by
  have := caseU1d r (r + j) k hr (by omega) h
  omega

/-- number of pairs (block, edge): (g-r) r ≥ g-1 -/
theorem pairs (g r : Int) (h1 : 1 ≤ r) (h2 : r ≤ g - 1) : g - 1 ≤ (g - r) * r := by
  have h : 0 ≤ (r - 1) * (g - r - 1) := Int.mul_nonneg (by omega) (by omega)
  have e : (r-1)*(g-r-1) = (g-r)*r - (g-1) := by grind
  omega

#print axioms moveM2
#print axioms caseNH
#print axioms caseU2
#print axioms caseU1c
#print axioms caseU1d'
#print axioms pairs
