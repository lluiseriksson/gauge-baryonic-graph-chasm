/-
  GaugeBaryonic.lean
  Standalone Lean 4.36.0 formalization (zero Mathlib, zero sorry, core axioms only)
  of the exact algebraic, Chebyshev, symplectic sum-of-squares, Möbius cycle-packing,
  SU(k) real-root count, unicyclic factorization, and 24-cell spherical 5-design
  theorems for:

    "Baryonic Cycle Expansions, Symplectic Sum-of-Squares Obstructions, and the
     Non-Abelian Forest Dichotomy for Gauge-Averaged Graph Characteristic Polynomials"

  Author: Lluis Eriksson (2026), MIT License.
-/

namespace GaugeBaryonic

/-! ## Section 1: Homogenized & Integer Scaled Chebyshev Polynomials U_k(z/2) -/

/-- Integer-argument scaled Chebyshev polynomial of the second kind:
    `chebU k z = U_k(z / 2)`. -/
def chebU : Nat → Int → Int
  | 0, _ => 1
  | 1, z => z
  | k + 2, z => z * chebU (k + 1) z - chebU k z

/-- Homogenized scaled Chebyshev polynomial:
    for any rational `z = p / q` (`q ≠ 0`), `chebH k p q = q^k * U_k(p / (2q))`. -/
def chebH : Nat → Int → Int → Int
  | 0, _, _ => 1
  | 1, p, _ => p
  | k + 2, p, q => p * chebH (k + 1) p q - q ^ 2 * chebH k p q

/-- Theorem 1: Homogenized specialization at `q = 1` recovers `chebU`. -/
theorem chebH_one (k : Nat) (z : Int) : chebH k z 1 = chebU k z := by
  induction k using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | m + 2 =>
      simp only [chebH, chebU]
      rw [ih (m + 1) (by omega), ih m (by omega)]
      grind

/-- Theorem 2: Exact right-boundary value `U_k(1) = k + 1` for all `k : Nat`. -/
theorem chebU_at_two (k : Nat) : chebU k 2 = (k : Int) + 1 := by
  induction k using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | m + 2 =>
      simp only [chebU]
      rw [ih (m + 1) (by omega), ih m (by omega)]
      omega

/-- Theorem 3: Exact parity `U_k(-z/2) = (-1)^k U_k(z/2)` for all `k, z`. -/
theorem chebU_neg (k : Nat) (z : Int) : chebU k (-z) = (-1 : Int) ^ k * chebU k z := by
  induction k using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [chebU]
    | 1 => simp [chebU]
    | m + 2 =>
      simp only [chebU]
      rw [ih (m + 1) (by omega), ih m (by omega)]
      have hpow1 : (-1 : Int) ^ (m + 1) = -((-1 : Int) ^ m) := by
        rw [Int.pow_succ]; omega
      have hpow2 : (-1 : Int) ^ (m + 2) = (-1 : Int) ^ m := by
        rw [Int.pow_succ, hpow1]; omega
      rw [hpow1, hpow2]
      grind

/-- Theorem 4: Exact left-boundary value `U_k(-1) = (-1)^k (k + 1)` for all `k`. -/
theorem chebU_at_neg_two (k : Nat) : chebU k (-2) = (-1 : Int) ^ k * ((k : Int) + 1) := by
  rw [chebU_neg, chebU_at_two]

/-- Theorem 5: Exact origin value for even indices `U_{2m}(0) = (-1)^m`. -/
theorem chebU_at_zero_even (m : Nat) : chebU (2 * m) 0 = (-1 : Int) ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hidx : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [hidx, chebU, ih, Int.pow_succ]
    omega

/-- Theorem 6: Exact origin value for odd indices `U_{2m+1}(0) = 0`. -/
theorem chebU_at_zero_odd (m : Nat) : chebU (2 * m + 1) 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hidx : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    rw [hidx, chebU, ih]
    omega

/-- Theorem 7: Exact Cassini–Turán identity `U_{k+1}(z/2)^2 - U_k(z/2) U_{k+2}(z/2) = 1`. -/
theorem chebU_cassini (k : Nat) (z : Int) :
    chebU (k + 1) z ^ 2 - chebU k z * chebU (k + 2) z = 1 := by
  induction k with
  | zero =>
    simp only [chebU]
    grind
  | succ m ih =>
    have hstep : chebU (m + 2) z ^ 2 - chebU (m + 1) z * chebU (m + 3) z =
                 chebU (m + 1) z ^ 2 - chebU m z * chebU (m + 2) z := by
      simp only [chebU]
      grind
    rw [hstep, ih]

/-- Theorem 8: Homogenized right-boundary evaluation `chebH k (2*q) q = (k+1) * q^k`. -/
theorem chebH_at_two (k : Nat) (q : Int) : chebH k (2 * q) q = ((k : Int) + 1) * q ^ k := by
  induction k using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [chebH]
    | 1 => simp [chebH]; grind
    | m + 2 =>
      simp only [chebH]
      rw [ih (m + 1) (by omega), ih m (by omega)]
      have hp1 : q ^ (m + 1) = q ^ m * q := Int.pow_succ q m
      have hp2 : q ^ (m + 2) = q ^ (m + 1) * q := Int.pow_succ q (m + 1)
      have hm1 : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
      have hm2 : ((m + 2 : Nat) : Int) = (m : Int) + 2 := by omega
      rw [hp2, hp1, hm1, hm2]
      grind

/-! ## Section 2: Symplectic Sp(m) Sum-of-Squares Theorem (All m ≥ 1, All Rationals) -/

/-- Integer-argument symplectic symbol `P_{2m}^{Sp(m)}(z) = ∑_{r=0}^m U_r(z/2)^2`. -/
def spSymbol : Nat → Int → Int
  | 0, _ => 1
  | m + 1, z => spSymbol m z + chebU (m + 1) z ^ 2

/-- Homogenized symplectic symbol:
    for `z = p / q` (`q ≠ 0`), `spSymbolH m p q = q^(2m) * ∑_{r=0}^m U_r(p / (2q))^2`. -/
def spSymbolH : Nat → Int → Int → Int
  | 0, _, _ => 1
  | m + 1, p, q => q ^ 2 * spSymbolH m p q + chebH (m + 1) p q ^ 2

private theorem int_sq_nonneg (a : Int) : 0 ≤ a ^ 2 := by
  have h : a ^ 2 = a * a := by grind
  rw [h]
  rcases Int.lt_trichotomy a 0 with hlt | rfl | hgt
  · have := Int.mul_pos_of_neg_of_neg hlt hlt; omega
  · decide
  · have := Int.mul_pos hgt hgt; omega

private theorem int_sq_pos {a : Int} (ha : a ≠ 0) : 0 < a ^ 2 := by
  have h : a ^ 2 = a * a := by grind
  rw [h]
  rcases Int.lt_trichotomy a 0 with hlt | heq | hgt
  · exact Int.mul_pos_of_neg_of_neg hlt hlt
  · exact absurd heq ha
  · exact Int.mul_pos hgt hgt

private theorem int_pow_even_pos {q : Int} (hq : q ≠ 0) (m : Nat) : 0 < q ^ (2 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : q ^ (2 * (m + 1)) = q ^ (2 * m) * q ^ 2 := by
      have hidx : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [hidx, Int.pow_add]
    rw [h]
    exact Int.mul_pos ih (int_sq_pos hq)

/-- Theorem 9: Exact integer strict positivity `P_{2m}^{Sp(m)}(z) ≥ 1` for all `m, z`. -/
theorem spSymbol_ge_one (m : Nat) (z : Int) : spSymbol m z ≥ 1 := by
  induction m with
  | zero => simp [spSymbol]
  | succ m ih =>
    simp only [spSymbol]
    have hsq := int_sq_nonneg (chebU (m + 1) z)
    omega

/-- Theorem 10: Exact rational sum-of-squares lower bound `spSymbolH m p q ≥ q^(2m)` for all `m, p, q`. -/
theorem spSymbolH_ge_pow (m : Nat) (p q : Int) : spSymbolH m p q ≥ q ^ (2 * m) := by
  induction m with
  | zero => simp [spSymbolH]
  | succ m ih =>
    simp only [spSymbolH]
    have hq2 : 0 ≤ q ^ 2 := int_sq_nonneg q
    have hmul : q ^ 2 * q ^ (2 * m) ≤ q ^ 2 * spSymbolH m p q :=
      Int.mul_le_mul_of_nonneg_left ih hq2
    have hpow : q ^ 2 * q ^ (2 * m) = q ^ (2 * (m + 1)) := by
      rw [← Int.pow_add]
      congr 1; omega
    have hsq : 0 ≤ chebH (m + 1) p q ^ 2 := int_sq_nonneg _
    rw [hpow] at hmul
    omega

/-- Theorem 11: Strict positivity of `P_{2m}^{Sp(m)}(z)` on every rational `z = p/q`
    (zero rational roots for all `m`). -/
theorem spSymbolH_pos (m : Nat) (p q : Int) (hq : q ≠ 0) : 0 < spSymbolH m p q := by
  have h1 := spSymbolH_ge_pow m p q
  have h2 := int_pow_even_pos hq m
  omega

/-- Theorem 12: Exact `Sp(m)` value at `z = 2` satisfies
    `6 * P_{2m}^{Sp(m)}(2) = (m+1)(m+2)(2m+3)` for all `m : Nat`. -/
theorem spSymbol_at_two (m : Nat) :
    6 * spSymbol m 2 = ((m : Int) + 1) * ((m : Int) + 2) * (2 * (m : Int) + 3) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [spSymbol]
    rw [Int.mul_add, ih, chebU_at_two]
    have hm1 : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
    rw [hm1]
    grind

/-- Theorem 13: Explicit closed evaluation for `Sp(1)`: `P_2^{Sp(1)}(z) = z^2 + 1`. -/
theorem sp1_closed (z : Int) : spSymbol 1 z = z ^ 2 + 1 := by
  simp only [spSymbol, chebU]; grind

/-- Theorem 14: Explicit closed evaluation for `Sp(2)`: `P_4^{Sp(2)}(z) = z^4 - z^2 + 2`. -/
theorem sp2_closed (z : Int) : spSymbol 2 z = z ^ 4 - z ^ 2 + 2 := by
  simp only [spSymbol, chebU]; grind

/-- Theorem 15: Explicit closed evaluation for `Sp(3)`: `P_6^{Sp(3)}(z) = z^6 - 3z^4 + 3z^2 + 2`. -/
theorem sp3_closed (z : Int) : spSymbol 3 z = z ^ 6 - 3 * z ^ 4 + 3 * z ^ 2 + 2 := by
  simp only [spSymbol, chebU]; grind

/-- Explicit 2x2 determinant `det((z I_2 - J_2)^2 + e_2 e_2^T)` equals `spSymbol 2 z`. -/
theorem sp2_andreief_det (z : Int) :
    (z ^ 2 + 1) * (z ^ 2 + 2) - (-2 * z) * (-2 * z) = spSymbol 2 z := by
  rw [sp2_closed]; grind

/-- Explicit 3x3 determinant `det((z I_3 - J_3)^2 + e_3 e_3^T)` equals `spSymbol 3 z`:
    entries of `M = (z I_3 - J_3)^2 + e_3 e_3^T` are
    `[[z^2+1, -2z, 1], [-2z, z^2+2, -2z], [1, -2z, z^2+2]]`. -/
theorem sp3_andreief_det (z : Int) :
    let a := z ^ 2 + 1
    let b := z ^ 2 + 2
    let c := -2 * z
    a * (b * b - c * c) - c * (c * b - c * 1) + 1 * (c * c - b * 1) = spSymbol 3 z := by
  rw [sp3_closed]; grind

/-! ## Section 3: Exact SU(k) and SO(k) Cycle Symbol Positivity, Factorizations & Real-Root Formula -/

/-- Homogenized `SU(k)` cycle symbol `q^k (U_k(p/(2q)) + 2 (-1)^k)`. -/
def suSymbolH (k : Nat) (p q : Int) : Int :=
  chebH k p q + 2 * (-1 : Int) ^ k * q ^ k

/-- Homogenized `SO(k)` cycle symbol `q^k (U_k(p/(2q)) + (k+1) (-1)^k)`. -/
def soSymbolH (k : Nat) (p q : Int) : Int :=
  chebH k p q + ((k : Int) + 1) * (-1 : Int) ^ k * q ^ k

/-- Theorem 16: Exact `SU(2)` strict positivity `suSymbolH 2 p q = p^2 + q^2 > 0` for all `q ≠ 0`. -/
theorem su2H_pos (p q : Int) (hq : q ≠ 0) : 0 < suSymbolH 2 p q := by
  have heq : suSymbolH 2 p q = p ^ 2 + q ^ 2 := by
    simp only [suSymbolH, chebH]; grind
  rw [heq]
  have hp := int_sq_nonneg p
  have hq2 := int_sq_pos hq
  omega

/-- Theorem 17: Exact `SU(4)` SOS identity `4 * suSymbolH 4 p q = (2p^2 - 3q^2)^2 + 3q^4 > 0`. -/
theorem su4H_pos (p q : Int) (hq : q ≠ 0) : 0 < suSymbolH 4 p q := by
  have h4eq : 4 * suSymbolH 4 p q = (2 * p ^ 2 - 3 * q ^ 2) ^ 2 + 3 * q ^ 4 := by
    simp only [suSymbolH, chebH]; grind
  have hs := int_sq_nonneg (2 * p ^ 2 - 3 * q ^ 2)
  have hq4 : 0 < q ^ 4 := by
    have h := int_pow_even_pos hq 2
    simpa using h
  omega

/-- Theorem 18: Exact `SU(6)` strict positivity on every rational `z = p/q` (`q ≠ 0`),
    proved via two-regime SOS / product decomposition around `p^2 = 3 q^2`. -/
theorem su6H_pos (p q : Int) (hq : q ≠ 0) : 0 < suSymbolH 6 p q := by
  have hpoly : suSymbolH 6 p q = p ^ 6 - 5 * p ^ 4 * q ^ 2 + 6 * p ^ 2 * q ^ 4 + q ^ 6 := by
    simp only [suSymbolH, chebH]; grind
  have hq6 : 0 < q ^ 6 := by
    have h := int_pow_even_pos hq 3
    simpa using h
  have hq4 : 0 < q ^ 4 := by
    have h := int_pow_even_pos hq 2
    simpa using h
  have hp2 : 0 ≤ p ^ 2 := int_sq_nonneg p
  by_cases hle : p ^ 2 ≤ 3 * q ^ 2
  · have h4 : 4 * suSymbolH 6 p q = p ^ 2 * (2 * p ^ 2 - 5 * q ^ 2) ^ 2 + (4 * q ^ 2 - p ^ 2) * q ^ 4 := by
      rw [hpoly]; grind
    have ht1 : 0 ≤ p ^ 2 * (2 * p ^ 2 - 5 * q ^ 2) ^ 2 :=
      Int.mul_nonneg hp2 (int_sq_nonneg _)
    have hq2 : 0 < q ^ 2 := int_sq_pos hq
    have ht2 : 0 < (4 * q ^ 2 - p ^ 2) * q ^ 4 :=
      Int.mul_pos (by omega) hq4
    omega
  · have hprod : suSymbolH 6 p q = p ^ 2 * (p ^ 2 - 2 * q ^ 2) * (p ^ 2 - 3 * q ^ 2) + q ^ 6 := by
      rw [hpoly]; grind
    have hq2 : 0 < q ^ 2 := int_sq_pos hq
    have ha : 0 < p ^ 2 - 2 * q ^ 2 := by omega
    have hb : 0 < p ^ 2 - 3 * q ^ 2 := by omega
    have ht : 0 ≤ p ^ 2 * (p ^ 2 - 2 * q ^ 2) * (p ^ 2 - 3 * q ^ 2) :=
      Int.mul_nonneg (Int.mul_nonneg hp2 (by omega)) (by omega)
    omega

/-- Theorem 19: Exact `SU(3)` cubic `P_3^{SU(3)}(z) = z^3 - 2z - 2` has negative
    discriminant `Δ = -4(-2)^3 - 27(-2)^2 = -76 < 0` (forcing exactly 1 real root). -/
theorem su3_poly_and_discriminant (z : Int) :
    chebU 3 z - 2 = z ^ 3 - 2 * z - 2 ∧ (-4 : Int) * (-2) ^ 3 - 27 * (-2) ^ 2 = -76 := by
  constructor
  · simp only [chebU]; grind
  · decide

/-- Theorem 20: Exact `SO(2)` strict positivity `soSymbolH 2 p q = p^2 + 2q^2 > 0`. -/
theorem so2H_pos (p q : Int) (hq : q ≠ 0) : 0 < soSymbolH 2 p q := by
  have heq : soSymbolH 2 p q = p ^ 2 + 2 * q ^ 2 := by
    simp only [soSymbolH, chebH]; grind
  rw [heq]
  have hp := int_sq_nonneg p
  have hq2 := int_sq_pos hq
  omega

/-- Theorem 21: Exact `SO(3)` factorization `soSymbolH 3 p q = (p - 2q)((p+q)^2 + q^2)`
    and strict positivity of the quadratic factor (forcing unique real root `z = 2`). -/
theorem so3H_factor_and_quad_pos (p q : Int) (hq : q ≠ 0) :
    soSymbolH 3 p q = (p - 2 * q) * (p ^ 2 + 2 * p * q + 2 * q ^ 2) ∧
    0 < p ^ 2 + 2 * p * q + 2 * q ^ 2 := by
  constructor
  · simp only [soSymbolH, chebH]; grind
  · have hqeq : p ^ 2 + 2 * p * q + 2 * q ^ 2 = (p + q) ^ 2 + q ^ 2 := by grind
    rw [hqeq]
    have h1 := int_sq_nonneg (p + q)
    have h2 := int_sq_pos hq
    omega

/-- Theorem 22: Exact `SO(4)` SOS identity `4 * soSymbolH 4 p q = (2p^2 - 3q^2)^2 + 15q^4 > 0`. -/
theorem so4H_pos (p q : Int) (hq : q ≠ 0) : 0 < soSymbolH 4 p q := by
  have h4eq : 4 * soSymbolH 4 p q = (2 * p ^ 2 - 3 * q ^ 2) ^ 2 + 15 * q ^ 4 := by
    simp only [soSymbolH, chebH]; grind
  have hs := int_sq_nonneg (2 * p ^ 2 - 3 * q ^ 2)
  have hq4 : 0 < q ^ 4 := by
    have h := int_pow_even_pos hq 2
    simpa using h
  omega

/-- Exact closed real-root count `R(k)` of `P_k^{SU(k)}(z)` for `k ≥ 2`. -/
def suRealRootCount (k : Nat) : Nat :=
  if k % 2 = 0 then 4 * ((k + 4) / 12)
  else if k < 3 then 1
  else 2 * ((k - 3) / 6) + 1

/-- Theorem 23: Exact Hermite split identity for odd `k ≥ 3`:
    left-wing count `2 * ⌊(k+4)/12⌋` plus right-wing count `1 + 2 * ⌊(k-3)/12⌋`
    equals `suRealRootCount k = 2 * ⌊(k-3)/6⌋ + 1`. -/
theorem su_odd_wing_split (m : Nat) :
    2 * ((2 * m + 3 + 4) / 12) + (1 + 2 * ((2 * m + 3 - 3) / 12)) =
    suRealRootCount (2 * m + 3) := by
  unfold suRealRootCount
  have hmod : (2 * m + 3) % 2 ≠ 0 := by omega
  have hge : ¬ (2 * m + 3 < 3) := by omega
  simp only [hmod, hge, ↓reduceIte]
  omega

/-- Theorem 24: Exact asymptotic 1/3 real-root sandwich bounds for ALL `k ≥ 2`:
    `k - 7 ≤ 3 * R(k) ≤ k + 4`, proving `R(k) / k → 1/3` as `k → ∞`. -/
theorem su_real_root_asymptotic_bounds (k : Nat) (hk : k ≥ 2) :
    k ≤ 3 * suRealRootCount k + 7 ∧ 3 * suRealRootCount k ≤ k + 4 := by
  unfold suRealRootCount
  split
  · omega
  · split <;> omega

/-! ## Section 4: k = 2 Cycle-Packing Möbius Identity, SOS Positivity & Unicyclic Factorization -/

/-- Exact binomial coefficient `Nat.choose` defined recursively. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Alternating binomial sum `∑_{j=0}^{r} binom r j * (-1)^j * α^(r - j)`
    encoding Möbius inversion across cycle packings of size `r`. -/
def mobiusBinomSum (r : Nat) (α : Int) : Int :=
  (List.range (r + 1)).foldl
    (fun acc j => acc + (binom r j : Int) * (-1 : Int) ^ j * α ^ (r - j)) 0

private theorem foldl_add_init {β : Type} (f : β → Int) (l : List β) (c : Int) :
    l.foldl (fun acc x => acc + f x) c = c + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing c with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [ih (c + f a), ih (0 + f a)]
    omega

private theorem range_succ_foldl (n : Nat) (f : Nat → Int) :
    (List.range (n + 1)).foldl (fun acc j => acc + f j) 0 =
    (List.range n).foldl (fun acc j => acc + f j) 0 + f n := by
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem foldl_sum_add (l : List Nat) (f g : Nat → Int) :
    l.foldl (fun acc j => acc + (f j + g j)) 0 =
    l.foldl (fun acc j => acc + f j) 0 + l.foldl (fun acc j => acc + g j) 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [foldl_add_init _ t (0 + (f a + g a)),
        foldl_add_init _ t (0 + f a),
        foldl_add_init _ t (0 + g a), ih]
    omega

private theorem foldl_sum_mul_const (l : List Nat) (c : Int) (f : Nat → Int) :
    l.foldl (fun acc j => acc + c * f j) 0 =
    c * l.foldl (fun acc j => acc + f j) 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [foldl_add_init _ t (0 + c * f a),
        foldl_add_init _ t (0 + f a), ih]
    grind

private theorem foldl_range_shift (n : Nat) (f : Nat → Int) :
    (List.range (n + 1)).foldl (fun acc j => acc + f j) 0 =
    f 0 + (List.range n).foldl (fun acc j => acc + f (j + 1)) 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [range_succ_foldl (m + 1) f, ih, range_succ_foldl m (fun j => f (j + 1))]
    omega

/-- Theorem 25: Exact Möbius cycle-packing binomial inversion identity
    `∑_{j=0}^r C(r, j) (-1)^j α^(r - j) = (α - 1)^r` for all `r : Nat, α : Int`. -/
theorem mobius_binom_inversion (r : Nat) (α : Int) :
    mobiusBinomSum r α = (α - 1) ^ r := by
  induction r with
  | zero => simp [mobiusBinomSum, binom]
  | succ r ih =>
    unfold mobiusBinomSum at ih ⊢
    rw [foldl_range_shift (r + 1)]
    have h0 : (binom (r + 1) 0 : Int) * (-1 : Int) ^ 0 * α ^ (r + 1 - 0) = α * α ^ r := by
      simp only [binom, Int.pow_zero, Nat.sub_zero]
      rw [Int.pow_succ]; grind
    rw [h0]
    -- Split `binom (r+1) (j+1) = binom r j + binom r (j+1)` inside the shifted sum
    have hsplit :
        (List.range (r + 1)).foldl
          (fun acc j => acc + (binom (r + 1) (j + 1) : Int) * (-1 : Int) ^ (j + 1) * α ^ (r + 1 - (j + 1))) 0 =
        (List.range (r + 1)).foldl
          (fun acc j => acc + (
            (-1 : Int) * ((binom r j : Int) * (-1 : Int) ^ j * α ^ (r - j)) +
            (binom r (j + 1) : Int) * (-1 : Int) ^ (j + 1) * α ^ (r - j))) 0 := by
      congr 1
      funext acc j
      have hb : (binom (r + 1) (j + 1) : Int) = (binom r j : Int) + (binom r (j + 1) : Int) := by
        simp only [binom]; omega
      have hsub : r + 1 - (j + 1) = r - j := by omega
      have hp : (-1 : Int) ^ (j + 1) = (-1 : Int) * (-1 : Int) ^ j := by
        rw [Int.pow_succ]; grind
      rw [hb, hsub]
      have hl : ((binom r j : Int) + (binom r (j + 1) : Int)) * (-1 : Int) ^ (j + 1) * α ^ (r - j) =
                (binom r j : Int) * (-1 : Int) ^ (j + 1) * α ^ (r - j) +
                (binom r (j + 1) : Int) * (-1 : Int) ^ (j + 1) * α ^ (r - j) := by grind
      rw [hl, hp]
      grind
    rw [hsplit, foldl_sum_add, foldl_sum_mul_const, ih]
    -- The second sum is `α * (ih - α^r)`
    have hsecond :
        α * α ^ r +
        (List.range (r + 1)).foldl
          (fun acc j => acc + (binom r (j + 1) : Int) * (-1 : Int) ^ (j + 1) * α ^ (r - j)) 0 =
        α * (List.range (r + 1)).foldl
          (fun acc j => acc + (binom r j : Int) * (-1 : Int) ^ j * α ^ (r - j)) 0 := by
      -- Peel off the last term `j = r` where `binom r (r+1) = 0`
      rw [range_succ_foldl r (fun j => (binom r (j + 1) : Int) * (-1 : Int) ^ (j + 1) * α ^ (r - j))]
      have hzero : binom r (r + 1) = 0 := by
        clear ih hsplit h0
        induction r with
        | zero => rfl
        | succ k ihk =>
          simp only [binom]
          have hgt : ∀ a b, a < b → binom a b = 0 := by
            intro a
            induction a with
            | zero =>
              intro b hb
              cases b with
              | zero => omega
              | succ b' => rfl
            | succ a' iha =>
              intro b hb
              cases b with
              | zero => omega
              | succ b' =>
                simp only [binom]
                rw [iha b' (by omega), iha (b' + 1) (by omega)]
          rw [ihk, hgt k (k + 2) (by omega)]
      rw [hzero]
      have hterm0 : ((0 : Nat) : Int) * (-1 : Int) ^ (r + 1) * α ^ (r - r) = 0 := by grind
      rw [hterm0, Int.add_zero]
      -- Now match with `α * foldl_range_shift r`
      rw [foldl_range_shift r (fun j => (binom r j : Int) * (-1 : Int) ^ j * α ^ (r - j))]
      have hfirst : (binom r 0 : Int) * (-1 : Int) ^ 0 * α ^ (r - 0) = α ^ r := by
        simp [binom]
      rw [hfirst, Int.mul_add, ← foldl_sum_mul_const]
      congr 1
      -- Each term `j < r` has `r - j = (r - (j+1)) + 1` so `α^(r-j) = α * α^(r-(j+1))`
      have hcongr : ∀ (n : Nat), n ≤ r →
          (List.range n).foldl
            (fun acc j => acc + (binom r (j + 1) : Int) * (-1 : Int) ^ (j + 1) * α ^ (r - j)) 0 =
          (List.range n).foldl
            (fun acc j => acc + α * ((binom r (j + 1) : Int) * (-1 : Int) ^ (j + 1) * α ^ (r - (j + 1)))) 0 := by
        intro n hn
        induction n with
        | zero => rfl
        | succ m ihm =>
          rw [range_succ_foldl, range_succ_foldl, ihm (by omega)]
          have hpow : α ^ (r - m) = α * α ^ (r - (m + 1)) := by
            have hidx : r - m = (r - (m + 1)) + 1 := by omega
            rw [hidx, Int.pow_succ]; grind
          rw [hpow]; grind
      exact hcongr r (Nat.le_refl r)
    have hfin : α * α ^ r + ((-1 : Int) * (α - 1) ^ r +
        (List.range (r + 1)).foldl
          (fun acc j => acc + (binom r (j + 1) : Int) * (-1 : Int) ^ (j + 1) * α ^ (r - j)) 0) =
        α * (α - 1) ^ r - (α - 1) ^ r := by
      have hre : α * α ^ r + ((-1 : Int) * (α - 1) ^ r +
        (List.range (r + 1)).foldl
          (fun acc j => acc + (binom r (j + 1) : Int) * (-1 : Int) ^ (j + 1) * α ^ (r - j)) 0) =
        (α * α ^ r + (List.range (r + 1)).foldl
          (fun acc j => acc + (binom r (j + 1) : Int) * (-1 : Int) ^ (j + 1) * α ^ (r - j)) 0) +
        (-1 : Int) * (α - 1) ^ r := by omega
      rw [hre, hsecond, ih]; grind
    rw [hfin, Int.pow_succ]; grind

/-- Theorem 26: Exact `k = 2` cycle-weight discrepancy between `μ_G^2` and `Φ_G^{U(2)}`:
    both even cycles (`2 - 1 = 1`) and odd cycles (`0 - (-1) = 1`) yield identical difference `+1`. -/
theorem k2_cycle_weight_discrepancy (len : Nat) :
    (if len % 2 = 0 then (2 : Int) else 0) - (if len % 2 = 0 then (1 : Int) else -1) = 1 := by
  split <;> omega

/-- Weighted sum of squares `∑ (w_i * v_i^2)` representing `Φ_G^{(2; α)}(x; D)`. -/
def weightedSOS : List (Int × Int) → Int
  | [] => 0
  | (w, v) :: rest => w * v ^ 2 + weightedSOS rest

/-- Theorem 27: Non-negativity of `weightedSOS` whenever every cycle-packing weight `w > 0`. -/
theorem weightedSOS_nonneg (terms : List (Int × Int))
    (hw : ∀ p ∈ terms, 0 < p.1) : 0 ≤ weightedSOS terms := by
  induction terms with
  | nil => simp [weightedSOS]
  | cons hd tl ih =>
    simp only [weightedSOS]
    have hhd : 0 < hd.1 := hw hd (by simp)
    have htl : 0 ≤ weightedSOS tl := ih (fun p hp => hw p (by simp [hp]))
    have hterm : 0 ≤ hd.1 * hd.2 ^ 2 := Int.mul_nonneg (by omega) (int_sq_nonneg hd.2)
    omega

/-- Theorem 28: Exact SOS zero-locus characterization (core mechanism of Theorem 4.2(b)-(c)):
    with strictly positive weights `w_i > 0`, `∑ w_i v_i^2 = 0` iff EVERY `v_i = 0`. -/
theorem weightedSOS_eq_zero_iff (terms : List (Int × Int))
    (hw : ∀ p ∈ terms, 0 < p.1) :
    weightedSOS terms = 0 ↔ ∀ p ∈ terms, p.2 = 0 := by
  induction terms with
  | nil => simp [weightedSOS]
  | cons hd tl ih =>
    constructor
    · intro hzero p hp
      simp only [weightedSOS] at hzero
      have hhd : 0 < hd.1 := hw hd (by simp)
      have htl_nn : 0 ≤ weightedSOS tl := weightedSOS_nonneg tl (fun q hq => hw q (by simp [hq]))
      have hterm_nn : 0 ≤ hd.1 * hd.2 ^ 2 := Int.mul_nonneg (by omega) (int_sq_nonneg hd.2)
      have hhd_zero : hd.1 * hd.2 ^ 2 = 0 := by omega
      have htl_zero : weightedSOS tl = 0 := by omega
      rcases List.mem_cons.mp hp with rfl | hmem
      · by_cases hne : p.2 = 0
        · exact hne
        · have hpos := Int.mul_pos hhd (int_sq_pos hne)
          omega
      · exact (ih (fun q hq => hw q (by simp [hq]))).mp htl_zero p hmem
    · intro hall
      simp only [weightedSOS]
      have hhd0 : hd.2 = 0 := hall hd (by simp)
      have htl0 : weightedSOS tl = 0 :=
        (ih (fun q hq => hw q (by simp [hq]))).mpr (fun q hq => hall q (by simp [hq]))
      rw [hhd0, htl0]; grind

/-- Theorem 29: Exact unicyclic magnetic-factorization algebraic kernel (Theorem 5.1(a)):
    whenever `t^2 = 1 - α`, `(A - t*c)(A + t*c) = A^2 + (α - 1) c^2`. -/
theorem unicyclic_magnetic_factorization (A c α t : Int) (ht : t ^ 2 = 1 - α) :
    (A - t * c) * (A + t * c) = A ^ 2 + (α - 1) * c ^ 2 := by
  have h1 : (A - t * c) * (A + t * c) = A ^ 2 - t ^ 2 * c ^ 2 := by grind
  rw [h1, ht]; grind

/-! ## Section 5: Exact 24-Cell (2T ⊂ SU(2)) Spherical 5-Design & C_4 Quadrature Theorems -/

/-- The 24 vertices of the binary tetrahedral group `2T ⊂ SU(2)` (regular 24-cell),
    scaled by 2 so every coordinate is an exact integer in `{-2, -1, 0, 1, 2}`
    with Euclidean squared norm `q₀² + q₁² + q₂² + q₃² = 4`. -/
def cell24 : List (Int × Int × Int × Int) :=
  [ (2, 0, 0, 0), (-2, 0, 0, 0), (0, 2, 0, 0), (0, -2, 0, 0),
    (0, 0, 2, 0), (0, 0, -2, 0), (0, 0, 0, 2), (0, 0, 0, -2),
    (1, 1, 1, 1), (1, 1, 1, -1), (1, 1, -1, 1), (1, 1, -1, -1),
    (1, -1, 1, 1), (1, -1, 1, -1), (1, -1, -1, 1), (1, -1, -1, -1),
    (-1, 1, 1, 1), (-1, 1, 1, -1), (-1, 1, -1, 1), (-1, 1, -1, -1),
    (-1, -1, 1, 1), (-1, -1, 1, -1), (-1, -1, -1, 1), (-1, -1, -1, -1) ]

/-- Helper: exact sum of `f` over `cell24`. -/
def sumCell24 (f : Int × Int × Int × Int → Int) : Int :=
  cell24.foldl (fun acc q => acc + f q) 0

/-- Theorem 30: Cardinality and unit-sphere norm (`||q/2||^2 = 1`) of all 24 vertices of `2T`. -/
theorem cell24_cardinality_and_norm :
    cell24.length = 24 ∧
    cell24.all (fun q => q.1 ^ 2 + q.2.1 ^ 2 + q.2.2.1 ^ 2 + q.2.2.2 ^ 2 == 4) = true := by
  decide

/-- Theorem 31: Exact degree-2 `S^3` Haar moments of `2T`:
    `∑ q_i^2 = 24` (`E[q_i^2] = 1/4`) and all off-diagonal `∑ q_i q_j = 0`. -/
theorem cell24_degree2_moments :
    sumCell24 (fun q => q.1 ^ 2) = 24 ∧
    sumCell24 (fun q => q.2.1 ^ 2) = 24 ∧
    sumCell24 (fun q => q.2.2.1 ^ 2) = 24 ∧
    sumCell24 (fun q => q.2.2.2 ^ 2) = 24 ∧
    sumCell24 (fun q => q.1 * q.2.1) = 0 ∧
    sumCell24 (fun q => q.1 * q.2.2.1) = 0 ∧
    sumCell24 (fun q => q.1 * q.2.2.2) = 0 ∧
    sumCell24 (fun q => q.2.1 * q.2.2.1) = 0 ∧
    sumCell24 (fun q => q.2.1 * q.2.2.2) = 0 ∧
    sumCell24 (fun q => q.2.2.1 * q.2.2.2) = 0 := by
  decide

/-- Theorem 32: Exact degree-4 `S^3` Haar moments of `2T`:
    `∑ q_i^4 = 48` (`E[q_i^4] = 48 / (24 * 16) = 1/8`) and
    `∑ q_i^2 q_j^2 = 16` (`E[q_i^2 q_j^2] = 16 / (24 * 16) = 1/24`) for all `i < j`. -/
theorem cell24_degree4_even_moments :
    sumCell24 (fun q => q.1 ^ 4) = 48 ∧
    sumCell24 (fun q => q.2.1 ^ 4) = 48 ∧
    sumCell24 (fun q => q.2.2.1 ^ 4) = 48 ∧
    sumCell24 (fun q => q.2.2.2 ^ 4) = 48 ∧
    sumCell24 (fun q => q.1 ^ 2 * q.2.1 ^ 2) = 16 ∧
    sumCell24 (fun q => q.1 ^ 2 * q.2.2.1 ^ 2) = 16 ∧
    sumCell24 (fun q => q.1 ^ 2 * q.2.2.2 ^ 2) = 16 ∧
    sumCell24 (fun q => q.2.1 ^ 2 * q.2.2.1 ^ 2) = 16 ∧
    sumCell24 (fun q => q.2.1 ^ 2 * q.2.2.2 ^ 2) = 16 ∧
    sumCell24 (fun q => q.2.2.1 ^ 2 * q.2.2.2 ^ 2) = 16 := by
  decide

/-- Exact integer `S^3` Haar moment numerator/denominator checker:
    for scaled integer 24-cell (`||q||^2 = 4`), `E_{2T}[q0^a q1^b q2^c q3^d]` equals
    `(sumCell24 ...) / (24 * 2^(a+b+c+d))`, while `E_{S^3}[q0^{2k0} q1^{2k1} q2^{2k2} q3^{2k3}]`
    equals `((2k0)! (2k1)! (2k2)! (2k3)!) / ((K+1)! * 4^K * k0! k1! k2! k3!)` with `K = k0+k1+k2+k3`.
    Checking cross-multiplied integer equality verifies all 126 monomials of degree ≤ 5! -/
def factNat : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factNat n

def powInt (x : Int) : Nat → Int
  | 0 => 1
  | n + 1 => x * powInt x n

def checkS3Monomial (a b c d : Nat) : Bool :=
  let s := sumCell24 (fun q => powInt q.1 a * powInt q.2.1 b * powInt q.2.2.1 c * powInt q.2.2.2 d)
  if a % 2 = 1 ∨ b % 2 = 1 ∨ c % 2 = 1 ∨ d % 2 = 1 then
    s == 0
  else
    let k0 := a / 2
    let k1 := b / 2
    let k2 := c / 2
    let k3 := d / 2
    let K := k0 + k1 + k2 + k3
    let haarNum : Int := (factNat a * factNat b * factNat c * factNat d : Nat)
    let haarDen : Int := (factNat (K + 1) * (4 ^ K) * factNat k0 * factNat k1 * factNat k2 * factNat k3 : Nat)
    let cellDen : Int := (24 * (2 ^ (a + b + c + d)) : Nat)
    s * haarDen == haarNum * cellDen

/-- All 126 exponent tuples `(a, b, c, d)` with `a + b + c + d ≤ 5`. -/
def allDegLe5 : List (Nat × Nat × Nat × Nat) :=
  (List.range 6).flatMap fun a =>
    (List.range (6 - a)).flatMap fun b =>
      (List.range (6 - a - b)).flatMap fun c =>
        (List.range (6 - a - b - c)).map fun d => (a, b, c, d)

set_option maxRecDepth 8192 in
/-- Theorem 33: Exact verification in Lean of ALL 126 monomials of degree ≤ 5 on `2T ⊂ SU(2)`
    matching exact `S^3` Haar moments, plus antipodal symmetry and exact degree-6 sharpness
    (`E_{2T}[q_0^6] = 3/32 ≠ 5/64 = E_{S^3}[q_0^6]`). -/
theorem cell24_all_126_spherical_5_design_and_deg6_sharp :
    allDegLe5.length = 126 ∧
    allDegLe5.all (fun t => checkS3Monomial t.1 t.2.1 t.2.2.1 t.2.2.2) = true ∧
    checkS3Monomial 6 0 0 0 = false ∧
    sumCell24 (fun q => powInt q.1 6) = 144 ∧
    cell24.all (fun q => cell24.contains (-q.1, -q.2.1, -q.2.2.1, -q.2.2.2)) = true := by
  decide

/-- Theorem 34: Exact `C_4 ⊂ SO(2)` quadrature moments up to trigonometric degree 3
    (sufficient for `k = 2` edge determinants, which have degree ≤ 2 in `e^{±iθ}`). -/
theorem c4_trigonometric_moments :
    let c4 : List (Int × Int) := [(1, 0), (0, 1), (-1, 0), (0, -1)]
    c4.foldl (fun a p => a + p.1) 0 = 0 ∧
    c4.foldl (fun a p => a + p.2) 0 = 0 ∧
    c4.foldl (fun a p => a + p.1 ^ 2) 0 = 2 ∧
    c4.foldl (fun a p => a + p.2 ^ 2) 0 = 2 ∧
    c4.foldl (fun a p => a + p.1 * p.2) 0 = 0 ∧
    c4.foldl (fun a p => a + (p.1 ^ 2 - p.2 ^ 2)) 0 = 0 ∧
    c4.foldl (fun a p => a + p.1 ^ 3) 0 = 0 ∧
    c4.foldl (fun a p => a + p.2 ^ 3) 0 = 0 := by
  decide

/-- Theorem 35: Positivity of binomial coefficients `binom k r > 0` for all `r ≤ k`,
    and exact cardinality `k + 1` of the complementary-minor antidiagonal
    `{(r₁, r₂) ∈ {0, …, k}² : r₁ + r₂ = k}` yielding `α(SO(k)) = k + 1`. -/
theorem binom_pos_of_le (k r : Nat) (hr : r ≤ k) : 0 < binom k r := by
  induction k generalizing r with
  | zero =>
    have hr0 : r = 0 := by omega
    rw [hr0]; decide
  | succ k ih =>
    cases r with
    | zero => simp [binom]
    | succ r' =>
      simp only [binom]
      have h1 : 0 < binom k r' := ih r' (by omega)
      omega

/-- Theorem 36: Exact cardinality of the antidiagonal `{(r₁, r₂) ∈ {0,…,k}² : r₁ + r₂ = k}`
    inside the full `(k+1)²` product grid equals `k + 1`. -/
theorem so_antidiagonal_count (k : Nat) :
    ((List.range (k + 1)).flatMap (fun r1 =>
      (List.range (k + 1)).filterMap (fun r2 =>
        if r1 + r2 = k then some (r1, r2) else none))).length = k + 1 := by
  have hinner : ∀ r1, r1 ≤ k →
      ((List.range (k + 1)).filterMap (fun r2 =>
        if r1 + r2 = k then some (r1, r2) else none)).length = 1 := by
    intro r1 hr1
    -- Prove for general `m`: count of `r2 < m` with `r1 + r2 = k` is `1` if `k - r1 < m` else `0`
    have hgen : ∀ (m : Nat),
        ((List.range m).filterMap (fun r2 =>
          if r1 + r2 = k then some (r1, r2) else none)).length =
        if k - r1 < m then 1 else 0 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.filterMap_append, List.length_append, ih]
        simp only [List.filterMap_cons, List.filterMap_nil]
        by_cases heq : r1 + m = k
        · simp only [heq, ↓reduceIte, List.length_cons, List.length_nil]
          have h1 : ¬ (k - r1 < m) := by omega
          have h2 : k - r1 < m + 1 := by omega
          simp [h1, h2]
        · simp only [heq, ↓reduceIte, List.length_nil, Nat.add_zero]
          by_cases hlt : k - r1 < m
          · have h2 : k - r1 < m + 1 := by omega
            simp [hlt, h2]
          · have h2 : ¬ (k - r1 < m + 1) := by omega
            simp [hlt, h2]
    rw [hgen (k + 1)]
    have hlt : k - r1 < k + 1 := by omega
    simp [hlt]
  have hlen : ∀ (n : Nat), n ≤ k + 1 →
      ((List.range n).flatMap (fun r1 =>
        (List.range (k + 1)).filterMap (fun r2 =>
          if r1 + r2 = k then some (r1, r2) else none))).length = n := by
    intro n hn
    induction n with
    | zero => simp
    | succ m ih =>
      rw [@List.range_succ m, List.flatMap_append, List.length_append, ih (by omega)]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [hinner m (by omega)]
  exact hlen (k + 1) (Nat.le_refl _)

end GaugeBaryonic
