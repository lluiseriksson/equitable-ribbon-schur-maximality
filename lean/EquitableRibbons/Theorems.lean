import EquitableRibbons.Basic

namespace EquitableRibbons

/-! ## 1. Binary reduction and equivalence-class uniqueness -/

theorem binary_reduction_nonneg (a a' : Nat) (k : Int) (h : a < a') :
    ((a' : Int) - (a : Int)) * k ≥ 0 ↔ k ≥ 0 := by
  have hd : (a' : Int) - (a : Int) > 0 := by omega
  constructor
  · intro hk
    by_cases hlt : k < 0
    · have : ((a' : Int) - (a : Int)) * k < 0 := Int.mul_neg_of_pos_of_neg hd hlt
      omega
    · omega
  · intro hk
    exact Int.mul_nonneg (by omega) hk

theorem binary_reduction_pos (a a' : Nat) (k : Int) (h : a < a') :
    ((a' : Int) - (a : Int)) * k > 0 ↔ k > 0 := by
  have hd : (a' : Int) - (a : Int) > 0 := by omega
  constructor
  · intro hk
    by_cases hle' : k ≤ 0
    · have : ((a' : Int) - (a : Int)) * k ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hle'
      omega
    · omega
  · intro hk
    exact Int.mul_pos hd hk

theorem cor_ineq_no_near_concat (a a' : Nat) (_h1 : a < a') (_h2 : a' < 2 * a) :
    a + a > a' := by
  omega

theorem endpoint_norm_strict (a a' : Nat) (h : a < a') :
    ∀ (ys : List Nat),
      (∀ y ∈ ys, y = a ∨ y = a') →
      a ∈ ys →
      ys.foldl (· + ·) 0 < ys.length * a' := by
  intro ys hall hmem
  have aux : ∀ (acc : Nat) (zs : List Nat),
      (∀ z ∈ zs, z = a ∨ z = a') →
      (a ∈ zs → zs.foldl (· + ·) acc < acc + zs.length * a') ∧
      (zs.foldl (· + ·) acc ≤ acc + zs.length * a') := by
    intro acc zs hz
    induction zs generalizing acc with
    | nil =>
      refine ⟨(fun h => by cases h), by simp⟩
    | cons z zs ih =>
      have hz0 : z = a ∨ z = a' := hz z (by simp)
      have hzrest : ∀ w ∈ zs, w = a ∨ w = a' := fun w hw => hz w (by simp [hw])
      have ⟨ihlt, ihle⟩ := ih (acc + z) hzrest
      simp only [List.foldl_cons, List.length_cons]
      have hmul : (zs.length + 1) * a' = a' + zs.length * a' := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [hmul]
      constructor
      · intro hm
        cases List.mem_cons.mp hm with
        | inl hza =>
          subst hza
          omega
        | inr hzs =>
          have h1 := ihlt hzs
          cases hz0 with
          | inl hza => subst hza; omega
          | inr hzap => subst hzap; omega
      · cases hz0 with
        | inl hza => subst hza; omega
        | inr hzap => subst hzap; omega
  have h0 := (aux 0 ys hall).1 hmem
  simpa using h0

/-! ## 2. Prefix-sum L1 potential and leftmost extremizers -/

theorem thm1_potential_drop (s : Int) (hs : s ≤ -1) :
    (s + 1).natAbs + 1 = s.natAbs := by
  omega

theorem thm2_potential_drop (u : Int) (hu : u ≥ 1) :
    (u - 1).natAbs + 1 = u.natAbs := by
  omega

theorem thm1_step_psi_lt :
    ∀ (S : List Int) (i : Nat) (h : i < S.length),
      S[i] ≤ -1 →
      l1Psi (listUpdate S i (· + 1)) + 1 = l1Psi S := by
  intro S i h hneg
  induction S generalizing i with
  | nil => cases h
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [listUpdate, l1Psi]
      have hx : x ≤ -1 := hneg
      have := thm1_potential_drop x hx
      omega
    | succ i' =>
      simp only [listUpdate, l1Psi]
      have h' : i' < xs.length := by simpa using h
      have hneg' : xs[i'] ≤ -1 := hneg
      have := ih i' h' hneg'
      omega

theorem thm2_step_psi_lt :
    ∀ (U : List Int) (i : Nat) (h : i < U.length),
      U[i] ≥ 1 →
      l1Psi (listUpdate U i (· - 1)) + 1 = l1Psi U := by
  intro U i h hpos
  induction U generalizing i with
  | nil => cases h
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [listUpdate, l1Psi]
      have hx : x ≥ 1 := hpos
      have := thm2_potential_drop x hx
      omega
    | succ i' =>
      simp only [listUpdate, l1Psi]
      have h' : i' < xs.length := by simpa using h
      have hpos' : xs[i'] ≥ 1 := hpos
      have := ih i' h' hpos'
      omega

theorem exists_leftmost_min :
    ∀ (S : List Int), S ≠ [] →
      ∃ (i : Nat) (hi : i < S.length),
        (∀ (j : Nat) (hj : j < i), S[i] < S[j]) ∧
        (∀ (j : Nat) (hj : j < S.length), S[i] ≤ S[j]) := by
  intro S hne
  induction S with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil =>
      refine ⟨0, by simp, ?_, ?_⟩
      · intro j hj; omega
      · intro j hj
        simp only [List.length_singleton] at hj; have : j = 0 := by omega
        subst this; simp
    | cons y ys =>
      have ⟨i, hi, hleft, hmin⟩ := ih (by simp)
      by_cases hcmp : x ≤ (y :: ys)[i]
      · refine ⟨0, by simp, ?_, ?_⟩
        · intro j hj; omega
        · intro j hj
          cases j with
          | zero => simp
          | succ j' =>
            have hj' : j' < (y :: ys).length := by simpa using hj
            have := hmin j' hj'
            show x ≤ (y :: ys)[j']
            omega
      · refine ⟨i + 1, by simpa using hi, ?_, ?_⟩
        · intro j hj
          cases j with
          | zero =>
            show (y :: ys)[i] < x
            omega
          | succ j' =>
            have hj' : j' < i := by omega
            have := hleft j' hj'
            simpa using this
        · intro j hj
          cases j with
          | zero =>
            show (y :: ys)[i] ≤ x
            omega
          | succ j' =>
            have hj' : j' < (y :: ys).length := by simpa using hj
            have := hmin j' hj'
            simpa using this

theorem exists_leftmost_max :
    ∀ (U : List Int), U ≠ [] →
      ∃ (i : Nat) (hi : i < U.length),
        (∀ (j : Nat) (hj : j < i), U[j] < U[i]) ∧
        (∀ (j : Nat) (hj : j < U.length), U[j] ≤ U[i]) := by
  intro U hne
  induction U with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil =>
      refine ⟨0, by simp, ?_, ?_⟩
      · intro j hj; omega
      · intro j hj
        simp only [List.length_singleton] at hj; have : j = 0 := by omega
        subst this; simp
    | cons y ys =>
      have ⟨i, hi, hleft, hmax⟩ := ih (by simp)
      by_cases hcmp : (y :: ys)[i] ≤ x
      · refine ⟨0, by simp, ?_, ?_⟩
        · intro j hj; omega
        · intro j hj
          cases j with
          | zero => simp
          | succ j' =>
            have hj' : j' < (y :: ys).length := by simpa using hj
            have := hmax j' hj'
            show (y :: ys)[j'] ≤ x
            omega
      · refine ⟨i + 1, by simpa using hi, ?_, ?_⟩
        · intro j hj
          cases j with
          | zero =>
            show x < (y :: ys)[i]
            omega
          | succ j' =>
            have hj' : j' < i := by omega
            have := hleft j' hj'
            simpa using this
        · intro j hj
          cases j with
          | zero =>
            show x ≤ (y :: ys)[i]
            omega
          | succ j' =>
            have hj' : j' < (y :: ys).length := by simpa using hj
            have := hmax j' hj'
            simpa using this

/-! ## 3. Theorem 1 inequalities (m = d*(n+1), all a' > a >= 1, all n, d >= 0) -/

theorem thm1_gap_ineq (S_i S_l S_r : Int) (hl : S_l > S_i) (hr : S_r ≥ S_i) :
    (S_r - S_i) + (S_l - S_i) ≥ 1 := by
  omega

theorem thm1_p_next_pos (d : Nat) (hd : d ≥ 1) (S_i S_i1 : Int) (hr : S_i1 ≥ S_i) :
    (d : Int) + S_i1 - S_i ≥ 1 := by
  omega

theorem thm1_len_ge (n i d : Nat) (S_i : Int) (_hi : 2 * i ≤ n + 1) (hSi : S_i ≤ -1) :
    ((n + 1 - 2 * i : Nat) : Int) * ((d : Int) + 1) - 2 * S_i - 1 ≥ 1 := by
  have h1 : ((n + 1 - 2 * i : Nat) : Int) * ((d : Int) + 1) ≥ 0 :=
    Int.mul_nonneg (by omega) (by omega)
  omega

theorem thm1_k_i_gt_ell (S_2i S_i : Int) (hr : S_2i ≥ S_i) (hSi : S_i ≤ -1) :
    (S_2i - S_i) + (-S_i) ≥ 1 := by
  omega

theorem thm1_strict_lt (S_end S_u S_i : Int)
    (hend : S_end = 0) (hSi : S_i ≤ -1) (hu : S_u > S_i) :
    (S_end - S_i) + (S_u - S_i) ≥ 2 := by
  omega

theorem thm1_ell_gamma_pos (d : Nat) (hd : d ≥ 1) (S_n : Int) (hSn : S_n ≤ -1) :
    (d : Int) - S_n ≥ 2 := by
  omega

/-! ## 4. Theorem 2 inequalities (n = q*(m-1), all a' > a >= 1, all m >= 2, q >= 0) -/

theorem thm2_gap_ineq (U_i U_l U_r : Int) (hl : U_l < U_i) (hr : U_r ≤ U_i) :
    (U_i - U_l) + (U_i - U_r) ≥ 1 := by
  omega

theorem thm2_x_pos (q : Nat) (hq : q ≥ 1) (U_i U_l : Int) (hl : U_l < U_i) :
    (q : Int) + U_i - U_l ≥ 2 := by
  omega

theorem thm2_eq_len_strict (U_i : Int) (hUi : U_i ≥ 1) :
    2 * U_i - 1 ≥ 1 := by
  omega

theorem thm2_gt_len_strict (U_i U_u : Int) (hUi : U_i ≥ 1) (hu : U_u < U_i) :
    (U_i - U_u) + U_i ≥ 2 := by
  omega


private theorem sq_transfer_lt (a b : Nat) (h : a + 2 ≤ b) :
    (a + 1) * (a + 1) + (b - 1) * (b - 1) < a * a + b * b := by
  have hb : b = (b - 1) + 1 := by omega
  have hcb : a + 1 ≤ b - 1 := by omega
  rw [hb]
  calc (a + 1) * (a + 1) + (b - 1) * (b - 1)
      = a * a + 2 * a + 1 + (b - 1) * (b - 1) := by
          simp [Nat.add_mul, Nat.mul_add]; omega
    _ < a * a + 2 * (b - 1) + 1 + (b - 1) * (b - 1) := by omega
    _ = a * a + ((b - 1) + 1) * ((b - 1) + 1) := by
          simp [Nat.add_mul, Nat.mul_add]; omega

/-! ## 5. Theorem 3: complete sink classifications & potential drops for n = 2 and n = 3 -/

theorem n2_sink_classification (p0 p1 p2 : Nat)
    (h1 : ¬(p0 < p1)) (h2 : ¬(p2 < p1)) (h3 : ¬(p0 ≥ p1 + 2)) (h4 : ¬(p2 ≥ p1 + 2)) :
    let m := p0 + p1 + p2
    let d := m / 3
    (m % 3 = 0 ∧ p0 = d ∧ p1 = d ∧ p2 = d) ∨
    (m % 3 = 1 ∧ p1 = d ∧ ((p0 = d + 1 ∧ p2 = d) ∨ (p0 = d ∧ p2 = d + 1))) ∨
    (m % 3 = 2 ∧ p0 = d + 1 ∧ p1 = d ∧ p2 = d + 1) := by
  omega

theorem n2_m1_drop (p0 p1 p2 : Nat) (h : p0 < p1) :
    sqSum3 (p0 + 1) (p1 - 1) p2 < sqSum3 p0 p1 p2 ∨
    (sqSum3 (p0 + 1) (p1 - 1) p2 = sqSum3 p0 p1 p2 ∧ p1 - 1 < p1) := by
  by_cases h2 : p0 + 2 ≤ p1
  · left
    unfold sqSum3
    have hlt := sq_transfer_lt p0 p1 h2
    omega
  · right
    constructor
    · unfold sqSum3
      have : p1 = p0 + 1 := by omega
      subst this
      simp only [Nat.add_sub_cancel]
      omega
    · omega

theorem n2_m2_drop (p0 p1 p2 : Nat) (h : p2 ≥ p1 + 2) :
    sqSum3 p0 (p1 + 1) (p2 - 1) < sqSum3 p0 p1 p2 := by
  unfold sqSum3
  have hlt := sq_transfer_lt p1 p2 (by omega)
  omega

theorem n3_sink_classification (p0 p1 p2 p3 : Nat)
    (hnoM1 : ¬(p0 < p1)) (hnoM1r : ¬(p3 < p2))
    (hnoM3 : ¬(p3 ≥ p2 + 2)) (hnoM3r : ¬(p0 ≥ p1 + 2))
    (hdir : p1 ≤ p2)
    (hnoM2 : p1 = p2 ∨ (p2 = p1 + 1 ∧ p0 = p3)) :
    let m := p0 + p1 + p2 + p3
    let d := m / 4
    (m % 4 = 0 ∧ p0 = d ∧ p1 = d ∧ p2 = d ∧ p3 = d) ∨
    (m % 4 = 1 ∧ p1 = d ∧ p2 = d ∧ ((p0 = d + 1 ∧ p3 = d) ∨ (p0 = d ∧ p3 = d + 1))) ∨
    (m % 4 = 2 ∧ p0 = d + 1 ∧ p1 = d ∧ p2 = d ∧ p3 = d + 1) ∨
    (m % 4 = 3 ∧ p0 = d + 1 ∧ p1 = d ∧ p2 = d + 1 ∧ p3 = d + 1) := by
  omega

theorem n3_m1_drop (p0 p1 p2 p3 : Nat) (h : p0 < p1) :
    sqSum4 (p0 + 1) (p1 - 1) p2 p3 < sqSum4 p0 p1 p2 p3 ∨
    (sqSum4 (p0 + 1) (p1 - 1) p2 p3 = sqSum4 p0 p1 p2 p3 ∧ (p1 - 1) + p2 < p1 + p2) := by
  by_cases h2 : p0 + 2 ≤ p1
  · left
    unfold sqSum4
    have hlt := sq_transfer_lt p0 p1 h2
    omega
  · right
    constructor
    · unfold sqSum4
      have : p1 = p0 + 1 := by omega
      subst this
      simp only [Nat.add_sub_cancel]
      omega
    · omega

theorem n3_m2_ge2_drop (p0 p1 p2 p3 : Nat) (h : p2 ≥ p1 + 2) :
    sqSum4 p0 (p1 + 1) (p2 - 1) p3 < sqSum4 p0 p1 p2 p3 := by
  unfold sqSum4
  have hlt := sq_transfer_lt p1 p2 (by omega)
  omega

theorem n3_m3_drop (p0 p1 p2 p3 : Nat) (h : p3 ≥ p2 + 2) :
    sqSum4 p0 p1 (p2 + 1) (p3 - 1) < sqSum4 p0 p1 p2 p3 := by
  unfold sqSum4
  have hlt := sq_transfer_lt p2 p3 (by omega)
  omega

theorem n3_multi_dd11_drop (d : Nat) :
    sqSum4 (d + 1) d d (d + 1) = sqSum4 d d (d + 1) (d + 1) ∧
    d + d < d + (d + 1) := by
  constructor
  · unfold sqSum4; omega
  · omega

theorem n3_multi_dd12_drop (d : Nat) :
    sqSum4 (d + 1) d (d + 1) (d + 1) < sqSum4 d d (d + 1) (d + 2) := by
  unfold sqSum4
  have hlt := sq_transfer_lt d (d + 2) (by omega)
  have h2 : d + 2 - 1 = d + 1 := by omega
  rw [h2] at hlt
  omega

theorem n3_multi_d1d12_drop (d : Nat) :
    sqSum4 (d + 1) (d + 1) (d + 1) (d + 1) < sqSum4 (d + 1) d (d + 1) (d + 2) := by
  unfold sqSum4
  have hlt := sq_transfer_lt d (d + 2) (by omega)
  have h2 : d + 2 - 1 = d + 1 := by omega
  rw [h2] at hlt
  omega

/-! ## 6. Theorem 4: complete sink classifications & potential drops for m = 3, 4, 5 -/

theorem m3_sink_classification (x0 x1 : Nat) (hno : ¬(x0 ≥ x1 + 2)) (hnor : ¬(x1 ≥ x0 + 2)) :
    let n := x0 + x1
    (x0 = (n + 1) / 2 ∧ x1 = n / 2) ∨ (x0 = n / 2 ∧ x1 = (n + 1) / 2) := by
  omega

theorem m3_drop (x0 x1 : Nat) (h : x0 ≥ x1 + 2) :
    (x0 - 1) * (x0 - 1) + (x1 + 1) * (x1 + 1) < x0 * x0 + x1 * x1 := by
  have hlt := sq_transfer_lt x1 x0 (by omega)
  omega

theorem m4_sink_classification (x0 x1 x2 : Nat)
    (h1 : ¬(x0 ≥ x1 + 1)) (h2 : ¬(x2 ≥ x1 + 1)) (h3 : ¬(x1 ≥ x2 + 2)) (h4 : ¬(x1 ≥ x0 + 2)) :
    let n := x0 + x1 + x2
    let q := n / 3
    (n % 3 = 0 ∧ x0 = q ∧ x1 = q ∧ x2 = q) ∨
    (n % 3 = 1 ∧ x0 = q ∧ x1 = q + 1 ∧ x2 = q) ∨
    (n % 3 = 2 ∧ x1 = q + 1 ∧ ((x0 = q + 1 ∧ x2 = q) ∨ (x0 = q ∧ x2 = q + 1))) := by
  omega

theorem m4_g1_drop (x0 x1 x2 : Nat) (h : x0 ≥ x1 + 1) :
    sqSum3 (x0 - 1) (x1 + 1) x2 < sqSum3 x0 x1 x2 ∨
    (sqSum3 (x0 - 1) (x1 + 1) x2 = sqSum3 x0 x1 x2 ∧ (x0 - 1) + x2 < x0 + x2) := by
  by_cases h2 : x0 ≥ x1 + 2
  · left
    unfold sqSum3
    have hlt := sq_transfer_lt x1 x0 (by omega)
    omega
  · right
    constructor
    · unfold sqSum3
      have : x0 = x1 + 1 := by omega
      subst this
      simp only [Nat.add_sub_cancel]
      omega
    · omega

theorem m4_g2_drop (x0 x1 x2 : Nat) (h : x1 ≥ x2 + 2) :
    sqSum3 x0 (x1 - 1) (x2 + 1) < sqSum3 x0 x1 x2 := by
  unfold sqSum3
  have hlt := sq_transfer_lt x2 x1 (by omega)
  omega

theorem m5_sink_classification (x0 x1 x2 x3 : Nat)
    (hnoG1 : ¬(x0 ≥ x1 + 1)) (hnoG1r : ¬(x3 ≥ x2 + 1))
    (hnoG3 : ¬(x2 ≥ x3 + 2)) (hnoG3r : ¬(x1 ≥ x0 + 2))
    (_hdir : x2 ≤ x1)
    (hnoG2 : x1 = x2 ∨ (x1 = x2 + 1 ∧ x0 = x3)) :
    let n := x0 + x1 + x2 + x3
    let q := n / 4
    (n % 4 = 0 ∧ x0 = q ∧ x1 = q ∧ x2 = q ∧ x3 = q) ∨
    (n % 4 = 1 ∧ x0 = q ∧ x1 = q + 1 ∧ x2 = q ∧ x3 = q) ∨
    (n % 4 = 2 ∧ x0 = q ∧ x1 = q + 1 ∧ x2 = q + 1 ∧ x3 = q) ∨
    (n % 4 = 3 ∧ x1 = q + 1 ∧ x2 = q + 1 ∧ ((x0 = q + 1 ∧ x3 = q) ∨ (x0 = q ∧ x3 = q + 1))) := by
  dsimp only
  have hx0 : x0 = x1 ∨ x1 = x0 + 1 := by omega
  have hx3 : x3 = x2 ∨ x2 = x3 + 1 := by omega
  rcases hnoG2 with h12 | ⟨h12, h03⟩ <;> rcases hx0 with h0 | h0 <;> rcases hx3 with h3 | h3 <;> omega

theorem m5_g1_drop (x0 x1 x2 x3 : Nat) (h : x0 ≥ x1 + 1) :
    sqSum4 (x0 - 1) (x1 + 1) x2 x3 < sqSum4 x0 x1 x2 x3 ∨
    (sqSum4 (x0 - 1) (x1 + 1) x2 x3 = sqSum4 x0 x1 x2 x3 ∧ (x0 - 1) + x3 < x0 + x3) := by
  by_cases h2 : x0 ≥ x1 + 2
  · left
    unfold sqSum4
    have hlt := sq_transfer_lt x1 x0 (by omega)
    omega
  · right
    constructor
    · unfold sqSum4
      have : x0 = x1 + 1 := by omega
      subst this
      simp only [Nat.add_sub_cancel]
      omega
    · omega

theorem m5_g2_ge2_drop (x0 x1 x2 x3 : Nat) (h : x1 ≥ x2 + 2) :
    sqSum4 x0 (x1 - 1) (x2 + 1) x3 < sqSum4 x0 x1 x2 x3 := by
  unfold sqSum4
  have hlt := sq_transfer_lt x2 x1 (by omega)
  omega

theorem m5_g3_drop (x0 x1 x2 x3 : Nat) (h : x2 ≥ x3 + 2) :
    sqSum4 x0 x1 (x2 - 1) (x3 + 1) < sqSum4 x0 x1 x2 x3 := by
  unfold sqSum4
  have hlt := sq_transfer_lt x3 x2 (by omega)
  omega

theorem m5_multi_d11dd_drop (d : Nat) :
    sqSum4 d (d + 1) (d + 1) d = sqSum4 (d + 1) (d + 1) d d ∧
    d + d < (d + 1) + d := by
  constructor
  · unfold sqSum4; omega
  · omega

theorem m5_multi_dd1dm1_drop (d : Nat) (hd : d ≥ 1) :
    sqSum4 d d d d < sqSum4 d (d + 1) d (d - 1) := by
  unfold sqSum4
  have hlt := sq_transfer_lt (d - 1) (d + 1) (by omega)
  have hd' : d - 1 + 1 = d := by omega
  have hd'' : d + 1 - 1 = d := by omega
  rw [hd', hd''] at hlt
  omega

theorem m5_multi_d1d1dm1_drop (d : Nat) (hd : d ≥ 1) :
    sqSum4 (d + 1) d d d < sqSum4 (d + 1) (d + 1) d (d - 1) := by
  unfold sqSum4
  have hlt := sq_transfer_lt (d - 1) (d + 1) (by omega)
  have hd' : d - 1 + 1 = d := by omega
  have hd'' : d + 1 - 1 = d := by omega
  rw [hd', hd''] at hlt
  omega

/-! ## 7. Kernel-verified (6,8) extra sinks witness -/

def hasOutMove (w : List Nat) : Bool :=
  let check (cur : List Nat) : Bool :=
    (List.range (cur.length - 1)).any fun i =>
      let d := cur.take i
      let a := cur[i]!
      let b := cur[i + 1]!
      let g := cur.drop (i + 2)
      let nxt := d ++ [0, 1] ++ g
      (a == 1) && (b == 0) && cellTrOk d g && (nxt != w) && (nxt.reverse != w)
  check w || check w.reverse

theorem exc_6_8_pmax_is_sink :
    hasOutMove [0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] = false := by
  decide

theorem exc_6_8_s1_is_sink :
    hasOutMove [0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0] = false := by
  decide

theorem exc_6_8_s3_is_sink :
    hasOutMove [0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0] = false := by
  decide

end EquitableRibbons