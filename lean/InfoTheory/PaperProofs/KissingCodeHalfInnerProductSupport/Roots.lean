import InfoTheory.PaperProofs.KissingCodeHalfInnerProductSupport.Lift

/-!
# The normalized `D_n` root system relative to an orthonormal basis

`PhiB e = {(±e_r ± e_s)/√2 : r < s}`; we show it is a `[-1,0] ∪ {1/2}`-code with
`2n(n-1)` points, and that a unit vector whose doubled inner products with suitable roots are
integers lies in `PhiB e` (the integrality step of Theorem 2).
-/

open scoped RealInnerProductSpace
open Finset Module

namespace InfoTheory.PaperProofs.KissingCodeHalfInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def sgnZ (b : Bool) : ℤ := if b then 1 else -1

theorem sgnZ_cast (b : Bool) : ((sgnZ b : ℤ) : ℝ) = sgn b := by cases b <;> simp [sgnZ, sgn]

theorem sgnZ_ne (b : Bool) : sgnZ b ≠ 0 := by cases b <;> simp [sgnZ]

theorem sgnZ_inj {b b' : Bool} (h : sgnZ b = sgnZ b') : b = b' := by
  revert h; cases b <;> cases b' <;> simp [sgnZ]

theorem rt2_sq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num

theorem rt2_ne : (Real.sqrt 2)⁻¹ ≠ 0 := by positivity

theorem two_mul_rt2 : 2 * (Real.sqrt 2)⁻¹ = Real.sqrt 2 := by
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 2 := by positivity
  calc 2 * (Real.sqrt 2)⁻¹ = (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt 2)⁻¹ := by rw [hs2]
    _ = Real.sqrt 2 := mul_inv_cancel_right₀ hpos.ne' _

theorem norm_eq_one_of_ip {z : E} (h : ⟪z, z⟫ = 1) : ‖z‖ = 1 := by
  rw [real_inner_self_eq_norm_sq] at h
  have := norm_nonneg z
  nlinarith

theorem ob_inner {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ E) (i j : Fin n) :
    ⟪e i, e j⟫ = if i = j then 1 else 0 :=
  orthonormal_iff_ite.1 e.orthonormal i j

/-- Integer coefficient vector of the root `(±e_r ± e_s)/√2` (times `√2`). -/
def rootCoeff {n : ℕ} (r s : Fin n) (σ τ : Bool) (k : Fin n) : ℤ :=
  (if k = r then sgnZ σ else 0) + (if k = s then sgnZ τ else 0)

/-- The root `(σ e_r + τ e_s)/√2`. -/
noncomputable def rootVec {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ E) (r s : Fin n)
    (σ τ : Bool) : E :=
  (Real.sqrt 2)⁻¹ • (sgn σ • e r + sgn τ • e s)

/-- A vector with integer coordinates `a` (scaled by `1/√2`). -/
noncomputable def intVec {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ E) (a : Fin n → ℤ) : E :=
  (Real.sqrt 2)⁻¹ • ∑ k, ((a k : ℤ) : ℝ) • e k

theorem rootVec_eq {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ E) (r s : Fin n) (σ τ : Bool) :
    rootVec e r s σ τ = intVec e (rootCoeff r s σ τ) := by
  unfold rootVec intVec rootCoeff
  congr 1
  simp only [Int.cast_add, add_smul, Finset.sum_add_distrib, Int.cast_ite, Int.cast_zero,
    ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true, sgnZ_cast]

theorem inner_intVec {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ E) (a b : Fin n → ℤ) :
    ⟪intVec e a, intVec e b⟫ = (1 / 2) * ((∑ k, a k * b k : ℤ) : ℝ) := by
  unfold intVec
  rw [real_inner_smul_left, real_inner_smul_right, e.orthonormal.inner_sum, ← mul_assoc, rt2_sq]
  push_cast
  simp

theorem coord_intVec {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ E) (a : Fin n → ℤ) (k : Fin n) :
    ⟪e k, intVec e a⟫ = (Real.sqrt 2)⁻¹ * a k := by
  unfold intVec
  rw [real_inner_smul_right, e.orthonormal.inner_right_sum _ (Finset.mem_univ k)]

theorem intVec_inj {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ E) {a b : Fin n → ℤ}
    (h : intVec e a = intVec e b) : a = b := by
  funext k
  have := congrArg (fun v => ⟪e k, v⟫) h
  simp only [coord_intVec] at this
  exact_mod_cast mul_left_cancel₀ rt2_ne this

theorem rootCoeff_sq {n : ℕ} {r s : Fin n} (hrs : r ≠ s) (σ τ : Bool) :
    ∑ k, rootCoeff r s σ τ k ^ 2 = 2 := by
  have h : ∀ k, rootCoeff r s σ τ k ^ 2 = (if k = r then 1 else 0) + (if k = s then 1 else 0) := by
    intro k
    unfold rootCoeff
    by_cases hr : k = r
    · have hs : k ≠ s := hr ▸ hrs
      rw [if_pos hr, if_pos hr, if_neg hs, if_neg hs]
      cases σ <;> simp [sgnZ]
    · rw [if_neg hr, if_neg hr]
      by_cases hs : k = s
      · rw [if_pos hs, if_pos hs]; cases τ <;> simp [sgnZ]
      · rw [if_neg hs, if_neg hs]; simp
  rw [Finset.sum_congr rfl fun k _ => h k, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq']
  simp

/-- Two integer vectors of squared norm `2`: their inner product lies in `[-2,2]`, with `2`
only for equal vectors. -/
theorem int_inner_bounds {n : ℕ} (a b : Fin n → ℤ) (ha : ∑ k, a k ^ 2 = 2)
    (hb : ∑ k, b k ^ 2 = 2) :
    -2 ≤ ∑ k, a k * b k ∧ (∑ k, a k * b k = 2 → a = b) ∧ ∑ k, a k * b k ≤ 2 := by
  have e1 : ∑ k, (a k - b k) ^ 2 = ∑ k, a k ^ 2 - 2 * ∑ k, a k * b k + ∑ k, b k ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have e2 : ∑ k, (a k + b k) ^ 2 = ∑ k, a k ^ 2 + 2 * ∑ k, a k * b k + ∑ k, b k ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have p1 : 0 ≤ ∑ k, (a k - b k) ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  have p2 : 0 ≤ ∑ k, (a k + b k) ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  refine ⟨by linarith, fun h2 => ?_, by linarith⟩
  have h0 : ∑ k, (a k - b k) ^ 2 = 0 := by rw [e1, ha, hb, h2]; norm_num
  funext k
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (a k - b k))).1 h0 k
    (Finset.mem_univ k)
  have : a k - b k = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 this
  linarith

/-- The pairs `r < s` with two signs. -/
def rootIdx (n : ℕ) : Finset ((Fin n × Fin n) × (Bool × Bool)) :=
  (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2) ×ˢ Finset.univ

/-- `Φ(D_n)` written in the orthonormal basis `e`. -/
noncomputable def PhiB [DecidableEq E] {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ E) : Finset E :=
  (rootIdx n).image fun q => rootVec e q.1.1 q.1.2 q.2.1 q.2.2

theorem mem_PhiB [DecidableEq E] {n : ℕ} {e : OrthonormalBasis (Fin n) ℝ E} {z : E} :
    z ∈ PhiB e ↔ ∃ r s σ τ, r < s ∧ z = rootVec e r s σ τ := by
  unfold PhiB rootIdx
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
    and_true, Prod.exists]
  constructor
  · rintro ⟨r, s, σ, τ, h, rfl⟩; exact ⟨r, s, σ, τ, h, rfl⟩
  · rintro ⟨r, s, σ, τ, h, rfl⟩; exact ⟨r, s, σ, τ, h, rfl⟩

/-- `Φ(D_n)` is a `[-1,0] ∪ {1/2}`-code (inner products `-1, -1/2, 0, 1/2`). -/
theorem PhiB_code [DecidableEq E] {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ E) :
    IsSphCode (Lob (1 / 2)) (PhiB e) := by
  constructor
  · intro z hz
    obtain ⟨r, s, σ, τ, hrs, rfl⟩ := mem_PhiB.1 hz
    apply norm_eq_one_of_ip
    rw [rootVec_eq, inner_intVec]
    have := rootCoeff_sq (ne_of_lt hrs) σ τ
    simp only [← sq, this]; norm_num
  · intro z hz w hw hzw
    obtain ⟨r, s, σ, τ, hrs, rfl⟩ := mem_PhiB.1 hz
    obtain ⟨r', s', σ', τ', hrs', rfl⟩ := mem_PhiB.1 hw
    rw [rootVec_eq, rootVec_eq] at hzw ⊢
    rw [inner_intVec]
    obtain ⟨hlo, heq, hhi⟩ := int_inner_bounds _ _ (rootCoeff_sq (ne_of_lt hrs) σ τ)
      (rootCoeff_sq (ne_of_lt hrs') σ' τ')
    have hne : ∑ k, rootCoeff r s σ τ k * rootCoeff r' s' σ' τ' k ≠ 2 := by
      intro h; exact hzw (by rw [heq h])
    set N := ∑ k, rootCoeff r s σ τ k * rootCoeff r' s' σ' τ' k
    rcases (show N ≤ 0 ∨ N = 1 by omega) with h | h
    · left
      have h1 : (-2 : ℝ) ≤ N := by exact_mod_cast hlo
      have h2 : (N : ℝ) ≤ 0 := by exact_mod_cast h
      constructor <;> linarith
    · right; rw [h]; norm_num

theorem rootCoeff_inj {n : ℕ} {r s r' s' : Fin n} {σ τ σ' τ' : Bool} (h1 : r < s) (h2 : r' < s')
    (h : rootCoeff r s σ τ = rootCoeff r' s' σ' τ') : r = r' ∧ s = s' ∧ σ = σ' ∧ τ = τ' := by
  have hrs : r ≠ s := ne_of_lt h1
  have hrs' : r' ≠ s' := ne_of_lt h2
  have hr := congrFun h r
  have hs := congrFun h s
  unfold rootCoeff at hr hs
  rw [if_pos rfl, if_neg hrs, add_zero] at hr
  rw [if_neg hrs.symm, if_pos rfl, zero_add] at hs
  by_cases a : r = r'
  · subst a
    rw [if_pos rfl, if_neg hrs'] at hr
    by_cases b : s = s'
    · subst b
      rw [if_neg hrs.symm, if_pos rfl, zero_add] at hs
      rw [add_zero] at hr
      exact ⟨rfl, rfl, sgnZ_inj hr, sgnZ_inj hs⟩
    · rw [if_neg hrs.symm, if_neg b, add_zero] at hs
      exact absurd hs (sgnZ_ne τ)
  · rw [if_neg a] at hr
    by_cases b : r = s'
    · subst b
      rw [if_neg hrs.symm] at hs
      by_cases c : s = r'
      · subst c; exact absurd (h1.trans h2) (lt_irrefl _)
      · rw [if_neg c, zero_add] at hs; exact absurd hs (sgnZ_ne τ)
    · rw [if_neg b, add_zero] at hr; exact absurd hr (sgnZ_ne σ)

theorem card_lt_pairs (n : ℕ) :
    2 * (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2).card = n * n - n := by
  set L := Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2
  set G := Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1
  have hLG : L.card = G.card := by
    have : G = L.image Prod.swap := by
      ext p; simp [L, G, Prod.swap]
      constructor
      · intro h; exact ⟨p.2, p.1, h, rfl⟩
      · rintro ⟨a, b, h, rfl⟩; exact h
    rw [this, Finset.card_image_of_injective _ Prod.swap_injective]
  have hdiag : (Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2).card = n := by
    have : (Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2) =
        Finset.univ.image fun i : Fin n => (i, i) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h; exact ⟨p.1, by rw [Prod.ext_iff]; exact ⟨rfl, h⟩⟩
      · rintro ⟨i, rfl⟩; rfl
    rw [this, Finset.card_image_of_injective _ (fun i j h => (Prod.ext_iff.1 h).1),
      Finset.card_univ, Fintype.card_fin]
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n × Fin n)))
    (fun p => p.1 = p.2)
  rw [hdiag, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hsplit
  have hne : (Finset.univ.filter fun p : Fin n × Fin n => ¬ p.1 = p.2) = L ∪ G := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, L, G]
    exact ⟨fun h => lt_or_gt_of_ne h, fun h => h.elim ne_of_lt (fun h => (ne_of_lt h).symm)⟩
  have hdisj : Disjoint L G := by
    rw [Finset.disjoint_left]
    intro p hp hq
    simp only [Finset.mem_filter, L, G] at hp hq
    exact absurd (hp.2.trans hq.2) (lt_irrefl _)
  rw [hne, Finset.card_union_of_disjoint hdisj] at hsplit
  omega

/-- `|Φ(D_n)| = 2n(n-1)`. -/
theorem card_PhiB [DecidableEq E] {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ E) :
    (PhiB e).card = 2 * n * (n - 1) := by
  unfold PhiB
  rw [Finset.card_image_of_injOn]
  · unfold rootIdx
    rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_bool]
    have := card_lt_pairs n
    have e2 : n * (n - 1) = n * n - n := by rw [Nat.mul_sub_one]
    rw [mul_assoc 2 n, e2, ← this]; ring
  · rintro ⟨⟨r, s⟩, σ, τ⟩ hq ⟨⟨r', s'⟩, σ', τ'⟩ hq' h
    simp only [rootIdx, Finset.coe_product, Set.mem_prod, Finset.coe_filter, Set.mem_setOf_eq,
      Finset.mem_univ, true_and, Finset.coe_univ, Set.mem_univ, and_true] at hq hq'
    simp only [rootVec_eq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := rootCoeff_inj hq hq' (intVec_inj e h)
    rfl

/-- Integer vectors of squared norm `2` are `±δ_r ± δ_s` with `r < s`. -/
theorem int_vec_two {n : ℕ} (m : Fin n → ℤ) (h : ∑ k, m k ^ 2 = 2) :
    ∃ r s σ τ, r < s ∧ m = rootCoeff r s σ τ := by
  have hle : ∀ k, m k ^ 2 ≤ 2 := fun k => h ▸ Finset.single_le_sum
    (f := fun k => m k ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ k)
  have hcases : ∀ k, m k = 0 ∨ m k = 1 ∨ m k = -1 := by
    intro k
    have := hle k
    have h1 : m k ≤ 1 := by nlinarith
    have h2 : -1 ≤ m k := by nlinarith
    omega
  set S := Finset.univ.filter fun k => m k ≠ 0
  have hsq : ∀ k, m k ^ 2 = if m k ≠ 0 then 1 else 0 := by
    intro k; rcases hcases k with h | h | h <;> simp [h]
  have hS : S.card = 2 := by
    rw [Finset.sum_congr rfl fun k _ => hsq k, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, mul_one] at h
    exact_mod_cast h
  obtain ⟨a, b, hab, hSab⟩ := Finset.card_eq_two.1 hS
  have hmem : ∀ k, m k ≠ 0 ↔ k = a ∨ k = b := by
    intro k
    have : k ∈ S ↔ k ∈ ({a, b} : Finset (Fin n)) := by rw [hSab]
    simpa [S] using this
  have hsgn : ∀ k, m k ≠ 0 → m k = sgnZ (decide (m k = 1)) := by
    intro k hk
    rcases hcases k with h | h | h
    · exact absurd h hk
    · simp [h, sgnZ]
    · simp [h, sgnZ]
  have build : ∀ r s, r ≠ s → (∀ k, m k ≠ 0 ↔ k = r ∨ k = s) →
      m = rootCoeff r s (decide (m r = 1)) (decide (m s = 1)) := by
    intro r s hrs hrs'
    funext k
    unfold rootCoeff
    by_cases hr : k = r
    · subst hr
      rw [if_pos rfl, if_neg hrs, add_zero]
      exact hsgn k ((hrs' k).2 (Or.inl rfl))
    · rw [if_neg hr, zero_add]
      by_cases hs : k = s
      · subst hs; rw [if_pos rfl]; exact hsgn k ((hrs' k).2 (Or.inr rfl))
      · rw [if_neg hs]
        by_contra hk
        rcases (hrs' k).1 hk with h | h
        · exact hr h
        · exact hs h
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact ⟨a, b, _, _, hlt, build a b hab hmem⟩
  · refine ⟨b, a, _, _, hgt, build b a hab.symm fun k => ?_⟩
    rw [hmem k]; exact or_comm

/-- **Integrality step of Theorem 2.** Let `e` be an orthonormal basis of a space of dimension
`n ≥ 9`, `i₁ ≠ i₂`, and `C` a set containing all `(e_i ± e_j)/√2` with `i ∈ {i₁,i₂}`,
`j ∉ {i₁,i₂}`, in which all doubled inner products are integers. Then every unit vector of `C`
lies in `Φ(D_n)` relative to `e`. -/
theorem integral_root [DecidableEq E] {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ E) (hn : 9 ≤ n)
    {C : Finset E} {i1 i2 : Fin n} (h12 : i1 ≠ i2)
    (hroots : ∀ i j : Fin n, (i = i1 ∨ i = i2) → ¬(j = i1 ∨ j = i2) → ∀ σ : Bool,
      (Real.sqrt 2)⁻¹ • (e i + sgn σ • e j) ∈ C)
    (hint : ∀ z ∈ C, ∀ w ∈ C, ∃ t : ℤ, 2 * ⟪z, w⟫ = t) {z : E} (hz : z ∈ C) (hz1 : ‖z‖ = 1) :
    z ∈ PhiB e := by
  set c : Fin n → ℝ := fun k => Real.sqrt 2 * ⟪e k, z⟫ with hc
  have hpm : ∀ i j : Fin n, (i = i1 ∨ i = i2) → ¬(j = i1 ∨ j = i2) → ∀ σ : Bool,
      ∃ t : ℤ, c i + sgn σ * c j = t := by
    intro i j hi hj σ
    obtain ⟨t, ht⟩ := hint z hz _ (hroots i j hi hj σ)
    refine ⟨t, ?_⟩
    rw [← ht, real_inner_smul_right, inner_add_right, real_inner_smul_right,
      real_inner_comm (e i) z, real_inner_comm (e j) z]
    simp only [hc]
    linear_combination (-(⟪e i, z⟫ + sgn σ * ⟪e j, z⟫)) * two_mul_rt2
  obtain ⟨j0, hj0⟩ : ∃ j0 : Fin n, ¬(j0 = i1 ∨ j0 = i2) := by
    by_contra hcon
    push_neg at hcon
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ {i1, i2} := by
      intro k _
      rcases hcon k with h | h <;> simp [h]
    have := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin] at this
    have := Finset.card_insert_le i1 ({i2} : Finset (Fin n))
    simp at this
    omega
  -- doubled coordinates are integers
  have h2c : ∀ k, ∃ t : ℤ, 2 * c k = t := by
    intro k
    by_cases hk : k = i1 ∨ k = i2
    · obtain ⟨t1, h1⟩ := hpm k j0 hk hj0 true
      obtain ⟨t2, h2⟩ := hpm k j0 hk hj0 false
      refine ⟨t1 + t2, ?_⟩
      simp only [sgn, if_true, Bool.false_eq_true, if_false] at h1 h2
      push_cast; linarith
    · obtain ⟨t1, h1⟩ := hpm i1 k (Or.inl rfl) hk true
      obtain ⟨t2, h2⟩ := hpm i1 k (Or.inl rfl) hk false
      refine ⟨t1 - t2, ?_⟩
      simp only [sgn, if_true, Bool.false_eq_true, if_false] at h1 h2
      push_cast; linarith
  choose N hN using h2c
  have hpar : ∀ k, ∃ u : ℤ, N k + N i1 = 2 * u := by
    intro k
    by_cases hk : k = i1
    · subst hk; exact ⟨N k, by ring⟩
    by_cases hk2 : k = i2
    · subst hk2
      obtain ⟨t1, h1⟩ := hpm k j0 (Or.inr rfl) hj0 true
      obtain ⟨t2, h2⟩ := hpm i1 j0 (Or.inl rfl) hj0 true
      simp only [sgn, if_true, one_mul] at h1 h2
      refine ⟨t1 + t2 - N j0, ?_⟩
      have := hN k; have := hN i1; have := hN j0
      have : ((N k + N i1 : ℤ) : ℝ) = ((2 * (t1 + t2 - N j0) : ℤ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
    · have hk' : ¬(k = i1 ∨ k = i2) := by tauto
      obtain ⟨t1, h1⟩ := hpm i1 k (Or.inl rfl) hk' true
      simp only [sgn, if_true, one_mul] at h1
      refine ⟨t1, ?_⟩
      have := hN k; have := hN i1
      have : ((N k + N i1 : ℤ) : ℝ) = ((2 * t1 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
  choose u hu using hpar
  -- Parseval
  have hpars : ∑ k, c k ^ 2 = 2 := by
    have h := e.sum_sq_inner_right z
    rw [hz1] at h
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    simp only [hc, mul_pow, hs2, ← Finset.mul_sum, h]; norm_num
  -- the odd case is impossible
  rcases Int.emod_two_eq_zero_or_one (N i1) with hev | hodd
  swap
  · exfalso
    have hodd' : ∀ k, 1 ≤ N k ^ 2 := by
      intro k
      have hk := hu k
      have : N k % 2 = 1 := by omega
      obtain ⟨v, hv⟩ : ∃ v, N k = 2 * v + 1 := ⟨N k / 2, by omega⟩
      rw [hv]
      rcases le_or_gt 0 v with h | h <;> nlinarith
    have hsum : (n : ℤ) ≤ ∑ k, N k ^ 2 := by
      have := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hodd' k
      simpa using this
    have hsum8 : ∑ k, (N k : ℝ) ^ 2 = 8 := by
      have : ∀ k, (N k : ℝ) ^ 2 = 4 * c k ^ 2 := fun k => by rw [← hN k]; ring
      rw [Finset.sum_congr rfl fun k _ => this k, ← Finset.mul_sum, hpars]; norm_num
    have : ∑ k, N k ^ 2 = 8 := by exact_mod_cast hsum8
    omega
  -- the even case: integer coordinates
  obtain ⟨v, hv⟩ : ∃ v, N i1 = 2 * v := ⟨N i1 / 2, by omega⟩
  set m : Fin n → ℤ := fun k => u k - v with hm
  have hcm : ∀ k, c k = m k := by
    intro k
    have h1 := hN k
    have h2 := hu k
    have : (N k : ℝ) = 2 * (m k : ℝ) := by
      simp only [hm]; push_cast
      have : ((N k + N i1 : ℤ) : ℝ) = ((2 * u k : ℤ) : ℝ) := by rw [h2]
      push_cast at this
      have hv' : (N i1 : ℝ) = 2 * v := by exact_mod_cast hv
      linarith
    linarith
  have hmsq : ∑ k, m k ^ 2 = 2 := by
    have : ∑ k, (m k : ℝ) ^ 2 = 2 := by
      rw [← hpars]; exact Finset.sum_congr rfl fun k _ => by rw [hcm k]
    exact_mod_cast this
  obtain ⟨r, s, σ, τ, hrs, hmr⟩ := int_vec_two m hmsq
  rw [mem_PhiB]
  refine ⟨r, s, σ, τ, hrs, ?_⟩
  rw [rootVec_eq, ← hmr]
  unfold intVec
  conv_lhs => rw [← e.sum_repr' z]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_smul, ← hcm k]
  congr 1
  simp only [hc]
  rw [← mul_assoc, inv_mul_cancel₀ (by positivity : Real.sqrt 2 ≠ 0), one_mul]

end InfoTheory.PaperProofs.KissingCodeHalfInnerProduct
