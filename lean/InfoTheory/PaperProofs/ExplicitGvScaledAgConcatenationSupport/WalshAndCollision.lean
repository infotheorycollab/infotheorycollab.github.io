import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.Defs

/-!
# Lemma 1 (Walsh Dual Identity) and Proposition 1 (Universal Collision Lower Bounds)

Formalizes:
- Lemma 1 (`lem:walsh`): Walsh dual identity for `Z(s)` and `Z̄(s)`, complementation symmetry
  `U(s)(1 - E_s(G)) ≤ Z̄(s) ≤ Z(s)`, the undetected error probability identity
  `E_s(G) = (1 + s)^m P_ue(C_in^⊥, s/(1+s))`, and the dual dimension `m - k` for full-rank `G`.
- Proposition 1 (`prop:collision`): algebraic identities for `t = s / (1 + √(1 - s²))`,
  `p₁ = t/(1+t)`, `p₂ = t²/(1+t²)`, and both finite-blocklength dual-syndrome collision lower
  bounds on `E_s(G)` (slice bound and tail-sum bound).
-/

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Finset BigOperators

noncomputable section

/-- Sign character `(-1)^x` for `x : ZMod 2`. -/
def zmod2Sign (x : ZMod 2) : ℝ :=
  if x = 0 then 1 else -1

lemma zmod2Sign_zero : zmod2Sign 0 = 1 := rfl
lemma zmod2Sign_one : zmod2Sign 1 = -1 := rfl

lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  match x with
  | ⟨0, _⟩ => left; rfl
  | ⟨1, _⟩ => right; rfl

lemma zmod2Sign_add (x y : ZMod 2) : zmod2Sign (x + y) = zmod2Sign x * zmod2Sign y := by
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl
  · simp [zmod2Sign]
  · simp [zmod2Sign]
  · simp [zmod2Sign]
  · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp [zmod2Sign, h11]

lemma zmod2Sign_sum {ι : Type*} (S : Finset ι) (f : ι → ZMod 2) :
    zmod2Sign (∑ i ∈ S, f i) = ∏ i ∈ S, zmod2Sign (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [zmod2Sign]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zmod2Sign_add, ih]

lemma zmod2_univ : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide

lemma zmod2_sum {α : Type*} [AddCommMonoid α] (f : ZMod 2 → α) :
    ∑ b : ZMod 2, f b = f 0 + f 1 := by
  rw [zmod2_univ, Finset.sum_pair (by decide)]

lemma dot_character_sum {k : ℕ} (w : Fin k → ZMod 2) :
    ∑ a : Fin k → ZMod 2, zmod2Sign (∑ i : Fin k, a i * w i) =
      if w = 0 then (2 : ℝ) ^ k else 0 := by
  have hprod : ∑ a : Fin k → ZMod 2, zmod2Sign (∑ i : Fin k, a i * w i) =
      ∏ i : Fin k, ∑ b : ZMod 2, zmod2Sign (b * w i) := by
    simp_rw [zmod2Sign_sum]
    exact (Fintype.prod_sum (fun i b => zmod2Sign (b * w i))).symm
  rw [hprod]
  by_cases hw : w = 0
  · subst hw
    simp [zmod2Sign]
  · simp only [hw, if_false]
    have hex : ∃ i : Fin k, w i ≠ 0 := by
      by_contra h
      push_neg at h
      exact hw (funext h)
    obtain ⟨i₀, hi₀⟩ := hex
    apply Finset.prod_eq_zero (Finset.mem_univ i₀)
    rcases zmod2_cases (w i₀) with h0 | h1
    · exact absurd h0 hi₀
    · rw [h1, zmod2_sum]
      simp [zmod2Sign]

/-- Single-bit Walsh identity: `((1-s)/(1+s))^(wt y) = (1+s)⁻¹ (1 + s (-1)^y)` for `y : ZMod 2`. -/
lemma bit_walsh_expansion (s : ℝ) (hs : 1 + s ≠ 0) (y : ZMod 2) :
    (zParam s) ^ (if y ≠ 0 then 1 else 0) =
      (1 + s)⁻¹ * (1 + s * zmod2Sign y) := by
  rcases zmod2_cases y with rfl | rfl
  · simp [zmod2Sign, hs]
  · simp [zParam, zmod2Sign]
    field_simp [hs]
    ring

/-- Complemented single-bit Walsh identity: `z^(1 - wt y) = (1+s)⁻¹ (1 - s (-1)^y)`. -/
lemma bit_walsh_expansion_comp (s : ℝ) (hs : 1 + s ≠ 0) (y : ZMod 2) :
    (zParam s) ^ (1 - if y ≠ 0 then 1 else 0) =
      (1 + s)⁻¹ * (1 + (-s) * zmod2Sign y) := by
  rcases zmod2_cases y with rfl | rfl
  · simp [zParam, zmod2Sign]
    field_simp [hs]
    ring
  · simp [zmod2Sign, hs]

lemma hammingWt_eq_sum {m : ℕ} (y : Fin m → ZMod 2) :
    hammingWt y = ∑ j : Fin m, (if y j ≠ 0 then 1 else 0) := by
  simp [hammingWt, Finset.card_filter]

lemma m_sub_hammingWt_eq_sum {m : ℕ} (y : Fin m → ZMod 2) :
    m - hammingWt y = ∑ j : Fin m, (1 - if y j ≠ 0 then 1 else 0) := by
  have hsum : ∑ j : Fin m, ((if y j ≠ 0 then 1 else 0) + (1 - if y j ≠ 0 then 1 else 0)) = m := by
    calc ∑ j : Fin m, ((if y j ≠ 0 then 1 else 0) + (1 - if y j ≠ 0 then 1 else 0))
        = ∑ _j : Fin m, (1 : ℕ) := Finset.sum_congr rfl fun j _ => by split_ifs <;> omega
      _ = m := by simp
  rw [Finset.sum_add_distrib, ← hammingWt_eq_sum] at hsum
  omega

/-- General Walsh expansion for `∏_j (1 + c * zmod2Sign (y j))`. -/
lemma prod_one_add_mul_sign {m : ℕ} (c : ℝ) (y : Fin m → ZMod 2) :
    ∏ j : Fin m, (1 + c * zmod2Sign (y j)) =
      ∑ v : Fin m → ZMod 2, c ^ hammingWt v * zmod2Sign (∑ j : Fin m, y j * v j) := by
  have h1 : ∀ j : Fin m, 1 + c * zmod2Sign (y j) =
      ∑ b : ZMod 2, c ^ (if b ≠ 0 then 1 else 0) * zmod2Sign (y j * b) := by
    intro j
    rw [zmod2_sum]
    simp [zmod2Sign]
  simp_rw [h1]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.prod_mul_distrib, zmod2Sign_sum, hammingWt_eq_sum, Finset.prod_pow_eq_pow_sum]

lemma inner_dot_transpose {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (a : Fin k → ZMod 2) (v : Fin m → ZMod 2) :
    ∑ j : Fin m, innerEncode G a j * v j = ∑ i : Fin k, a i * G.mulVec v i := by
  simp only [innerEncode, Matrix.vecMul, Matrix.mulVec, dotProduct]
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Averaging `∏_j (1 + c * (-1)^{(aG)_j})` over `a ∈ 𝔽₂^k` yields the dual weight enumerator. -/
lemma avg_walsh_general {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2)) (c : ℝ) :
    ((2 : ℝ) ^ k)⁻¹ * ∑ a : Fin k → ZMod 2, ∏ j : Fin m, (1 + c * zmod2Sign (innerEncode G a j)) =
      ∑ v ∈ Finset.univ.filter (fun v : Fin m → ZMod 2 => G.mulVec v = 0), c ^ hammingWt v := by
  simp_rw [prod_one_add_mul_sign, inner_dot_transpose]
  rw [Finset.sum_comm]
  have hinner : ∀ v : Fin m → ZMod 2,
      ∑ a : Fin k → ZMod 2, c ^ hammingWt v * zmod2Sign (∑ i : Fin k, a i * G.mulVec v i) =
        c ^ hammingWt v * (if G.mulVec v = 0 then (2 : ℝ) ^ k else 0) := by
    intro v
    rw [← Finset.mul_sum, dot_character_sum]
  simp_rw [hinner]
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs with h
  · have h2k : ((2 : ℝ) ^ k) ≠ 0 := by positivity
    field_simp [h2k]
  · ring

/-- **Lemma 1 (Walsh Dual Identity — `Z(s)`).** -/
theorem lemma1_walsh_Z {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2))
    {s : ℝ} (hs : 1 + s ≠ 0) :
    ZVal G s = UParam m s * (1 + EsVal G s) := by
  have h1 : ∀ a : Fin k → ZMod 2,
      (zParam s) ^ hammingWt (innerEncode G a) =
        UParam m s * ∏ j : Fin m, (1 + s * zmod2Sign (innerEncode G a j)) := by
    intro a
    rw [hammingWt_eq_sum, ← Finset.prod_pow_eq_pow_sum]
    simp_rw [bit_walsh_expansion s hs]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      inv_pow, UParam]
  simp only [ZVal, h1, ← Finset.mul_sum]
  rw [mul_left_comm, avg_walsh_general]
  congr 1
  have hsplit : (Finset.univ.filter (fun v : Fin m → ZMod 2 => G.mulVec v = 0)) =
      insert 0 (Finset.univ.filter (fun v : Fin m → ZMod 2 => G.mulVec v = 0 ∧ v ≠ 0)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hv
      by_cases h0 : v = 0
      · left; exact h0
      · right; exact ⟨hv, h0⟩
    · rintro (rfl | ⟨hv, _⟩)
      · simp
      · exact hv
  rw [hsplit, Finset.sum_insert (by simp), hammingWt_zero, pow_zero, EsVal]

/-- **Lemma 1 (Walsh Dual Identity — `Z̄(s)`).** -/
theorem lemma1_walsh_ZBar {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2))
    {s : ℝ} (hs : 1 + s ≠ 0) :
    ZBarVal G s = UParam m s *
      ∑ v ∈ Finset.univ.filter (fun v : Fin m → ZMod 2 => G.mulVec v = 0), (-s) ^ hammingWt v := by
  have h1 : ∀ a : Fin k → ZMod 2,
      (zParam s) ^ (m - hammingWt (innerEncode G a)) =
        UParam m s * ∏ j : Fin m, (1 + (-s) * zmod2Sign (innerEncode G a j)) := by
    intro a
    rw [m_sub_hammingWt_eq_sum, ← Finset.prod_pow_eq_pow_sum]
    simp_rw [bit_walsh_expansion_comp s hs]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      inv_pow, UParam]
  simp only [ZBarVal, h1, ← Finset.mul_sum]
  rw [mul_left_comm, avg_walsh_general]

lemma EsVal_nonneg {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2)) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ EsVal G s :=
  Finset.sum_nonneg fun _ _ => pow_nonneg hs _

/-- **Lemma 1 (Complementation Symmetry Inequalities).** -/
theorem lemma1_walsh_ineqs {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2))
    {s : ℝ} (hs0 : 0 < s) :
    UParam m s ≤ ZVal G s ∧
    UParam m s * (1 - EsVal G s) ≤ ZBarVal G s ∧
    ZBarVal G s ≤ ZVal G s := by
  have hs : 1 + s ≠ 0 := by linarith
  have hU : 0 ≤ UParam m s := by
    rw [UParam]; positivity
  rw [lemma1_walsh_Z G hs, lemma1_walsh_ZBar G hs]
  have hsplit : ∑ v ∈ Finset.univ.filter (fun v : Fin m → ZMod 2 => G.mulVec v = 0),
        (-s) ^ hammingWt v =
      1 + ∑ v ∈ Finset.univ.filter (fun v : Fin m → ZMod 2 => G.mulVec v = 0 ∧ v ≠ 0),
        (-s) ^ hammingWt v := by
    have hset : (Finset.univ.filter (fun v : Fin m → ZMod 2 => G.mulVec v = 0)) =
        insert 0 (Finset.univ.filter (fun v : Fin m → ZMod 2 => G.mulVec v = 0 ∧ v ≠ 0)) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases h0 : v = 0 <;> simp [h0]
    rw [hset, Finset.sum_insert (by simp), hammingWt_zero, pow_zero]
  rw [hsplit]
  have hE : 0 ≤ EsVal G s := EsVal_nonneg G hs0.le
  have hsum_le : ∑ v ∈ Finset.univ.filter (fun v : Fin m → ZMod 2 => G.mulVec v = 0 ∧ v ≠ 0),
      (-s) ^ hammingWt v ≤ EsVal G s := by
    apply Finset.sum_le_sum
    intro v _
    calc (-s) ^ hammingWt v ≤ |(-s) ^ hammingWt v| := le_abs_self _
      _ = s ^ hammingWt v := by rw [abs_pow, abs_neg, abs_of_pos hs0]
  have hneg_le : -EsVal G s ≤
      ∑ v ∈ Finset.univ.filter (fun v : Fin m → ZMod 2 => G.mulVec v = 0 ∧ v ≠ 0),
        (-s) ^ hammingWt v := by
    rw [EsVal, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro v _
    have := neg_abs_le ((-s) ^ hammingWt v)
    rwa [abs_pow, abs_neg, abs_of_pos hs0] at this
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · exact mul_le_mul_of_nonneg_left (by linarith) hU
  · exact mul_le_mul_of_nonneg_left (by linarith) hU

/-- **Lemma 1 (Undetected Error Probability Link).** -/
theorem lemma1_pue_link {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2))
    {s : ℝ} (hs : 1 + s ≠ 0) :
    EsVal G s = (1 + s) ^ m * PueVal G (s / (1 + s)) := by
  simp only [EsVal, PueVal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hw : hammingWt v ≤ m := hammingWt_le v
  have h1 : 1 - s / (1 + s) = (1 + s)⁻¹ := by field_simp [hs]; ring
  rw [h1, div_pow, inv_pow]
  have hpow : (1 + s) ^ hammingWt v * (1 + s) ^ (m - hammingWt v) = (1 + s) ^ m := by
    rw [← pow_add, Nat.add_sub_of_le hw]
  have hne : (1 + s) ^ m ≠ 0 := pow_ne_zero m hs
  have hne1 : (1 + s) ^ hammingWt v ≠ 0 := pow_ne_zero _ hs
  have hne2 : (1 + s) ^ (m - hammingWt v) ≠ 0 := pow_ne_zero _ hs
  field_simp [hne1, hne2]
  rw [← hpow]; ring

/-- **Lemma 1 (Dual Code Dimension for Full Row Rank `G`).** -/
theorem lemma1_dual_finrank {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (hinj : Function.Injective (innerEncode G)) :
    Module.finrank (ZMod 2) (dualCode G) = m - k := by
  -- `Matrix.vecMulLinear G` is injective iff `Matrix.mulVecLin G` is surjective
  -- Use rank-nullity on `Matrix.mulVecLin G : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2)`
  have hnull := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin G)
  have hdom : Module.finrank (ZMod 2) (Fin m → ZMod 2) = m := by simp
  rw [hdom] at hnull
  -- Show `Matrix.mulVecLin G` is surjective via dual / rank equality
  have hsurj : LinearMap.range (Matrix.mulVecLin G) = ⊤ := by
    -- By finrank: `finrank (range (mulVecLin G)) = finrank (range (mulVecLin Gᵀ))`
    -- Since `innerEncode G a = Gᵀ.mulVec a`, injectivity of `innerEncode G` means
    -- `ker (mulVecLin Gᵀ) = ⊥`, so `finrank (range (mulVecLin Gᵀ)) = k`.
    have hkerT : LinearMap.ker (Matrix.mulVecLin G.transpose) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro a ha
      apply hinj
      change Matrix.vecMul a G = Matrix.vecMul 0 G
      rw [Matrix.zero_vecMul]
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose] at ha
      exact ha
    have hrT := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin G.transpose)
    rw [hkerT, finrank_bot, add_zero, Module.finrank_fin_fun] at hrT
    have hrank_eq : Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin G)) =
        Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin G.transpose)) := by
      simpa [Matrix.rank] using (Matrix.rank_transpose G).symm
    have hrange_k : Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin G)) = k :=
      hrank_eq.trans hrT
    exact Submodule.eq_top_of_finrank_eq (by rw [hrange_k, Module.finrank_fin_fun])
  rw [hsurj, finrank_top, Module.finrank_fin_fun] at hnull
  change Module.finrank (ZMod 2) (LinearMap.ker (Matrix.mulVecLin G)) = m - k
  omega

/-! ### Proposition 1: Universal Finite-Blocklength Collision Lower Bounds on `E_s(G)` -/

/-- Algebraic root `t(s) = s / (1 + √(1 - s²))`. -/
def collT (s : ℝ) : ℝ := s / (1 + Real.sqrt (1 - s ^ 2))

/-- First collision probability `p₁(s) = t / (1 + t)`. -/
def collP1 (s : ℝ) : ℝ := collT s / (1 + collT s)

/-- Second collision probability `p₂(s) = t² / (1 + t²)`. -/
def collP2 (s : ℝ) : ℝ := (collT s) ^ 2 / (1 + (collT s) ^ 2)

/-- **Proposition 1 (Algebraic Identities for `t, p₁, p₂`).** -/
theorem prop1_algebraic_ids {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    0 < collT s ∧ collT s < 1 ∧
    2 * collT s / (1 + (collT s) ^ 2) = s ∧
    (1 + collT s) ^ 2 / (1 + (collT s) ^ 2) = 1 + s ∧
    0 < collP2 s ∧ collP2 s < collP1 s ∧ collP1 s < 1 / 2 := by
  have h1s2 : 0 < 1 - s ^ 2 := by nlinarith
  have hsq_pos : 0 < Real.sqrt (1 - s ^ 2) := Real.sqrt_pos.mpr h1s2
  have hden_pos : 0 < 1 + Real.sqrt (1 - s ^ 2) := by linarith
  have ht_pos : 0 < collT s := div_pos hs0 hden_pos
  have ht_lt1 : collT s < 1 := by
    rw [collT, div_lt_one hden_pos]; linarith
  have hsq_sq : (Real.sqrt (1 - s ^ 2)) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt h1s2.le
  have h2t : 2 * collT s / (1 + (collT s) ^ 2) = s := by
    rw [collT]
    have hden_ne : 1 + Real.sqrt (1 - s ^ 2) ≠ 0 := hden_pos.ne'
    have h1t2_ne : 1 + (s / (1 + Real.sqrt (1 - s ^ 2))) ^ 2 ≠ 0 := by positivity
    rw [div_eq_iff h1t2_ne]
    field_simp [hden_ne]
    nlinarith [hsq_sq]
  have h1t : (1 + collT s) ^ 2 / (1 + (collT s) ^ 2) = 1 + s := by
    have h1t2_ne : 1 + (collT s) ^ 2 ≠ 0 := by positivity
    calc (1 + collT s) ^ 2 / (1 + (collT s) ^ 2)
        = (1 + (collT s) ^ 2 + 2 * collT s) / (1 + (collT s) ^ 2) := by ring
      _ = 1 + 2 * collT s / (1 + (collT s) ^ 2) := by
          rw [add_div, div_self h1t2_ne]
      _ = 1 + s := by rw [h2t]
  have hp2_pos : 0 < collP2 s := by rw [collP2]; positivity
  have hp2_lt_p1 : collP2 s < collP1 s := by
    rw [collP2, collP1, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hp1_lt_half : collP1 s < 1 / 2 := by
    rw [collP1, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  exact ⟨ht_pos, ht_lt1, h2t, h1t, hp2_pos, hp2_lt_p1, hp1_lt_half⟩

/-- Indicator vector of a subset `S ⊆ Fin m` in `𝔽₂^m`. -/
def subsetIndicator {m : ℕ} (S : Finset (Fin m)) : Fin m → ZMod 2 :=
  fun j => if j ∈ S then 1 else 0

lemma hammingWt_subsetIndicator {m : ℕ} (S : Finset (Fin m)) :
    hammingWt (subsetIndicator S) = S.card := by
  simp only [hammingWt, subsetIndicator]
  congr 1
  ext j
  simp

lemma mulVec_subsetIndicator {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (S : Finset (Fin m)) :
    G.mulVec (subsetIndicator S) = fun i => ∑ j ∈ S, G i j := by
  ext i
  simp [Matrix.mulVec, dotProduct, subsetIndicator, Finset.sum_ite_mem]

lemma subsetIndicator_add {m : ℕ} (S₁ S₂ : Finset (Fin m)) :
    subsetIndicator S₁ + subsetIndicator S₂ = subsetIndicator (symmDiff S₁ S₂) := by
  ext j
  simp only [Pi.add_apply, subsetIndicator, Finset.mem_symmDiff]
  by_cases h1 : j ∈ S₁ <;> by_cases h2 : j ∈ S₂ <;> simp [h1, h2]
  decide

lemma subsetIndicator_inj {m : ℕ} : Function.Injective (@subsetIndicator m) := by
  intro S₁ S₂ h
  ext j
  have hj := congrFun h j
  simp only [subsetIndicator] at hj
  by_cases h1 : j ∈ S₁ <;> by_cases h2 : j ∈ S₂ <;> simp_all

lemma subsetIndicator_surj {m : ℕ} (v : Fin m → ZMod 2) :
    ∃ S : Finset (Fin m), subsetIndicator S = v := by
  refine ⟨Finset.univ.filter (fun j => v j ≠ 0), ?_⟩
  ext j
  simp only [subsetIndicator, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases zmod2_cases (v j) with h | h <;> simp [h]

/-- Exact coordinatewise factorization for ordered pairs `(S₁, S₂)` with fixed symmetric difference `D`. -/
lemma sum_pairs_fixed_symmDiff {m : ℕ} (t : ℝ) (D : Finset (Fin m)) :
    ∑ p ∈ (Finset.univ : Finset (Finset (Fin m) × Finset (Fin m))).filter
        (fun p => symmDiff p.1 p.2 = D),
      t ^ (p.1.card + p.2.card) =
      (2 * t) ^ D.card * (1 + t ^ 2) ^ (m - D.card) := by
  -- Bijection between `{ (S₁, S₂) | S₁ △ S₂ = D }` and `Finset (Fin m)` via `(S₁, S₂) ↦ S₁`:
  -- Given `S₁`, `S₂` is uniquely `symmDiff S₁ D`, and `|S₁| + |S₁ △ D| = |D| + 2 |S₁ \ D|`.
  have hbij : ∑ p ∈ (Finset.univ : Finset (Finset (Fin m) × Finset (Fin m))).filter
        (fun p => symmDiff p.1 p.2 = D),
      t ^ (p.1.card + p.2.card) =
      ∑ S₁ : Finset (Fin m), t ^ (S₁.card + (symmDiff S₁ D).card) := by
    refine Finset.sum_nbij (fun p => p.1) ?_ ?_ ?_ ?_
    · intro p _; exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ heq
      dsimp only at heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      ext1
      · exact heq
      · have h1 : p₁.2 = symmDiff p₁.1 D := by
          rw [← hp₁, symmDiff_symmDiff_cancel_left]
        have h2 : p₂.2 = symmDiff p₂.1 D := by
          rw [← hp₂, symmDiff_symmDiff_cancel_left]
        rw [h1, h2, heq]
    · intro S₁ _
      refine ⟨(S₁, symmDiff S₁ D), ?_, rfl⟩
      simp [symmDiff_symmDiff_cancel_left]
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have h2 : p.2 = symmDiff p.1 D := by rw [← hp, symmDiff_symmDiff_cancel_left]
      rw [h2]
  rw [hbij]
  -- Split `S₁` into `A = S₁ ∩ D` (arbitrary subset of `D`) and `B = S₁ \ D` (arbitrary subset of `Dᶜ`).
  -- Note `|S₁| + |S₁ △ D| = |D| + 2 |B|`.
  have hcard : ∀ S₁ : Finset (Fin m),
      S₁.card + (symmDiff S₁ D).card = D.card + 2 * (S₁ \ D).card := by
    intro S₁
    have h1 : S₁.card = (S₁ ∩ D).card + (S₁ \ D).card := (Finset.card_inter_add_card_sdiff S₁ D).symm
    have h2 : (symmDiff S₁ D).card = (S₁ \ D).card + (D \ S₁).card := by
      rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
    have h3 : D.card = (S₁ ∩ D).card + (D \ S₁).card := by
      rw [Finset.inter_comm]; exact (Finset.card_inter_add_card_sdiff D S₁).symm
    omega
  simp_rw [hcard]
  -- Now reindex `S₁` by `(A, B) ∈ D.powerset ×ˢ Dᶜ.powerset`
  have hpow : ∑ S₁ : Finset (Fin m), t ^ (D.card + 2 * (S₁ \ D).card) =
      ∑ p ∈ D.powerset ×ˢ Dᶜ.powerset, t ^ (D.card + 2 * p.2.card) := by
    refine Finset.sum_nbij (fun S₁ => (S₁ ∩ D, S₁ \ D)) ?_ ?_ ?_ ?_
    · intro S₁ _
      simp only [Finset.mem_product, Finset.mem_powerset]
      exact ⟨Finset.inter_subset_right, fun x hx => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2⟩
    · intro S₁ _ S₂ _ h
      simp only [Prod.mk.injEq] at h
      ext x
      by_cases hx : x ∈ D
      · have := Finset.ext_iff.mp h.1 x
        simp [hx] at this; exact this
      · have := Finset.ext_iff.mp h.2 x
        simp [hx] at this; exact this
    · intro ⟨A, B⟩ hAB
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_powerset] at hAB
      refine ⟨A ∪ B, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
      ext1
      · ext x
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hA | hB, hD⟩
          · exact hA
          · exact absurd hD (Finset.mem_compl.mp (hAB.2 hB))
        · intro hA; exact ⟨Or.inl hA, hAB.1 hA⟩
      · ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hA | hB, hD⟩
          · exact absurd (hAB.1 hA) hD
          · exact hB
        · intro hB; exact ⟨Or.inr hB, Finset.mem_compl.mp (hAB.2 hB)⟩
    · intro S₁ _; rfl
  rw [hpow, Finset.sum_product]
  simp_rw [pow_add, pow_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
  -- Now evaluate `∑ B ∈ Dᶜ.powerset, (t^2)^B.card = (1 + t^2)^(Dᶜ.card)`
  have hbinom : ∑ B ∈ Dᶜ.powerset, (t ^ 2) ^ B.card = (1 + t ^ 2) ^ Dᶜ.card := by
    have hprod : ∏ _j ∈ Dᶜ, (t ^ 2 + 1) = ∑ B ∈ Dᶜ.powerset, (t ^ 2) ^ B.card := by
      rw [Finset.prod_add]
      refine Finset.sum_congr rfl fun B _ => by simp
    rw [← hprod, Finset.prod_const, add_comm]
  rw [hbinom, Finset.card_compl, Fintype.card_fin]
  rw [mul_pow]
  push_cast
  ring

/-- General family collision lower bound on `E_s(G)`. -/
theorem prop1_collision_general {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2))
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ℱ : Finset (Finset (Fin m))) :
    EsVal G s ≥ ((1 + (collT s) ^ 2) ^ m)⁻¹ *
      (((2 : ℝ) ^ k)⁻¹ * (∑ S ∈ ℱ, (collT s) ^ S.card) ^ 2 -
        ∑ S ∈ ℱ, (collT s) ^ (2 * S.card)) := by
  set t := collT s
  obtain ⟨ht_pos, _, h2t, _, _, _, _⟩ := prop1_algebraic_ids hs0 hs1
  have h1t2_pos : 0 < (1 + t ^ 2) ^ m := by positivity
  -- Step 1: Partition `ℱ` by syndrome `g(S) = G.mulVec (subsetIndicator S)` and apply Cauchy--Schwarz.
  set syn : Finset (Fin m) → (Fin k → ZMod 2) := fun S => G.mulVec (subsetIndicator S)
  set bucket : (Fin k → ZMod 2) → ℝ := fun u =>
    ∑ S ∈ ℱ.filter (fun S => syn S = u), t ^ S.card
  have hsum_buckets : ∑ u : Fin k → ZMod 2, bucket u = ∑ S ∈ ℱ, t ^ S.card := by
    simp only [bucket]
    rw [← Finset.sum_fiberwise_of_maps_to (g := syn) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  have hcs : (∑ S ∈ ℱ, t ^ S.card) ^ 2 ≤ (2 : ℝ) ^ k * ∑ u : Fin k → ZMod 2, (bucket u) ^ 2 := by
    rw [← hsum_buckets]
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin k → ZMod 2))) (f := bucket)
    simpa [Fintype.card_fun, Fintype.card_fin] using h
  -- Step 2: Expand `∑ u, (bucket u)^2` as colliding pairs `(S₁, S₂) ∈ ℱ × ℱ` with `syn S₁ = syn S₂`.
  have hcoll_eq : ∑ u : Fin k → ZMod 2, (bucket u) ^ 2 =
      ∑ p ∈ (ℱ ×ˢ ℱ).filter (fun p => syn p.1 = syn p.2), t ^ (p.1.card + p.2.card) := by
    have h1 : ∀ u : Fin k → ZMod 2, (bucket u) ^ 2 =
        ∑ p ∈ (ℱ.filter (fun S => syn S = u)) ×ˢ (ℱ.filter (fun S => syn S = u)),
          t ^ (p.1.card + p.2.card) := by
      intro u
      simp only [bucket]
      rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun p _ => (pow_add t p.1.card p.2.card).symm
    simp_rw [h1]
    rw [← Finset.sum_biUnion]
    · congr 1
      ext ⟨S₁, S₂⟩
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_filter]
      constructor
      · rintro ⟨u, ⟨h1, rfl⟩, ⟨h2, hu⟩⟩
        exact ⟨⟨h1, h2⟩, hu.symm⟩
      · rintro ⟨⟨h1, h2⟩, heq⟩
        exact ⟨syn S₁, ⟨h1, rfl⟩, ⟨h2, heq.symm⟩⟩
    · intro u₁ _ u₂ _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      rintro ⟨S₁, S₂⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_filter] at h1 h2
      exact hne (h1.1.2.symm.trans h2.1.2)
  -- Step 3: Split colliding pairs into diagonal (`p.1 = p.2`) and off-diagonal (`p.1 ≠ p.2`).
  have hsplit : ∑ p ∈ (ℱ ×ˢ ℱ).filter (fun p => syn p.1 = syn p.2), t ^ (p.1.card + p.2.card) =
      (∑ S ∈ ℱ, t ^ (2 * S.card)) +
      ∑ p ∈ (ℱ ×ˢ ℱ).filter (fun p => syn p.1 = syn p.2 ∧ p.1 ≠ p.2),
        t ^ (p.1.card + p.2.card) := by
    have hpart := (Finset.sum_filter_add_sum_filter_not
      ((ℱ ×ˢ ℱ).filter (fun p => syn p.1 = syn p.2)) (fun p => p.1 = p.2)
      (fun p => t ^ (p.1.card + p.2.card))).symm
    rw [hpart]
    congr 1
    · refine Finset.sum_nbij (fun p => p.1) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp
        exact hp.1.1.1
      · intro p₁ hp₁ p₂ hp₂ heq
        dsimp only at heq
        simp only [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
        ext1; exact heq; rw [← hp₁.2, ← hp₂.2, heq]
      · intro S hS
        rw [Finset.mem_coe] at hS
        exact ⟨(S, S), by simp [hS], rfl⟩
      · intro p hp
        simp only [Finset.mem_filter] at hp
        rw [hp.2, two_mul]
    · congr 1
      ext p
      simp only [Finset.mem_filter]
      tauto
  -- Step 4: Bound the off-diagonal sum by all pairs with `S₁ △ S₂ ∈ C_in^⊥ \ {0}`.
  have hoff : ∑ p ∈ (ℱ ×ˢ ℱ).filter (fun p => syn p.1 = syn p.2 ∧ p.1 ≠ p.2),
        t ^ (p.1.card + p.2.card) ≤
      (1 + t ^ 2) ^ m * EsVal G s := by
    -- First drop `ℱ ×ˢ ℱ` to `univ`
    have hsub : (ℱ ×ˢ ℱ).filter (fun p => syn p.1 = syn p.2 ∧ p.1 ≠ p.2) ⊆
        (Finset.univ : Finset (Finset (Fin m) × Finset (Fin m))).filter
          (fun p => G.mulVec (subsetIndicator (symmDiff p.1 p.2)) = 0 ∧
            subsetIndicator (symmDiff p.1 p.2) ≠ 0) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      refine ⟨?_, ?_⟩
      · rw [← subsetIndicator_add, Matrix.mulVec_add]
        change syn p.1 + syn p.2 = 0
        rw [hp.2.1]
        ext i
        simp only [Pi.add_apply, Pi.zero_apply]
        rcases zmod2_cases (syn p.2 i) with h | h <;> simp [h]
        decide
      · intro h0
        have h0' : subsetIndicator (symmDiff p.1 p.2) = subsetIndicator ∅ := by
          rw [h0]; ext j; simp [subsetIndicator]
        have hsd : symmDiff p.1 p.2 = ∅ := subsetIndicator_inj h0'
        exact hp.2.2 (symmDiff_eq_bot.mp hsd)
    have hle1 : ∑ p ∈ (ℱ ×ˢ ℱ).filter (fun p => syn p.1 = syn p.2 ∧ p.1 ≠ p.2),
          t ^ (p.1.card + p.2.card) ≤
        ∑ p ∈ (Finset.univ : Finset (Finset (Fin m) × Finset (Fin m))).filter
          (fun p => G.mulVec (subsetIndicator (symmDiff p.1 p.2)) = 0 ∧
            subsetIndicator (symmDiff p.1 p.2) ≠ 0),
          t ^ (p.1.card + p.2.card) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    refine hle1.trans_eq ?_
    -- Group by `v = subsetIndicator (symmDiff p.1 p.2) ∈ C_in^⊥ \ {0}`
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun p : Finset (Fin m) × Finset (Fin m) => subsetIndicator (symmDiff p.1 p.2))
      (t := Finset.univ.filter (fun v : Fin m → ZMod 2 => G.mulVec v = 0 ∧ v ≠ 0))
      (fun p hp => by simpa using hp)]
    rw [EsVal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    obtain ⟨D, rfl⟩ := subsetIndicator_surj v
    have hfilt : ((Finset.univ : Finset (Finset (Fin m) × Finset (Fin m))).filter
        (fun p => G.mulVec (subsetIndicator (symmDiff p.1 p.2)) = 0 ∧
          subsetIndicator (symmDiff p.1 p.2) ≠ 0)).filter
        (fun p => subsetIndicator (symmDiff p.1 p.2) = subsetIndicator D) =
      (Finset.univ : Finset (Finset (Fin m) × Finset (Fin m))).filter
        (fun p => symmDiff p.1 p.2 = D) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      constructor
      · intro h; exact subsetIndicator_inj h.2
      · intro h; rw [h]; exact ⟨hv, rfl⟩
    rw [hfilt, sum_pairs_fixed_symmDiff t D, hammingWt_subsetIndicator]
    have hDle : D.card ≤ m := by simpa using Finset.card_le_univ D
    rw [← h2t, div_pow]
    have hpow : (1 + t ^ 2) ^ D.card * (1 + t ^ 2) ^ (m - D.card) = (1 + t ^ 2) ^ m := by
      rw [← pow_add, Nat.add_sub_of_le hDle]
    have hne : (1 + t ^ 2) ^ D.card ≠ 0 := by positivity
    field_simp [hne]
    rw [← hpow]; ring
  -- Combine Steps 1--4
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hstep : ((2 : ℝ) ^ k)⁻¹ * (∑ S ∈ ℱ, t ^ S.card) ^ 2 ≤
      (∑ S ∈ ℱ, t ^ (2 * S.card)) + (1 + t ^ 2) ^ m * EsVal G s := by
    calc ((2 : ℝ) ^ k)⁻¹ * (∑ S ∈ ℱ, t ^ S.card) ^ 2
        ≤ ∑ u : Fin k → ZMod 2, (bucket u) ^ 2 := by
          rw [inv_mul_le_iff₀ h2k_pos]; exact hcs
      _ = (∑ S ∈ ℱ, t ^ (2 * S.card)) +
          ∑ p ∈ (ℱ ×ˢ ℱ).filter (fun p => syn p.1 = syn p.2 ∧ p.1 ≠ p.2),
            t ^ (p.1.card + p.2.card) := by rw [hcoll_eq, hsplit]
      _ ≤ (∑ S ∈ ℱ, t ^ (2 * S.card)) + (1 + t ^ 2) ^ m * EsVal G s := by linarith
  rw [ge_iff_le, inv_mul_le_iff₀ h1t2_pos]
  linarith

/-- **Proposition 1 (Slice Collision Lower Bound — eq. (coll-slice)).** -/
theorem prop1_collision_slice {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2))
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {j : ℕ} (hj : j ≤ m) :
    EsVal G s ≥
      ((collT s) ^ (2 * j) * (Nat.choose m j : ℝ) ^ 2) /
        ((2 : ℝ) ^ k * (1 + (collT s) ^ 2) ^ m) *
        (1 - (2 : ℝ) ^ k / (Nat.choose m j : ℝ)) := by
  set t := collT s
  have hgen := prop1_collision_general G hs0 hs1 (Finset.powersetCard j (Finset.univ : Finset (Fin m)))
  have hcard : (Finset.powersetCard j (Finset.univ : Finset (Fin m))).card = Nat.choose m j := by
    simp
  have hsum1 : ∑ S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin m)), t ^ S.card =
      (Nat.choose m j : ℝ) * t ^ j := by
    have : ∀ S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin m)), t ^ S.card = t ^ j := by
      intro S hS; rw [(Finset.mem_powersetCard.mp hS).2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, hcard, nsmul_eq_mul]
  have hsum2 : ∑ S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin m)), t ^ (2 * S.card) =
      (Nat.choose m j : ℝ) * t ^ (2 * j) := by
    have : ∀ S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin m)),
        t ^ (2 * S.card) = t ^ (2 * j) := by
      intro S hS; rw [(Finset.mem_powersetCard.mp hS).2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, hcard, nsmul_eq_mul]
  rw [hsum1, hsum2] at hgen
  refine le_trans ?_ hgen
  have hch_pos : (0 : ℝ) < (Nat.choose m j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hj)
  have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
  have h1t2_ne : (1 + t ^ 2) ^ m ≠ 0 := by positivity
  have hpow2 : (t ^ j) ^ 2 = t ^ (2 * j) := by rw [← pow_mul, mul_comm]
  rw [mul_pow, hpow2]
  field_simp [hch_pos.ne', h2k_ne, h1t2_ne]
  ring_nf
  exact le_refl _

/-- **Proposition 1 (Tail-Sum Collision Lower Bound — eq. (coll-tail)).** -/
theorem prop1_collision_tail {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2))
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {L : ℕ} (hL : L ≤ m) :
    EsVal G s ≥
      (binTailGe m (collP1 s) L) ^ 2 * ((1 + s) ^ m / (2 : ℝ) ^ k) -
        binTailGe m (collP2 s) L := by
  set t := collT s
  obtain ⟨ht_pos, _, _, h1t, _, _, _⟩ := prop1_algebraic_ids hs0 hs1
  set ℱ := (Finset.univ : Finset (Finset (Fin m))).filter (fun S => L ≤ S.card)
  have hgen := prop1_collision_general G hs0 hs1 ℱ
  -- Evaluate `∑_{S ∈ ℱ} c^{|S|} = (1 + c)^m * binTailGe m (c/(1+c)) L`
  have htail_sum : ∀ c : ℝ, 0 < c →
      ∑ S ∈ ℱ, c ^ S.card = (1 + c) ^ m * binTailGe m (c / (1 + c)) L := by
    intro c hc
    have h1c : 1 + c ≠ 0 := by linarith
    -- Group `ℱ` by `j = S.card ∈ Icc L m`
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc L m)
      (fun S hS => by
        simp only [ℱ, Finset.mem_filter, Finset.mem_univ, true_and] at hS
        exact Finset.mem_Icc.mpr ⟨hS, by simpa using Finset.card_le_univ S⟩)]
    rw [binTailGe, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
    have hLj : L ≤ j := (Finset.mem_Icc.mp hj).1
    have hfilt : ℱ.filter (fun S => S.card = j) =
        Finset.powersetCard j (Finset.univ : Finset (Fin m)) := by
      ext S
      simp only [ℱ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_univ]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hLj, h⟩⟩
    rw [hfilt]
    have hconst : ∑ S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin m)), c ^ S.card =
        (Nat.choose m j : ℝ) * c ^ j := by
      have : ∀ S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin m)), c ^ S.card = c ^ j := by
        intro S hS; rw [(Finset.mem_powersetCard.mp hS).2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hconst, binProb]
    have h1sub : 1 - c / (1 + c) = (1 + c)⁻¹ := by field_simp [h1c]; ring
    rw [h1sub, div_pow, inv_pow]
    have hpow : (1 + c) ^ j * (1 + c) ^ (m - j) = (1 + c) ^ m := by
      rw [← pow_add, Nat.add_sub_of_le hjm]
    have hne1 : (1 + c) ^ j ≠ 0 := pow_ne_zero _ h1c
    have hne2 : (1 + c) ^ (m - j) ≠ 0 := pow_ne_zero _ h1c
    field_simp [hne1, hne2]
    rw [← hpow]; ring
  have h1 := htail_sum t ht_pos
  have h2 : ∑ S ∈ ℱ, t ^ (2 * S.card) = (1 + t ^ 2) ^ m * binTailGe m (collP2 s) L := by
    have : ∀ S ∈ ℱ, t ^ (2 * S.card) = (t ^ 2) ^ S.card := fun S _ => pow_mul t 2 S.card
    rw [Finset.sum_congr rfl this]
    exact htail_sum (t ^ 2) (sq_pos_of_pos ht_pos)
  rw [h1, h2] at hgen
  refine le_trans ?_ hgen
  have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
  have h1t2_ne : (1 + t ^ 2) ^ m ≠ 0 := by positivity
  have h1s_eq : (1 + s) ^ m = ((1 + t) ^ m) ^ 2 / (1 + t ^ 2) ^ m := by
    rw [← pow_mul, mul_comm m 2, pow_mul, ← div_pow, h1t]
  rw [h1s_eq, mul_pow]
  change ((binTailGe m (collP1 s) L) ^ 2 * (((1 + t) ^ m) ^ 2 / (1 + t ^ 2) ^ m / (2 : ℝ) ^ k) -
      binTailGe m (collP2 s) L) ≤
    ((1 + t ^ 2) ^ m)⁻¹ *
      (((2 : ℝ) ^ k)⁻¹ * (((1 + t) ^ m) ^ 2 * (binTailGe m (collP1 s) L) ^ 2) -
        (1 + t ^ 2) ^ m * binTailGe m (collP2 s) L)
  field_simp [h2k_ne, h1t2_ne]
  exact le_refl _

end

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation
