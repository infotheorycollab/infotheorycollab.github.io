import InfoTheory.PaperProofs.DmcReliabilityLimitDistanceSupport.TripleGain

/-!
# Theorem 1, part 2: positivity of `∑ D_ij`, the strict gain `3 D > ∑ D_ij`, compactness
-/

open scoped BigOperators
open Filter Topology Set

namespace InfoTheory.PaperProofs.DmcReliabilityLimitDistance

open InfoTheory

attribute [local instance] Classical.propDecidable

variable {α β : Type*} [Fintype α] [Fintype β]

section Positive

variable (W : DMC α β) (hW : W.IsPositive)
include hW

lemma Phi_e12 (τ : α × α × α) (s : ℝ) : Phi W τ (e12 s) = Zs W τ.1 τ.2.1 s := by
  unfold Phi Zs; simp [e12]

lemma Phi_e13 (τ : α × α × α) (s : ℝ) : Phi W τ (e13 s) = Zs W τ.1 τ.2.2 s := by
  unfold Phi Zs; simp [e13]

lemma Phi_e23 (τ : α × α × α) (s : ℝ) : Phi W τ (e23 s) = Zs W τ.2.1 τ.2.2 s := by
  unfold Phi Zs; simp [e23]

lemma phiT_mid_nonneg [Nonempty β] (x x' : α) : 0 ≤ -Real.log (Zs W x x' (1 / 2)) := by
  have h1 := Zs_le_one W x x' (s := 1 / 2) (by norm_num) (by norm_num)
  have h0 := Zs_pos W hW x x' (1 / 2)
  have := Real.log_nonpos h0.le h1
  linarith

lemma phiT_mid_pos [Nonempty β] {x x' : α} (hne : W.trans x ≠ W.trans x') :
    0 < -Real.log (Zs W x x' (1 / 2)) := by
  have hlt : Zs W x x' (1 / 2) < 1 := by
    have := bhatt_lt_one W hW hne
    unfold Zs; convert this using 3; norm_num
  have h0 := Zs_pos W hW x x' (1 / 2)
  have := Real.log_neg h0 hlt
  linarith

lemma Dsum_pos [Nonempty β] {p : Tr W → ℝ} (hp : p ∈ stdSimplex ℝ (Tr W)) : 0 < Dsum W p := by
  obtain ⟨hp0, hp1⟩ := hp
  have he : ∀ τ : Tr W, p τ * (phiT W τ.1 (e12 (1 / 2)) + phiT W τ.1 (e13 (1 / 2)) +
      phiT W τ.1 (e23 (1 / 2))) ≥ 0 := by
    intro τ
    refine mul_nonneg (hp0 τ) ?_
    simp only [phiT, Phi_e12 W hW, Phi_e13 W hW, Phi_e23 W hW]
    have := phiT_mid_nonneg W hW τ.1.1 τ.1.2.1
    have := phiT_mid_nonneg W hW τ.1.1 τ.1.2.2
    have := phiT_mid_nonneg W hW τ.1.2.1 τ.1.2.2
    linarith
  obtain ⟨τ0, hτ0⟩ : ∃ τ, 0 < p τ := by
    by_contra h; push Not at h
    have : ∑ τ, p τ ≤ 0 := Finset.sum_nonpos fun τ _ => h τ
    linarith
  have hpos0 : 0 < p τ0 * (phiT W τ0.1 (e12 (1 / 2)) + phiT W τ0.1 (e13 (1 / 2)) +
      phiT W τ0.1 (e23 (1 / 2))) := by
    refine mul_pos hτ0 ?_
    simp only [phiT, Phi_e12 W hW, Phi_e13 W hW, Phi_e23 W hW]
    have h1 := phiT_mid_nonneg W hW τ0.1.1 τ0.1.2.1
    have h2 := phiT_mid_nonneg W hW τ0.1.1 τ0.1.2.2
    have h3 := phiT_mid_nonneg W hW τ0.1.2.1 τ0.1.2.2
    have hnot := τ0.2
    unfold RowsEq at hnot
    by_cases h12 : W.trans τ0.1.1 = W.trans τ0.1.2.1
    · have h23 : W.trans τ0.1.2.1 ≠ W.trans τ0.1.2.2 := fun h => hnot ⟨h12, h⟩
      have := phiT_mid_pos W hW h23
      linarith
    · have := phiT_mid_pos W hW h12
      linarith
  have hsum : 0 < ∑ τ, p τ * (phiT W τ.1 (e12 (1 / 2)) + phiT W τ.1 (e13 (1 / 2)) +
      phiT W τ.1 (e23 (1 / 2))) :=
    lt_of_lt_of_le hpos0 (Finset.single_le_sum (fun τ _ => he τ) (Finset.mem_univ τ0))
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h12 := Fp_le_Dedge W hW (Or.inl rfl) p hhalf
  have h13 := Fp_le_Dedge W hW (Or.inr (Or.inl rfl)) p hhalf
  have h23 := Fp_le_Dedge W hW (Or.inr (Or.inr rfl)) p hhalf
  unfold Dsum
  have : ∑ τ, p τ * (phiT W τ.1 (e12 (1 / 2)) + phiT W τ.1 (e13 (1 / 2)) +
      phiT W τ.1 (e23 (1 / 2))) = Fp W p (e12 (1 / 2)) + Fp W p (e13 (1 / 2)) +
      Fp W p (e23 (1 / 2)) := by
    unfold Fp; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun τ _ => by ring
  linarith

/-- Rows proportional ⇒ equal. -/
lemma rows_eq_of_log_diff_const [Nonempty β] {x x' : α}
    (h : ∀ b b', Real.log (W.trans x b) - Real.log (W.trans x' b) =
      Real.log (W.trans x b') - Real.log (W.trans x' b')) : W.trans x = W.trans x' := by
  obtain ⟨b0⟩ := ‹Nonempty β›
  set K := Real.log (W.trans x b0) - Real.log (W.trans x' b0)
  have hprop : ∀ b, W.trans x b = Real.exp K * W.trans x' b := by
    intro b
    have hb := h b b0
    rw [← Real.exp_log (hW x b), ← Real.exp_log (hW x' b), ← Real.exp_add]
    congr 1; linarith
  have hK : Real.exp K = 1 := by
    have := W.sum_one x
    simp_rw [hprop] at this
    rw [← Finset.mul_sum, W.sum_one, mul_one] at this
    exact this
  funext b; rw [hprop b, hK, one_mul]

/-- Concavity at the barycenter with its equality case. -/
lemma phiT_bary [Nonempty β] (τ : α × α × α) (u₁ u₂ u₃ : Fin 3 → ℝ) :
    let ub : Fin 3 → ℝ := fun i => (u₁ i + u₂ i + u₃ i) / 3
    (phiT W τ u₁ + phiT W τ u₂ + phiT W τ u₃) / 3 ≤ phiT W τ ub ∧
      ((phiT W τ ub ≤ (phiT W τ u₁ + phiT W τ u₂ + phiT W τ u₃) / 3) →
        ∀ b, (W.trans τ.1 b ^ u₁ 0 * W.trans τ.2.1 b ^ u₁ 1 * W.trans τ.2.2 b ^ u₁ 2) /
            Phi W τ u₁ = (W.trans τ.1 b ^ u₃ 0 * W.trans τ.2.1 b ^ u₃ 1 *
              W.trans τ.2.2 b ^ u₃ 2) / Phi W τ u₃ ∧
          (W.trans τ.1 b ^ u₂ 0 * W.trans τ.2.1 b ^ u₂ 1 * W.trans τ.2.2 b ^ u₂ 2) /
            Phi W τ u₂ = (W.trans τ.1 b ^ u₃ 0 * W.trans τ.2.1 b ^ u₃ 1 *
              W.trans τ.2.2 b ^ u₃ 2) / Phi W τ u₃) := by
  intro ub
  set V : (Fin 3 → ℝ) → β → ℝ := fun u b =>
    W.trans τ.1 b ^ u 0 * W.trans τ.2.1 b ^ u 1 * W.trans τ.2.2 b ^ u 2 with hV
  have hVpos : ∀ u b, 0 < V u b := fun u b => by
    simp only [hV]; have := hW τ.1 b; have := hW τ.2.1 b; have := hW τ.2.2 b; positivity
  set S₁ := Phi W τ u₁; set S₂ := Phi W τ u₂; set S₃ := Phi W τ u₃
  have hS₁ := Phi_pos W hW τ u₁; have hS₂ := Phi_pos W hW τ u₂; have hS₃ := Phi_pos W hW τ u₃
  have hPhiV : ∀ u, Phi W τ u = ∑ b, V u b := fun u => rfl
  set X : Fin 3 → β → ℝ := ![fun b => V u₁ b / S₁, fun b => V u₂ b / S₂, fun b => V u₃ b / S₃]
    with hX
  have hXnn : ∀ b i, 0 ≤ X i b := by
    intro b i
    fin_cases i
    · show 0 ≤ V u₁ b / S₁; exact div_nonneg (hVpos _ _).le hS₁.le
    · show 0 ≤ V u₂ b / S₂; exact div_nonneg (hVpos _ _).le hS₂.le
    · show 0 ≤ V u₃ b / S₃; exact div_nonneg (hVpos _ _).le hS₃.le
  -- factorization of the barycentric term
  have hVb : ∀ b, V ub b = (S₁ * S₂ * S₃) ^ (1 / 3 : ℝ) *
      ∏ i : Fin 3, X i b ^ (1 / 3 : ℝ) := by
    intro b
    have hc : ∀ (c : ℝ), 0 < c → ∀ a₁ a₂ a₃ : ℝ, c ^ ((a₁ + a₂ + a₃) / 3) =
        (c ^ a₁) ^ (1 / 3 : ℝ) * (c ^ a₂) ^ (1 / 3 : ℝ) * (c ^ a₃) ^ (1 / 3 : ℝ) := by
      intro c hc a₁ a₂ a₃
      rw [← Real.rpow_mul hc.le, ← Real.rpow_mul hc.le, ← Real.rpow_mul hc.le,
        ← Real.rpow_add hc, ← Real.rpow_add hc]
      ring_nf
    rw [Fin.prod_univ_three]
    simp only [hX, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [Real.div_rpow (hVpos _ _).le hS₁.le, Real.div_rpow (hVpos _ _).le hS₂.le,
      Real.div_rpow (hVpos _ _).le hS₃.le, Real.mul_rpow (by positivity) hS₃.le,
      Real.mul_rpow hS₁.le hS₂.le]
    have h1 : (S₁ ^ (1 / 3 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hS₁ _).ne'
    have h2 : (S₂ ^ (1 / 3 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hS₂ _).ne'
    have h3 : (S₃ ^ (1 / 3 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hS₃ _).ne'
    field_simp
    simp only [hV, ub]
    rw [hc _ (hW τ.1 b), hc _ (hW τ.2.1 b), hc _ (hW τ.2.2 b),
      Real.mul_rpow (by have := hW τ.1 b; have := hW τ.2.1 b; positivity)
        (Real.rpow_nonneg (W.nonneg _ _) _),
      Real.mul_rpow (by have := hW τ.1 b; positivity) (Real.rpow_nonneg (W.nonneg _ _) _),
      Real.mul_rpow (by have := hW τ.1 b; have := hW τ.2.1 b; positivity)
        (Real.rpow_nonneg (W.nonneg _ _) _),
      Real.mul_rpow (by have := hW τ.1 b; positivity) (Real.rpow_nonneg (W.nonneg _ _) _),
      Real.mul_rpow (by have := hW τ.1 b; have := hW τ.2.1 b; positivity)
        (Real.rpow_nonneg (W.nonneg _ _) _),
      Real.mul_rpow (by have := hW τ.1 b; positivity) (Real.rpow_nonneg (W.nonneg _ _) _)]
    ring
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin 3)), (0 : ℝ) < (fun _ => (1 / 3 : ℝ)) i :=
    fun _ _ => by norm_num
  have hw1 : ∑ i : Fin 3, (fun _ => (1 / 3 : ℝ)) i = 1 := by simp
  have hamgm : ∀ b, ∏ i : Fin 3, X i b ^ (1 / 3 : ℝ) ≤ ∑ i : Fin 3, (1 / 3 : ℝ) * X i b :=
    fun b => Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => (1 / 3 : ℝ))
      (fun i => X i b) (fun i _ => (hw i (Finset.mem_univ i)).le) hw1
      (fun i _ => hXnn b i)
  have hXsum : ∑ b, ∑ i : Fin 3, (1 / 3 : ℝ) * X i b = 1 := by
    rw [Finset.sum_comm]
    simp only [Fin.sum_univ_three, hX, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ← Finset.mul_sum,
      ← Finset.sum_div, ← hPhiV]
    rw [show Phi W τ u₁ = S₁ from rfl, show Phi W τ u₂ = S₂ from rfl,
      show Phi W τ u₃ = S₃ from rfl, div_self hS₁.ne', div_self hS₂.ne', div_self hS₃.ne']
    norm_num
  have hlog3 : (phiT W τ u₁ + phiT W τ u₂ + phiT W τ u₃) / 3 =
      -Real.log ((S₁ * S₂ * S₃) ^ (1 / 3 : ℝ)) := by
    unfold phiT
    rw [Real.log_rpow (by positivity), Real.log_mul (by positivity) hS₃.ne',
      Real.log_mul hS₁.ne' hS₂.ne']
    ring
  have hPhiub : Phi W τ ub = (S₁ * S₂ * S₃) ^ (1 / 3 : ℝ) *
      ∑ b, ∏ i : Fin 3, X i b ^ (1 / 3 : ℝ) := by
    rw [hPhiV, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => hVb b
  have hG : 0 < (S₁ * S₂ * S₃) ^ (1 / 3 : ℝ) := by positivity
  have hPhiub_pos := Phi_pos W hW τ ub
  constructor
  · rw [hlog3]
    unfold phiT
    apply neg_le_neg
    apply Real.log_le_log hPhiub_pos
    rw [hPhiub]
    calc (S₁ * S₂ * S₃) ^ (1 / 3 : ℝ) * ∑ b, ∏ i : Fin 3, X i b ^ (1 / 3 : ℝ)
        ≤ (S₁ * S₂ * S₃) ^ (1 / 3 : ℝ) * ∑ b, ∑ i : Fin 3, (1 / 3 : ℝ) * X i b :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => hamgm b) hG.le
      _ = _ := by rw [hXsum, mul_one]
  · intro hle b
    by_contra hneq
    have hstrict : ∏ i : Fin 3, X i b ^ (1 / 3 : ℝ) < ∑ i : Fin 3, (1 / 3 : ℝ) * X i b := by
      rw [Real.geom_mean_lt_arith_mean_weighted_iff_of_pos Finset.univ (fun _ => (1 / 3 : ℝ))
        (fun i => X i b) hw hw1 (fun i _ => hXnn b i)]
      by_contra hall
      push Not at hall
      apply hneq
      have e02 := hall 0 (Finset.mem_univ _) 2 (Finset.mem_univ _)
      have e12' := hall 1 (Finset.mem_univ _) 2 (Finset.mem_univ _)
      simp only [hX, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at e02 e12'
      exact ⟨e02, e12'⟩
    have hlt : Phi W τ ub < (S₁ * S₂ * S₃) ^ (1 / 3 : ℝ) := by
      rw [hPhiub]
      calc (S₁ * S₂ * S₃) ^ (1 / 3 : ℝ) * ∑ b, ∏ i : Fin 3, X i b ^ (1 / 3 : ℝ)
          < (S₁ * S₂ * S₃) ^ (1 / 3 : ℝ) * ∑ b, ∑ i : Fin 3, (1 / 3 : ℝ) * X i b := by
            apply mul_lt_mul_of_pos_left _ hG
            exact Finset.sum_lt_sum (fun b _ => hamgm b) ⟨b, Finset.mem_univ _, hstrict⟩
        _ = _ := by rw [hXsum, mul_one]
    rw [hlog3] at hle
    unfold phiT at hle
    have := Real.log_lt_log hPhiub_pos hlt
    linarith

/-- **Strict gain**: `∑ D_ij(p) < 3 D(p)` on the simplex. -/
lemma Dsum_lt [Nonempty β] {p : Tr W → ℝ} (hp : p ∈ stdSimplex ℝ (Tr W)) :
    Dsum W p < 3 * Dmax W p := by
  have hpos := Dsum_pos W hW hp
  have h12 := Dedge_le_Dmax W hW (Or.inl rfl) p
  have h13 := Dedge_le_Dmax W hW (Or.inr (Or.inl rfl)) p
  have h23 := Dedge_le_Dmax W hW (Or.inr (Or.inr rfl)) p
  by_contra hge
  push Not at hge
  unfold Dsum at hge hpos
  have hD : 0 < Dmax W p := by linarith
  have e12' : Dedge W e12 p = Dmax W p := by linarith
  have e13' : Dedge W e13 p = Dmax W p := by linarith
  have e23' : Dedge W e23 p = Dmax W p := by linarith
  obtain ⟨s, hs, hsD⟩ := exists_Dedge W hW (Or.inl rfl) p
  obtain ⟨t, ht, htD⟩ := exists_Dedge W hW (Or.inr (Or.inl rfl)) p
  obtain ⟨r, hr, hrD⟩ := exists_Dedge W hW (Or.inr (Or.inr rfl)) p
  have hint : ∀ {e : ℝ → Fin 3 → ℝ}, (e = e12 ∨ e = e13 ∨ e = e23) → ∀ {x : ℝ},
      x ∈ Icc (0 : ℝ) 1 → Fp W p (e x) = Dmax W p → x ∈ Ioo (0 : ℝ) 1 := by
    intro e he x hx hxD
    obtain ⟨h0, h1⟩ := Fp_e_zero W hW he p
    refine ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩
    · rintro rfl; rw [h0] at hxD; linarith
    · rintro rfl; rw [h1] at hxD; linarith
  have hs' := hint (Or.inl rfl) hs (hsD.trans e12')
  have ht' := hint (Or.inr (Or.inl rfl)) ht (htD.trans e13')
  have hr' := hint (Or.inr (Or.inr rfl)) hr (hrD.trans e23')
  set ub : Fin 3 → ℝ := fun i => (e12 s i + e13 t i + e23 r i) / 3 with hub
  have hub_mem : ub ∈ stdSimplex ℝ (Fin 3) := by
    have m1 := e_mem (Or.inl rfl) hs; have m2 := e_mem (Or.inr (Or.inl rfl)) ht
    have m3 := e_mem (Or.inr (Or.inr rfl)) hr
    refine ⟨fun i => ?_, ?_⟩
    · have := m1.1 i; have := m2.1 i; have := m3.1 i; simp only [hub]; positivity
    · simp only [hub, ← Finset.sum_div, Finset.sum_add_distrib, m1.2, m2.2, m3.2]; norm_num
  have hFub := Fp_le_Dmax W hW p hub_mem
  -- termwise concavity
  have hterm : ∀ τ : Tr W, p τ * ((phiT W τ.1 (e12 s) + phiT W τ.1 (e13 t) +
      phiT W τ.1 (e23 r)) / 3) ≤ p τ * phiT W τ.1 ub := fun τ =>
    mul_le_mul_of_nonneg_left (phiT_bary W hW τ.1 (e12 s) (e13 t) (e23 r)).1 (hp.1 τ)
  have hsumterm : ∑ τ : Tr W, p τ * ((phiT W τ.1 (e12 s) + phiT W τ.1 (e13 t) +
      phiT W τ.1 (e23 r)) / 3) = Dmax W p := by
    have : ∑ τ : Tr W, p τ * ((phiT W τ.1 (e12 s) + phiT W τ.1 (e13 t) +
        phiT W τ.1 (e23 r)) / 3) = (Fp W p (e12 s) + Fp W p (e13 t) + Fp W p (e23 r)) / 3 := by
      unfold Fp; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun τ _ => by ring
    rw [this, hsD, htD, hrD, e12', e13', e23']; ring
  have hzero : ∀ τ : Tr W, p τ * phiT W τ.1 ub - p τ * ((phiT W τ.1 (e12 s) +
      phiT W τ.1 (e13 t) + phiT W τ.1 (e23 r)) / 3) = 0 := by
    have hnn : ∀ τ ∈ (Finset.univ : Finset (Tr W)), 0 ≤ p τ * phiT W τ.1 ub - p τ *
        ((phiT W τ.1 (e12 s) + phiT W τ.1 (e13 t) + phiT W τ.1 (e23 r)) / 3) :=
      fun τ _ => sub_nonneg.mpr (hterm τ)
    have hs0 : ∑ τ : Tr W, (p τ * phiT W τ.1 ub - p τ * ((phiT W τ.1 (e12 s) +
        phiT W τ.1 (e13 t) + phiT W τ.1 (e23 r)) / 3)) = 0 := by
      rw [Finset.sum_sub_distrib, hsumterm]
      have : ∑ τ : Tr W, p τ * phiT W τ.1 ub = Fp W p ub := rfl
      have hge : Dmax W p ≤ Fp W p ub := by
        rw [← hsumterm, this.symm]; exact Finset.sum_le_sum fun τ _ => hterm τ
      linarith
    intro τ
    exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hs0 τ (Finset.mem_univ _)
  obtain ⟨τ0, hτ0⟩ : ∃ τ, 0 < p τ := by
    by_contra h; push Not at h
    have : ∑ τ, p τ ≤ 0 := Finset.sum_nonpos fun τ _ => h τ
    linarith [hp.2]
  have heq : phiT W τ0.1 ub ≤ (phiT W τ0.1 (e12 s) + phiT W τ0.1 (e13 t) +
      phiT W τ0.1 (e23 r)) / 3 := by
    have := hzero τ0
    have h' : p τ0 * (phiT W τ0.1 ub - (phiT W τ0.1 (e12 s) + phiT W τ0.1 (e13 t) +
        phiT W τ0.1 (e23 r)) / 3) = 0 := by linarith
    rcases mul_eq_zero.mp h' with h | h
    · linarith
    · linarith
  have hX := (phiT_bary W hW τ0.1 (e12 s) (e13 t) (e23 r)).2 heq
  -- log-linear relations
  set τ := τ0.1
  set ℓ₁ : β → ℝ := fun b => Real.log (W.trans τ.1 b)
  set ℓ₂ : β → ℝ := fun b => Real.log (W.trans τ.2.1 b)
  set ℓ₃ : β → ℝ := fun b => Real.log (W.trans τ.2.2 b)
  have hlogV : ∀ (u : Fin 3 → ℝ) b, Real.log (W.trans τ.1 b ^ u 0 * W.trans τ.2.1 b ^ u 1 *
      W.trans τ.2.2 b ^ u 2) = u 0 * ℓ₁ b + u 1 * ℓ₂ b + u 2 * ℓ₃ b := by
    intro u b
    have := hW τ.1 b; have := hW τ.2.1 b; have := hW τ.2.2 b
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
      (by positivity), Real.log_rpow (hW _ _), Real.log_rpow (hW _ _), Real.log_rpow (hW _ _)]
  have hrel : ∀ (u u' : Fin 3 → ℝ), (∀ b, (W.trans τ.1 b ^ u 0 * W.trans τ.2.1 b ^ u 1 *
      W.trans τ.2.2 b ^ u 2) / Phi W τ u = (W.trans τ.1 b ^ u' 0 * W.trans τ.2.1 b ^ u' 1 *
        W.trans τ.2.2 b ^ u' 2) / Phi W τ u') →
      ∀ b, (u 0 * ℓ₁ b + u 1 * ℓ₂ b + u 2 * ℓ₃ b) - (u' 0 * ℓ₁ b + u' 1 * ℓ₂ b + u' 2 * ℓ₃ b) =
        Real.log (Phi W τ u) - Real.log (Phi W τ u') := by
    intro u u' h b
    have hb := congrArg Real.log (h b)
    have := hW τ.1 b; have := hW τ.2.1 b; have := hW τ.2.2 b
    have hP := Phi_pos W hW τ u; have hP' := Phi_pos W hW τ u'
    rw [Real.log_div (by positivity) hP.ne', Real.log_div (by positivity) hP'.ne',
      hlogV, hlogV] at hb
    linarith
  have r1 := hrel _ _ (fun b => (hX b).1)
  have r2 := hrel _ _ (fun b => (hX b).2)
  simp only [e12, e13, e23, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at r1 r2
  have hdet : 0 < s * r * (1 - t) + t * (1 - s) * (1 - r) := by
    have := hs'.1; have := hs'.2; have := ht'.1; have := ht'.2; have := hr'.1; have := hr'.2
    have h1 : 0 < s * r * (1 - t) := by apply mul_pos; apply mul_pos <;> linarith; linarith
    have h2 : 0 < t * (1 - s) * (1 - r) := by apply mul_pos; apply mul_pos <;> linarith; linarith
    linarith
  have hconst : ∀ b b', (ℓ₁ b - ℓ₃ b = ℓ₁ b' - ℓ₃ b') ∧ (ℓ₂ b - ℓ₃ b = ℓ₂ b' - ℓ₃ b') := by
    intro b b'
    have a1 := r1 b; have a2 := r1 b'; have c1 := r2 b; have c2 := r2 b'
    set X := (ℓ₁ b - ℓ₃ b) - (ℓ₁ b' - ℓ₃ b')
    set Y := (ℓ₂ b - ℓ₃ b) - (ℓ₂ b' - ℓ₃ b')
    have eq1 : s * X + (1 - s - r) * Y = 0 := by simp only [X, Y]; linarith
    have eq2 : t * X - r * Y = 0 := by simp only [X, Y]; linarith
    have hX0 : X * (s * r * (1 - t) + t * (1 - s) * (1 - r)) = 0 := by
      have : X * (s * r * (1 - t) + t * (1 - s) * (1 - r)) =
          r * (s * X + (1 - s - r) * Y) + (1 - s - r) * (t * X - r * Y) := by ring
      rw [this, eq1, eq2]; ring
    have hX : X = 0 := by
      rcases mul_eq_zero.mp hX0 with h | h
      · exact h
      · linarith
    have hY : Y = 0 := by
      have : r * Y = 0 := by rw [hX] at eq2; linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith [hr'.1]
      · exact h
    constructor <;> linarith
  have h13 : W.trans τ.1 = W.trans τ.2.2 :=
    rows_eq_of_log_diff_const W hW (fun b b' => (hconst b b').1)
  have h23 : W.trans τ.2.1 = W.trans τ.2.2 :=
    rows_eq_of_log_diff_const W hW (fun b b' => (hconst b b').2)
  exact τ0.2 ⟨h13.trans h23.symm, h23⟩

/-- Compactness: a uniform constant `a₀ > 1/3` with `a₀ ∑ D_ij(p) ≤ D(p)` on the simplex. -/
lemma exists_uniform_ratio [Nonempty β] (hne : ∃ x x' : α, W.trans x ≠ W.trans x') :
    ∃ a₀ : ℝ, 1 / 3 < a₀ ∧ ∀ p ∈ stdSimplex ℝ (Tr W), a₀ * Dsum W p ≤ Dmax W p := by
  obtain ⟨x, x', hxx'⟩ := hne
  have hτ : ¬ RowsEq W (x, x', x') := fun h => hxx' h.1
  let τ0 : Tr W := ⟨(x, x', x'), hτ⟩
  have hSne : (stdSimplex ℝ (Tr W)).Nonempty :=
    ⟨fun τ => if τ = τ0 then 1 else 0, fun τ => by dsimp only; split_ifs <;> norm_num, by simp⟩
  have hcont : ContinuousOn (fun p => Dmax W p / Dsum W p) (stdSimplex ℝ (Tr W)) := by
    refine (continuous_Dmax W hW).continuousOn.div ?_ fun p hp => (Dsum_pos W hW hp).ne'
    unfold Dsum
    exact (((continuous_Dedge W hW (Or.inl rfl)).add (continuous_Dedge W hW
      (Or.inr (Or.inl rfl)))).add (continuous_Dedge W hW (Or.inr (Or.inr rfl)))).continuousOn
  obtain ⟨p0, hp0, hmin⟩ := (isCompact_stdSimplex ℝ (Tr W)).exists_isMinOn hSne hcont
  refine ⟨Dmax W p0 / Dsum W p0, ?_, fun p hp => ?_⟩
  · have h1 := Dsum_lt W hW hp0
    have h2 := Dsum_pos W hW hp0
    rw [lt_div_iff₀ h2]; linarith
  · have h := hmin hp
    simp only [Set.mem_setOf_eq] at h
    have h2 := Dsum_pos W hW hp
    rwa [le_div_iff₀ h2] at h

end Positive

end InfoTheory.PaperProofs.DmcReliabilityLimitDistance
