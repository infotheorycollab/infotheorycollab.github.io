import InfoTheory.PaperProofs.DmcReliabilityLimitDistanceSupport.TripleGainStrict

/-!
# Theorem 1 (uniform triple-overlap strict gain): the codeword statement
-/

open scoped BigOperators
open Filter Topology Set

namespace InfoTheory.PaperProofs.DmcReliabilityLimitDistance

open InfoTheory

attribute [local instance] Classical.propDecidable

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Letter triple at coordinate `h`. -/
def tripleAt {n : ℕ} (x₁ x₂ x₃ : Fin n → α) (h : Fin n) : α × α × α := (x₁ h, x₂ h, x₃ h)

section Positive

variable (W : DMC α β) (hW : W.IsPositive)
include hW

lemma overlap3_le_prod [Nonempty β] {n : ℕ} (x₁ x₂ x₃ : Fin n → α) {u : Fin 3 → ℝ}
    (hu : u ∈ stdSimplex ℝ (Fin 3)) :
    overlap3 W x₁ x₂ x₃ ≤ ∏ h, Phi W (tripleAt x₁ x₂ x₃ h) u := by
  unfold overlap3 Phi
  rw [Fintype.prod_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have hu0 := hu.1 0; have hu1 := hu.1 1; have hu2 := hu.1 2
  have hus : u 0 + u 1 + u 2 = 1 := by have := hu.2; simpa [Fin.sum_univ_three] using this
  set m := min (min (law W x₁ y) (law W x₂ y)) (law W x₃ y) with hmdef
  have hm : 0 < m := lt_min (lt_min (law_pos W hW _ _) (law_pos W hW _ _)) (law_pos W hW _ _)
  have hm' : m = m ^ u 0 * m ^ u 1 * m ^ u 2 := by
    rw [← Real.rpow_add hm, ← Real.rpow_add hm, hus, Real.rpow_one]
  calc m = m ^ u 0 * m ^ u 1 * m ^ u 2 := hm'
    _ ≤ law W x₁ y ^ u 0 * law W x₂ y ^ u 1 * law W x₃ y ^ u 2 := by
        have h1 : m ≤ law W x₁ y := by
          rw [hmdef]; exact (min_le_left _ _).trans (min_le_left _ _)
        have h2 : m ≤ law W x₂ y := by
          rw [hmdef]; exact (min_le_left _ _).trans (min_le_right _ _)
        have h3 : m ≤ law W x₃ y := by rw [hmdef]; exact min_le_right _ _
        have e1 := Real.rpow_le_rpow hm.le h1 hu0
        have e2 := Real.rpow_le_rpow hm.le h2 hu1
        have e3 := Real.rpow_le_rpow hm.le h3 hu2
        have p1 : 0 ≤ m ^ u 0 := Real.rpow_nonneg hm.le _
        have p2 : 0 ≤ m ^ u 1 := Real.rpow_nonneg hm.le _
        have p3 : 0 ≤ m ^ u 2 := Real.rpow_nonneg hm.le _
        exact mul_le_mul (mul_le_mul e1 e2 p2 (p1.trans e1)) e3 p3
          (mul_nonneg (p1.trans e1) (p2.trans e2))
    _ = ∏ h, W.trans (tripleAt x₁ x₂ x₃ h).1 (y h) ^ u 0 *
          W.trans (tripleAt x₁ x₂ x₃ h).2.1 (y h) ^ u 1 *
          W.trans (tripleAt x₁ x₂ x₃ h).2.2 (y h) ^ u 2 := by
        simp only [law, DMC.power, tripleAt]
        rw [← Real.finsetProd_rpow _ _ (fun h _ => W.nonneg _ _),
          ← Real.finsetProd_rpow _ _ (fun h _ => W.nonneg _ _),
          ← Real.finsetProd_rpow _ _ (fun h _ => W.nonneg _ _),
          ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]

lemma Phi_rowsEq {τ : α × α × α} (hτ : RowsEq W τ) {u : Fin 3 → ℝ}
    (hu : u ∈ stdSimplex ℝ (Fin 3)) : Phi W τ u = 1 := by
  have hus : u 0 + u 1 + u 2 = 1 := by have := hu.2; simpa [Fin.sum_univ_three] using this
  unfold Phi
  rw [← hτ.2, ← hτ.1]
  have : ∀ b, W.trans τ.1 b ^ u 0 * W.trans τ.1 b ^ u 1 * W.trans τ.1 b ^ u 2 = W.trans τ.1 b := by
    intro b; rw [← Real.rpow_add (hW _ _), ← Real.rpow_add (hW _ _), hus, Real.rpow_one]
  simp_rw [this, W.sum_one]

/-- Grouping coordinates by letter triple. -/
lemma prod_Phi_eq [Nonempty β] {n : ℕ} (x₁ x₂ x₃ : Fin n → α) {u : Fin 3 → ℝ}
    (hu : u ∈ stdSimplex ℝ (Fin 3)) :
    ∏ h, Phi W (tripleAt x₁ x₂ x₃ h) u = Real.exp (-∑ τ : Tr W,
      ((Finset.univ.filter (fun h => tripleAt x₁ x₂ x₃ h = τ.1)).card : ℝ) * phiT W τ.1 u) := by
  rw [prod_comp_count (tripleAt x₁ x₂ x₃) (fun τ => Phi W τ u),
    ← Fintype.prod_subtype_mul_prod_subtype (fun τ => RowsEq W τ)]
  have h1 : ∏ τ : {τ // RowsEq W τ}, Phi W τ.1 u ^
      (Finset.univ.filter (fun h => tripleAt x₁ x₂ x₃ h = τ.1)).card = 1 :=
    Finset.prod_eq_one fun τ _ => by rw [Phi_rowsEq W hW τ.2 hu, one_pow]
  rw [h1, one_mul, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun τ _ => ?_
  unfold phiT
  rw [mul_neg, neg_neg, mul_comm, Real.exp_mul, Real.exp_log (Phi_pos W hW _ _), Real.rpow_natCast]

lemma chernoffFun_e {n : ℕ} (x₁ x₂ x₃ : Fin n → α) (s : ℝ) :
    chernoffFun W x₁ x₂ s = ∏ h, Phi W (tripleAt x₁ x₂ x₃ h) (e12 s) ∧
    chernoffFun W x₁ x₃ s = ∏ h, Phi W (tripleAt x₁ x₂ x₃ h) (e13 s) ∧
    chernoffFun W x₂ x₃ s = ∏ h, Phi W (tripleAt x₁ x₂ x₃ h) (e23 s) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [chernoffFun_eq_prod] <;>
    refine Finset.prod_congr rfl fun h _ => ?_
  · rw [Phi_e12 W hW]; rfl
  · rw [Phi_e13 W hW]; rfl
  · rw [Phi_e23 W hW]; rfl

/-- **Theorem 1** (uniform triple-overlap strict gain). For a strictly positive DMC with two
distinct rows there is `a ∈ (1/3, 1/2]` with
`∑_{y^n} min(P_{x₁}, P_{x₂}, P_{x₃}) ≤ (w(x₁,x₂) w(x₁,x₃) w(x₂,x₃))^a` for all `n` and words. -/
theorem triple_gain [Nonempty α] [Nonempty β] (hne : ∃ x x' : α, W.trans x ≠ W.trans x') :
    ∃ a : ℝ, 1 / 3 < a ∧ a ≤ 1 / 2 ∧ ∀ (n : ℕ) (x₁ x₂ x₃ : Fin n → α),
      overlap3 W x₁ x₂ x₃ ≤
        (chernoffCoeff W x₁ x₂ * chernoffCoeff W x₁ x₃ * chernoffCoeff W x₂ x₃) ^ a := by
  obtain ⟨a₀, ha₀, hratio⟩ := exists_uniform_ratio W hW hne
  refine ⟨min (1 / 2) a₀, lt_min (by norm_num) ha₀, min_le_left _ _, fun n x₁ x₂ x₃ => ?_⟩
  set a := min (1 / 2 : ℝ) a₀
  set c : Tr W → ℝ := fun τ =>
    ((Finset.univ.filter (fun h => tripleAt x₁ x₂ x₃ h = τ.1)).card : ℝ) with hc
  have hc0 : ∀ τ, 0 ≤ c τ := fun τ => Nat.cast_nonneg _
  set L := ∑ τ, c τ with hL
  have hG : ∀ u ∈ stdSimplex ℝ (Fin 3),
      ∏ h, Phi W (tripleAt x₁ x₂ x₃ h) u = Real.exp (-∑ τ : Tr W, c τ * phiT W τ.1 u) :=
    fun u hu => prod_Phi_eq W hW x₁ x₂ x₃ hu
  have hIcc0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  rcases (Finset.sum_nonneg fun τ _ => hc0 τ : 0 ≤ L).eq_or_lt with hL0 | hLpos
  · -- no non-constant coordinates
    have hcz : ∀ τ, c τ = 0 := fun τ =>
      (Finset.sum_eq_zero_iff_of_nonneg fun τ _ => hc0 τ).mp hL0.symm τ (Finset.mem_univ _)
    have hGz : ∀ u ∈ stdSimplex ℝ (Fin 3), ∏ h, Phi W (tripleAt x₁ x₂ x₃ h) u = 1 := by
      intro u hu; rw [hG u hu]; simp [hcz]
    have hw1 : ∀ {e : ℝ → Fin 3 → ℝ} (he : e = e12 ∨ e = e13 ∨ e = e23) {y₁ y₂ : Fin n → α},
        (∀ s, chernoffFun W y₁ y₂ s = ∏ h, Phi W (tripleAt x₁ x₂ x₃ h) (e s)) →
        chernoffCoeff W y₁ y₂ = 1 := by
      intro e he y₁ y₂ hy
      have hconst : ∀ s ∈ Icc (0 : ℝ) 1, chernoffFun W y₁ y₂ s = 1 := fun s hs => by
        rw [hy s, hGz _ (e_mem he hs)]
      rw [chernoffCoeff_eq_of_isMinOn W y₁ y₂ hIcc0 (fun s hs => by
        simp only [Set.mem_setOf_eq]; rw [hconst s hs, hconst 0 hIcc0])]
      exact hconst 0 hIcc0
    have e := chernoffFun_e W hW x₁ x₂ x₃
    rw [hw1 (Or.inl rfl) (fun s => (e s).1), hw1 (Or.inr (Or.inl rfl)) (fun s => (e s).2.1),
      hw1 (Or.inr (Or.inr rfl)) (fun s => (e s).2.2)]
    simp only [mul_one, Real.one_rpow]
    have := overlap3_le_prod W hW x₁ x₂ x₃ (e_mem (Or.inl rfl) hIcc0)
    rwa [hGz _ (e_mem (Or.inl rfl) hIcc0)] at this
  · -- empirical distribution of non-constant triples
    set p : Tr W → ℝ := fun τ => c τ / L with hp
    have hpS : p ∈ stdSimplex ℝ (Tr W) :=
      ⟨fun τ => div_nonneg (hc0 τ) hLpos.le, by rw [← Finset.sum_div, ← hL, div_self hLpos.ne']⟩
    have hGF : ∀ u, ∑ τ : Tr W, c τ * phiT W τ.1 u = L * Fp W p u := by
      intro u; unfold Fp; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun τ _ => by
        simp only [hp]
        rw [← mul_assoc, mul_div_assoc', mul_comm L (c τ), mul_div_assoc, div_self hLpos.ne',
          mul_one]
    -- overlap bound through the maximizer
    obtain ⟨u, hu, huD⟩ := exists_Dmax W hW p
    have hov : overlap3 W x₁ x₂ x₃ ≤ Real.exp (-(L * Dmax W p)) := by
      have := overlap3_le_prod W hW x₁ x₂ x₃ hu
      rwa [hG u hu, hGF, huD] at this
    -- Chernoff coefficients through the edge maximizers
    have hwe : ∀ {e : ℝ → Fin 3 → ℝ} (he : e = e12 ∨ e = e13 ∨ e = e23) {y₁ y₂ : Fin n → α},
        (∀ s, chernoffFun W y₁ y₂ s = ∏ h, Phi W (tripleAt x₁ x₂ x₃ h) (e s)) →
        chernoffCoeff W y₁ y₂ = Real.exp (-(L * Dedge W e p)) := by
      intro e he y₁ y₂ hy
      obtain ⟨s, hs, hsD⟩ := exists_Dedge W hW he p
      have hval : ∀ s' ∈ Icc (0 : ℝ) 1, chernoffFun W y₁ y₂ s' = Real.exp (-(L * Fp W p (e s'))) :=
        fun s' hs' => by rw [hy s', hG _ (e_mem he hs'), hGF]
      rw [chernoffCoeff_eq_of_isMinOn W y₁ y₂ hs (fun s' hs' => by
        simp only [Set.mem_setOf_eq]
        rw [hval s hs, hval s' hs']
        apply Real.exp_le_exp.mpr
        have := Fp_le_Dedge W hW he p hs'
        rw [← hsD] at this
        nlinarith), hval s hs, hsD]
    have e := chernoffFun_e W hW x₁ x₂ x₃
    rw [hwe (Or.inl rfl) (fun s => (e s).1), hwe (Or.inr (Or.inl rfl)) (fun s => (e s).2.1),
      hwe (Or.inr (Or.inr rfl)) (fun s => (e s).2.2), ← Real.exp_add, ← Real.exp_add,
      ← Real.exp_mul]
    refine hov.trans (Real.exp_le_exp.mpr ?_)
    have hDs := Dsum_pos W hW hpS
    have hr := hratio p hpS
    have haa : a ≤ a₀ := min_le_right _ _
    have h1 : a * Dsum W p ≤ Dmax W p := (mul_le_mul_of_nonneg_right haa hDs.le).trans hr
    unfold Dsum at h1
    nlinarith

end Positive

end InfoTheory.PaperProofs.DmcReliabilityLimitDistance
