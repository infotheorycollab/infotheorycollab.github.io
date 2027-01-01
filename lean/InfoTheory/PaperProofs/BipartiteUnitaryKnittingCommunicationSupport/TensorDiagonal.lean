import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.MixedLittlewood

/-! Tensor-product orthogonality and the amortized local rate. -/
open scoped Matrix ComplexOrder Topology
open Filter
namespace InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Nonempty α] [Nonempty β]

def ctrlProjector (i : α) : Matrix α α ℂ := Matrix.diagonal (fun j => if j = i then 1 else 0)

lemma ctrl_system : IsOrthogonalProjectors (ctrlProjector (α := α)) ∧
    ∀ i : α, ctrlProjector i ≠ 0 := by
  let P : α → Matrix α α ℂ := ctrlProjector
  have hp : IsOrthogonalProjectors P := by
    refine ⟨fun i => ?_, fun i j => ?_, ?_⟩
    · rw [Matrix.IsHermitian]
      ext a b
      by_cases h : a = b
      · subst b; by_cases k : a = i <;> simp [P,ctrlProjector,k]
      · simp [P,ctrlProjector, Matrix.conjTranspose_apply,h,Ne.symm h]
    · simp only [P,ctrlProjector, Matrix.diagonal_mul_diagonal]
      by_cases h : i = j
      · subst j; simp
      · rw [ite_eq_right h]
        ext a b
        simp [Matrix.diagonal_apply]; grind
    · ext a b; simp [P,ctrlProjector, Matrix.sum_apply, Matrix.diagonal_apply,Matrix.one_apply]
  have hn : ∀ i, P i ≠ 0 := by
    intro i h
    have he := congr_fun (congr_fun h i) i
    simp [P,ctrlProjector] at he
  exact ⟨hp,hn⟩

lemma indexed_hierarchy (hr : 2 ≤ Fintype.card α) (V : α → Matrix β β ℂ)
    (hv : ∀ i, IsUnitary (V i))
    (ho : ∀ i j, ((V i)ᴴ * V j).trace = if i = j then (Fintype.card β : ℂ) else 0) :
    let U := controlledUnitary ctrlProjector V
    let m := 2 * (Fintype.card α : ℝ) - 1
    L_e U = m ∧ gammaPPT U = m ∧ gammaSEP U = m ∧ gammaLOCC U = m ∧
      m ≤ gammaLO U ∧ Feasible (choiMat U) := by
  let e := (Fintype.equivFin α).symm
  let P : α → Matrix α α ℂ := ctrlProjector
  obtain ⟨hp,hn⟩ := ctrl_system (α := α)
  have hp' : IsOrthogonalProjectors (P ∘ e) := by
    refine ⟨fun i => hp.1 _,fun i j => ?_,?_⟩
    · simpa [P,e.injective.eq_iff] using hp.2.1 (e i) (e j)
    · exact (e.sum_comp P).trans hp.2.2
  have he : controlledUnitary (P ∘ e) (V ∘ e) = controlledUnitary P V :=
    e.sum_comp (fun i => kron (P i) (V i))
  have hh := thm_controlled_hierarchy hr (P ∘ e) (V ∘ e) hp' (fun _ => hn _)
    (fun _ => hv _) (fun i j => by simpa [e.injective.eq_iff] using ho (e i) (e j))
  dsimp only at hh ⊢
  rw [he] at hh
  have hf := exists_lo_decomp_of_controlled P V hp hv
  have hle : gammaLOCC (controlledUnitary P V) ≤ gammaLO (controlledUnitary P V) :=
    gammaOp_mono (fun _ => isSignedLO_imp_isSignedLOCC) hf
  exact ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,hh.2.2.2.1.symm.le.trans hle,hf⟩

lemma diag_indexed (u : α → β → ℂ) :
    diagUnitary u = controlledUnitary ctrlProjector (fun i => Matrix.diagonal (u i)) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp only [diagUnitary,controlledUnitary,ctrlProjector,Matrix.sum_apply,kron,Matrix.of_apply,
    Matrix.diagonal_apply,Prod.mk.injEq]
  by_cases h : i = j <;> by_cases k : x = y <;> simp [h,k,ite_mul]

def diagPower (u : α → β → ℂ) (n : ℕ) (i : Fin n → α) (x : Fin n → β) : ℂ :=
  ∏ k, u (i k) (x k)

lemma diag_power_orthogonal (u : α → β → ℂ)
    (ho : ∀ i j, (∑ x, star (u i x) * u j x) = if i = j then (Fintype.card β : ℂ) else 0)
    (n : ℕ) (i j : Fin n → α) :
    (∑ x, star (diagPower u n i x) * diagPower u n j x) =
      if i = j then (Fintype.card (Fin n → β) : ℂ) else 0 := by
  simp only [diagPower,star_prod,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun k x => star (u (i k) x) * u (j k) x)]
  simp_rw [ho]
  by_cases h : i = j
  · subst j; simp [Fintype.card_fun]
  · rw [ite_eq_right h]
    obtain ⟨k,hk⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk)

lemma diagonal_bounds (u : α → β → ℂ)
    (hu : ∀ i x, star (u i x) * u i x = 1)
    (ho : ∀ i j, (∑ x, star (u i x) * u j x) = if i = j then (Fintype.card β : ℂ) else 0) :
    2 * (Fintype.card α : ℝ) - 1 ≤ gammaLOCC (diagUnitary u) ∧
    gammaLOCC (diagUnitary u) ≤ gammaLO (diagUnitary u) := by
  let V := fun i => Matrix.diagonal (u i)
  have hv : ∀ i, IsUnitary (V i) := by
    intro i
    unfold IsUnitary V
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext a b; simp only [Matrix.diagonal_apply,Matrix.one_apply,Pi.star_apply,hu]
  have ht : ∀ i j, ((V i)ᴴ * V j).trace = if i = j then (Fintype.card β : ℂ) else 0 := by
    intro i j
    simp only [V, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal, Pi.star_apply]
    exact ho i j
  have hf := exists_lo_decomp_of_controlled ctrlProjector V ctrl_system.1 hv
  rw [diag_indexed]
  refine ⟨?_,gammaOp_mono (fun _ => isSignedLO_imp_isSignedLOCC) hf⟩
  by_cases hr : 2 ≤ Fintype.card α
  · exact (indexed_hierarchy hr V hv ht).2.2.2.1.symm.le
  have hU : IsUnitary (diagUnitary u) := by
    unfold IsUnitary diagUnitary
    rw [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
    ext a b; simp only [Matrix.diagonal_apply,Matrix.one_apply,Pi.star_apply,hu]
  obtain ⟨_,h1,h2,_,_⟩ := thm_sep_collapse_single hU
  have h3 : 2 * (Fintype.card α : ℝ) - 1 ≤ L_e (diagUnitary u) := by
    have h4 : (Fintype.card α : ℝ) ≤ 1 := by exact_mod_cast (by omega : Fintype.card α ≤ 1)
    unfold L_e; nlinarith [S_param_ge_one hU]
  have h4 := (h3.trans h1).trans h2
  rw [diag_indexed] at h4
  obtain ⟨k,a,M,hm,hj⟩ := hf
  exact h4.trans (gammaOp_mono (fun _ => isSignedLOCC_imp_isSignedSEP)
    ⟨k,a,M,fun i => isSignedLO_imp_isSignedLOCC (hm i),hj⟩)

private lemma root_limit (r : ℝ) (hr : 0 < r) (f : ℕ → ℝ)
    (hf : ∀ n, r^n ≤ f n ∧ f n ≤ 8 / Real.pi * r^n) :
    Tendsto (fun n => (f n) ^ ((1:ℝ)/n)) atTop (𝓝 r) := by
  let c := 8 / Real.pi
  have hc : 0 < c := by unfold c; positivity
  have hi : Tendsto (fun n : ℕ => (1:ℝ) / n) atTop (𝓝 0) := by
    simpa only [Function.comp_def,one_div] using
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlim : Tendsto (fun n : ℕ => c ^ ((1:ℝ)/n) * r) atTop (𝓝 r) := by
    have h := (Real.continuousAt_const_rpow hc.ne').tendsto.comp hi
    simpa only [Function.comp_def,Real.rpow_zero,one_mul] using h.mul (tendsto_const_nhds (x := r))
  have he : ∀ n : ℕ, 0 < n → (r^n) ^ ((1:ℝ)/n) = r := by
    intro n hn
    rw [← Real.rpow_natCast,← Real.rpow_mul hr.le,mul_one_div_cancel (by positivity),Real.rpow_one]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (he n hn).symm.le.trans (Real.rpow_le_rpow (by positivity) (hf n).1 (by positivity))
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have h0 : 0 ≤ f n := (pow_nonneg hr.le n).trans (hf n).1
    have h := Real.rpow_le_rpow h0 (hf n).2 (by positivity : 0 ≤ (1:ℝ)/n)
    rwa [Real.mul_rpow hc.le (pow_nonneg hr.le n),he n hn] at h

/-- Theorem 7(c). Tensor powers have basis labels given by words of length n. -/
theorem thm_diagonal_rate (u : α → β → ℂ)
    (hu : ∀ i x, star (u i x) * u i x = 1)
    (ho : ∀ i j, (∑ x, star (u i x) * u j x) = if i = j then (Fintype.card β : ℂ) else 0)
    (hl : ∀ n : ℕ, MixedLittlewood (Fin n → α) (Fin n → β)) :
    Tendsto (fun n => gammaLO (diagUnitary (diagPower u n)) ^ ((1:ℝ)/n)) atTop (𝓝 (Fintype.card α : ℝ)) ∧
    Tendsto (fun n => gammaLOCC (diagUnitary (diagPower u n)) ^ ((1:ℝ)/n)) atTop (𝓝 (Fintype.card α : ℝ)) := by
  let r : ℝ := Fintype.card α
  have hr : 0 < r := by unfold r; positivity
  have ht (n : ℕ) :
      r^n ≤ gammaLOCC (diagUnitary (diagPower u n)) ∧
      gammaLOCC (diagUnitary (diagPower u n)) ≤ gammaLO (diagUnitary (diagPower u n)) ∧
      gammaLO (diagUnitary (diagPower u n)) ≤ 8 / Real.pi * r^n := by
    have h : ∀ i x, star (diagPower u n i x) * diagPower u n i x = 1 := by
      intro i x
      simp only [diagPower,star_prod,← Finset.prod_mul_distrib,hu,Finset.prod_const_one]
    obtain ⟨h1,h2⟩ := diagonal_bounds _ h (diag_power_orthogonal u ho n)
    have h3 := thm_diagonal_lo (hl n) _ h
    have hc : (Fintype.card (Fin n → α) : ℝ) = r^n := by simp [Fintype.card_fun,r]
    rw [hc] at h1 h3
    have h4 : 1 ≤ r := by unfold r; exact_mod_cast (show 1 ≤ Fintype.card α from Fintype.card_pos)
    exact ⟨(by linarith [one_le_pow₀ (n := n) h4]),h2,h3⟩
  exact ⟨root_limit r hr _ (fun n => ⟨(ht n).1.trans (ht n).2.1,(ht n).2.2⟩),
    root_limit r hr _ (fun n => ⟨(ht n).1,(ht n).2.1.trans (ht n).2.2⟩)⟩


/-- The asymptotic overhead ratio, using the finite-rank bound and the
communicating value 2r-1 for orthogonal families. -/
theorem thm_diagonal_ratio (g : ℕ → ℝ)
    (h : ∀ᶠ r in atTop, 0 ≤ g r ∧ g r ≤ 8 / Real.pi * r) :
    limsup (fun r => g r / (2 * (r:ℝ) - 1)) atTop ≤ 4 / Real.pi := by
  have hi : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht : Tendsto (fun r : ℕ => (8 / Real.pi) / (2 - (r:ℝ)⁻¹)) atTop (𝓝 (4 / Real.pi)) := by
    have he := (tendsto_const_nhds (x := 8 / Real.pi)).div
      ((tendsto_const_nhds (x := (2:ℝ))).sub hi) (by norm_num)
    convert he using 2
    <;> norm_num <;> ring
  refine (limsup_le_limsup ?_ ?_ ht.isBoundedUnder_le).trans ht.limsup_eq.le
  · filter_upwards [h,eventually_ge_atTop 1] with r hr hp
    have hp' : 1 ≤ (r:ℝ) := by exact_mod_cast hp
    have he : 8 / Real.pi * (r:ℝ) / (2 * r - 1) = 8 / Real.pi / (2 - (r:ℝ)⁻¹) := by
      rw [show 2 - (r:ℝ)⁻¹ = (2 * r - 1) / r by field_simp]; rw [div_div_eq_mul_div]
    exact (div_le_div_of_nonneg_right hr.2 (by linarith)).trans he.le
  · exact isCoboundedUnder_le_of_eventually_le atTop (x := 0) (by
      filter_upwards [h,eventually_ge_atTop 1] with r hr hp
      have hp' : 1 ≤ (r:ℝ) := by exact_mod_cast hp
      exact div_nonneg hr.1 (by linarith))

end InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication
