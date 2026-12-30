import InfoTheory.PaperProofs.KissingCodeHalfInnerProductSupport.Roots

/-!
# Corollary 1, equality case in orthonormal-basis form
-/

open scoped RealInnerProductSpace
open Finset Module

namespace InfoTheory.PaperProofs.KissingCodeHalfInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem sgn_true : sgn true = 1 := by simp [sgn]

theorem sgn_false : sgn false = -1 := by simp [sgn]

theorem inner_rt2 (u v : E) :
    ⟪(Real.sqrt 2)⁻¹ • u, (Real.sqrt 2)⁻¹ • v⟫ = ⟪u, v⟫ / 2 := by
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, rt2_sq]; ring

/-- The lifted shell `{(e_i ± e_j)/√2 : i ∈ {i₁,i₂}, j ∉ {i₁,i₂}}` (index form). -/
def shellIdx {n : ℕ} (i1 i2 : Fin n) : Finset (Fin n × Fin n × Bool) :=
  (Finset.univ.filter fun i => i = i1 ∨ i = i2) ×ˢ
    ((Finset.univ.filter fun j => ¬(j = i1 ∨ j = i2)) ×ˢ Finset.univ)

noncomputable def shellVec {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ E) (p : Fin n × Fin n × Bool) :
    E :=
  (Real.sqrt 2)⁻¹ • (e p.1 + sgn p.2.2 • e p.2.1)

theorem shellVec_eq {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ E) (p : Fin n × Fin n × Bool) :
    shellVec e p = intVec e (rootCoeff p.1 p.2.1 true p.2.2) := by
  rw [← rootVec_eq]; unfold shellVec rootVec; simp [sgn]

theorem card_shellIdx {n : ℕ} {i1 i2 : Fin n} (h12 : i1 ≠ i2) :
    (shellIdx i1 i2).card = 4 * (n - 2) := by
  unfold shellIdx
  have hP : (Finset.univ.filter fun i : Fin n => i = i1 ∨ i = i2) = {i1, i2} := by
    ext i; simp
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun i => i = i1 ∨ i = i2)
  rw [hP, Finset.card_pair h12, Finset.card_univ, Fintype.card_fin] at hsplit
  rw [Finset.card_product, Finset.card_product, hP, Finset.card_pair h12, Finset.card_univ,
    Fintype.card_bool]
  have : (Finset.univ.filter fun j : Fin n => ¬(j = i1 ∨ j = i2)).card = n - 2 := by omega
  rw [this]; ring

theorem shellVec_injOn {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ E) (i1 i2 : Fin n) :
    Set.InjOn (shellVec e) (shellIdx i1 i2 : Set (Fin n × Fin n × Bool)) := by
  rintro ⟨i, j, σ⟩ hp ⟨i', j', σ'⟩ hp' h
  replace hp := Finset.mem_coe.1 hp
  replace hp' := Finset.mem_coe.1 hp'
  simp only [shellIdx, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
    and_true] at hp hp'
  obtain ⟨hi, hj⟩ := hp
  obtain ⟨hi', hj'⟩ := hp'
  rw [shellVec_eq, shellVec_eq] at h
  have hc := intVec_inj e h
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  have hij' : i ≠ j' := fun h => hj' (h ▸ hi)
  have hji' : j ≠ i' := fun h => hj (h ▸ hi')
  have hci := congrFun hc i
  have hcj := congrFun hc j
  simp only [rootCoeff, if_true, ite_true, if_neg hij, if_neg hij', if_neg hij.symm,
    if_neg hji', add_zero, zero_add] at hci hcj
  have hii : i = i' := by
    by_contra hne; rw [if_neg hne] at hci; simp [sgnZ] at hci
  subst hii
  have hjj : j = j' := by
    by_contra hne; rw [if_neg hne] at hcj; exact sgnZ_ne σ hcj
  subst hjj
  rw [if_pos rfl] at hcj
  rw [sgnZ_inj hcj]

/-- **Corollary 1 (equality case, basis form).** For `d ≥ 17` and `|N(x)| = 4(d-2)` there is an
orthonormal basis `e` and indices `i₁ ≠ i₂` with `x = (e_{i₁}+e_{i₂})/√2` and
`N(x) = {(e_i ± e_j)/√2 : i ∈ {i₁,i₂}, j ∉ {i₁,i₂}}`. -/
theorem shell_basis [DecidableEq E] [FiniteDimensional ℝ E] {n : ℕ} (hn : finrank ℝ E = n)
    (hd : 17 ≤ n) {C : Finset E} (hC : IsSphCode (Lob (1 / 2)) C) {x : E} (hx : x ∈ C)
    (hfull : (shell (1 / 2) C x).card = 4 * (n - 2)) :
    ∃ e : OrthonormalBasis (Fin n) ℝ E, ∃ i1 i2 : Fin n, i1 ≠ i2 ∧
      x = (Real.sqrt 2)⁻¹ • (e i1 + e i2) ∧
      shell (1 / 2) C x = (shellIdx i1 i2).image (shellVec e) := by
  obtain ⟨-, hstr⟩ := shell_full_local (by rw [hn]; exact hd) hC hx
  obtain ⟨a, Y, hY, hYc, hin, hout⟩ := hstr (by rw [hn]; exact hfull)
  obtain ⟨ha1, hY1, hY2⟩ := hY
  have hx1 := hC.ip_self hx
  have hxa : ⟪x, (a : E)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 a.2
  have haa : ⟪(a : E), (a : E)⟫ = 1 := by rw [← Submodule.coe_inner]; exact ha1
  have hxy : ∀ y : (ℝ ∙ x)ᗮ, ⟪x, (y : E)⟫ = 0 :=
    fun y => Submodule.mem_orthogonal_singleton_iff_inner_right.1 y.2
  have hyy : ∀ y ∈ Y, ⟪(y : E), (y : E)⟫ = 2 := fun y hy => by
    rw [← Submodule.coe_inner]; exact (hY1 y hy).1
  have hya : ∀ y ∈ Y, ⟪(y : E), (a : E)⟫ = 0 := fun y hy => by
    rw [← Submodule.coe_inner]; exact (hY1 y hy).2
  have hyo : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → ⟪(y : E), (y' : E)⟫ = 0 := fun y hy y' hy' h => by
    rw [← Submodule.coe_inner]; exact hY2 y hy y' hy' h
  let f : Bool ⊕ {y // y ∈ Y} → E :=
    Sum.elim (fun b => (Real.sqrt 2)⁻¹ • (x + sgn b • (a : E))) (fun y => (Real.sqrt 2)⁻¹ • ((y.1 : (ℝ ∙ x)ᗮ) : E))
  have hon : Orthonormal ℝ f := by
    classical
    rw [orthonormal_iff_ite]
    rintro (b | ⟨y, hy⟩) (b' | ⟨y', hy'⟩)
    · simp only [f, Sum.elim_inl]
      rw [inner_rt2]
      simp only [inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, hx1, haa, hxa, real_inner_comm x (a : E)]
      cases b <;> cases b' <;> norm_num [sgn]
    · simp only [f, Sum.elim_inl, Sum.elim_inr]
      rw [inner_rt2]
      simp only [inner_add_left,
        real_inner_smul_left, hxy, real_inner_comm (y' : E) (a : E), hya y' hy']
      simp
    · simp only [f, Sum.elim_inl, Sum.elim_inr]
      rw [inner_rt2]
      simp only [inner_add_right,
        real_inner_smul_right, real_inner_comm x (y : E), hxy, hya y hy]
      simp
    · simp only [f, Sum.elim_inr]
      rw [inner_rt2]
      by_cases hyy' : y = y'
      · subst hyy'; rw [hyy y hy]; simp
      · rw [hyo y hy y' hy' hyy']
        have : (Sum.inr ⟨y, hy⟩ : Bool ⊕ {y // y ∈ Y}) ≠ Sum.inr ⟨y', hy'⟩ := by
          intro h; apply hyy'; simpa using h
        rw [if_neg this]; norm_num
  have hcardι : Fintype.card (Bool ⊕ {y // y ∈ Y}) = n := by
    rw [Fintype.card_sum, Fintype.card_bool, Fintype.card_coe, hYc, hn]
    exact Nat.add_sub_cancel' (le_trans (by norm_num : 2 ≤ 17) hd)
  let b0 := OrthonormalBasis.mk hon
    (hon.linearIndependent.span_eq_top_of_card_eq_finrank' (hcardι.trans hn.symm)).ge
  have hb0 : ∀ i, b0 i = f i := fun i => by
    simp only [b0, OrthonormalBasis.coe_mk]
  let eqv := Fintype.equivFinOfCardEq hcardι
  let e := b0.reindex eqv
  have he : ∀ k, e k = f (eqv.symm k) := fun k => by
    simp only [e, OrthonormalBasis.reindex_apply, hb0]
  refine ⟨e, eqv (Sum.inl true), eqv (Sum.inl false), ?_, ?_, ?_⟩
  · intro h; have := eqv.injective h; simp at this
  · rw [he, he, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    simp only [f, Sum.elim_inl, sgn_true, sgn_false]
    rw [← smul_add, smul_smul, rt2_sq]
    module
  · ext w
    rw [Finset.mem_image]
    constructor
    · intro hw
      have hv := hin w hw
      rw [Finset.mem_map] at hv
      obtain ⟨v, hv, hvw⟩ := hv
      obtain ⟨s, t, y, hy, rfl⟩ := mem_localExt.1 hv
      simp only [Function.Embedding.coe_subtype, Submodule.coe_add, Submodule.coe_smul] at hvw
      refine ⟨(eqv (Sum.inl s), eqv (Sum.inr ⟨y, hy⟩), t), ?_, ?_⟩
      · simp only [shellIdx, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
          and_true, EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq, reduceCtorEq, or_self,
          not_false_eq_true]
        cases s <;> simp
      · unfold shellVec
        rw [he, he, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        simp only [f, Sum.elim_inl, Sum.elim_inr]
        calc (Real.sqrt 2)⁻¹ • ((Real.sqrt 2)⁻¹ • (x + sgn s • (a : E)) +
              sgn t • (Real.sqrt 2)⁻¹ • (y : E))
            = ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) •
                (x + (sgn s • (a : E) + sgn t • (y : E))) := by module
          _ = (1 / 2 : ℝ) • (x + ((2 : ℝ) • w - x)) := by rw [rt2_sq, hvw]
          _ = w := by module
    · rintro ⟨⟨i, j, σ⟩, hp, rfl⟩
      simp only [shellIdx, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
        and_true] at hp
      obtain ⟨hi, hj⟩ := hp
      obtain ⟨s, hs⟩ : ∃ s, eqv.symm i = Sum.inl s := by
        rcases hi with rfl | rfl
        · exact ⟨true, by simp⟩
        · exact ⟨false, by simp⟩
      obtain ⟨⟨y, hy⟩, hyj⟩ : ∃ y : {y // y ∈ Y}, eqv.symm j = Sum.inr y := by
        rcases h : eqv.symm j with b | y
        · exfalso; apply hj
          have : j = eqv (Sum.inl b) := by rw [← h, Equiv.apply_symm_apply]
          cases b
          · exact Or.inr this
          · exact Or.inl this
        · exact ⟨y, rfl⟩
      have hvmem : sgn s • a + sgn σ • y ∈ localExt a Y := mem_localExt.2 ⟨s, σ, y, hy, rfl⟩
      obtain ⟨w', hw', hvw'⟩ := hout _ hvmem
      simp only [Submodule.coe_add, Submodule.coe_smul] at hvw'
      have : shellVec e (i, j, σ) = w' := by
        unfold shellVec
        rw [he, he, hs, hyj]
        simp only [f, Sum.elim_inl, Sum.elim_inr]
        calc (Real.sqrt 2)⁻¹ • ((Real.sqrt 2)⁻¹ • (x + sgn s • (a : E)) +
              sgn σ • (Real.sqrt 2)⁻¹ • (y : E))
            = ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) •
                (x + (sgn s • (a : E) + sgn σ • (y : E))) := by module
          _ = (1 / 2 : ℝ) • (x + ((2 : ℝ) • w' - x)) := by rw [rt2_sq, hvw']
          _ = w' := by module
      rw [this]; exact hw'

/-- **Corollary 1 (equality iff, basis form).** -/
theorem shell_eq_iff [DecidableEq E] [FiniteDimensional ℝ E] {n : ℕ} (hn : finrank ℝ E = n)
    (hd : 17 ≤ n) {C : Finset E} (hC : IsSphCode (Lob (1 / 2)) C) {x : E} (hx : x ∈ C) :
    (shell (1 / 2) C x).card = 4 * (n - 2) ↔
      ∃ e : OrthonormalBasis (Fin n) ℝ E, ∃ i1 i2 : Fin n, i1 ≠ i2 ∧
        x = (Real.sqrt 2)⁻¹ • (e i1 + e i2) ∧
        shell (1 / 2) C x = (shellIdx i1 i2).image (shellVec e) :=
  ⟨shell_basis hn hd hC hx, fun ⟨e, i1, i2, h12, _, hN⟩ => by
    rw [hN, Finset.card_image_of_injOn (shellVec_injOn e i1 i2), card_shellIdx h12]⟩

end InfoTheory.PaperProofs.KissingCodeHalfInnerProduct
