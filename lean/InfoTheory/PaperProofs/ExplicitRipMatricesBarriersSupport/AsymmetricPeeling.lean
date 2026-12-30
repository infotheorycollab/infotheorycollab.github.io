import InfoTheory.PaperProofs.ExplicitRipMatricesBarriersSupport.Subspaces

/-!
# Asymmetric Global Complementary-Conic Peeling (Lemma 3)

This module formalizes:
- Maximal complementary conic pairs `(C, C')` in `VO_4^-(p)`, proving via Lemma 1(a)-(b)
  that every `C'` lies in `W_3^⊥` for a 3-space `W_3 ⊆ F_p^6` (so `|C' ∩ V'_T| ≤ 6 L`)
  and every vertex `y ∉ C'` has at most 2 neighbors in `C`.
- Explicit `CITED` hypothesis structures for Zahl (2022) Theorem 1.8 (`ZahlThm18`) and
  Lemma 3.2 (`ZahlLem32`, transferred to `H^-` via Remark 1).
- Reusable iterative complementary-conic peeling (`conic_peeling_decomp`), random 2-coloring
  averaging (`exists_bichrom_partition`), and parallel-pencil bound (`card_parallel_pencils_le`).
- Lemma 3 (`asymmetric_conic_peeling`): `E_low(X, Y) ≤ C_peel * (b √a + L a)`.
-/

namespace InfoTheory.PaperProofs.ExplicitRipMatricesBarriers

open scoped BigOperators
open Classical in
attribute [local instance] Classical.propDecidable

section ComplementaryConics

variable {p : ℕ}

/-- A maximal pair of complementary conics `(C, C')` in `VO_4^-(p)` (Zahl 2022, Def. 1.6):
both `C` and `C'` are independent sets of size `≥ 3`, completely adjacent to each other,
and maximal with respect to this property. -/
structure IsMaxCompConic (C C' : Finset (F4 p)) : Prop where
  card_left : 3 ≤ C.card
  card_right : 3 ≤ C'.card
  indep_left : ∀ x ∈ C, ∀ x' ∈ C, ¬ voAdj x x'
  indep_right : ∀ y ∈ C', ∀ y' ∈ C', ¬ voAdj y y'
  complete : ∀ x ∈ C, ∀ y ∈ C', voAdj x y
  max_right : ∀ y : F4 p, (∀ x ∈ C, voAdj x y) → (∀ y' ∈ C', ¬ voAdj y y') → y ∈ C'
  max_left : ∀ x : F4 p, (∀ y ∈ C', voAdj x y) → (∀ x' ∈ C, ¬ voAdj x x') → x ∈ C

lemma IsMaxCompConic.symm {C C' : Finset (F4 p)} (h : IsMaxCompConic C C') :
    IsMaxCompConic C' C where
  card_left := h.card_right
  card_right := h.card_left
  indep_left := h.indep_right
  indep_right := h.indep_left
  complete := fun y hy x hx => voAdj_symm (h.complete x hx y hy)
  max_right := fun x hx hni => h.max_left x (fun y hy => voAdj_symm (hx y hy)) hni
  max_left := fun y hy hni => h.max_right y (fun x hx => voAdj_symm (hy x hx)) hni

/-- Any three pairwise distinct, pairwise non-adjacent vertices `x₁, x₂, x₃ ∈ VO_4^-(p)` have
linearly independent Lie embeddings `q_{x₁}, q_{x₂}, q_{x₃} ∈ F_p^6`. -/
lemma three_nonadj_qEmbed_linearIndependent [Fact p.Prime] (hp4 : p % 4 = 3)
    {x₁ x₂ x₃ : F4 p} (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (hn12 : ¬ voAdj x₁ x₂) (hn13 : ¬ voAdj x₁ x₃) (hn23 : ¬ voAdj x₂ x₃) :
    LinearIndependent (ZMod p) ![qEmbed x₁, qEmbed x₂, qEmbed x₃] := by
  have h2 := two_ne_zero_zmod hp4
  have hL12 : L_form (qEmbed x₁) (qEmbed x₂) ≠ 0 := by
    rw [L_form_qEmbed, neg_ne_zero]; intro hQ; exact hn12 ⟨h12, hQ⟩
  have hL13 : L_form (qEmbed x₁) (qEmbed x₃) ≠ 0 := by
    rw [L_form_qEmbed, neg_ne_zero]; intro hQ; exact hn13 ⟨h13, hQ⟩
  have hL23 : L_form (qEmbed x₂) (qEmbed x₃) ≠ 0 := by
    rw [L_form_qEmbed, neg_ne_zero]; intro hQ; exact hn23 ⟨h23, hQ⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_three] at hc
  have hL0 : ∀ v : F6 p, L_form 0 v = 0 := fun v => by simp [L_form]
  have heq1 : c 1 * L_form (qEmbed x₂) (qEmbed x₁) + c 2 * L_form (qEmbed x₃) (qEmbed x₁) = 0 := by
    have h := congrArg (fun v => L_form v (qEmbed x₁)) hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      L_form_add_left, L_form_smul_left, L_form_qEmbed_self, hL0, mul_zero, zero_add] at h
    exact h
  have heq2 : c 0 * L_form (qEmbed x₁) (qEmbed x₂) + c 2 * L_form (qEmbed x₃) (qEmbed x₂) = 0 := by
    have h := congrArg (fun v => L_form v (qEmbed x₂)) hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      L_form_add_left, L_form_smul_left, L_form_qEmbed_self, hL0, mul_zero, add_zero] at h
    exact h
  have heq3 : c 0 * L_form (qEmbed x₁) (qEmbed x₃) + c 1 * L_form (qEmbed x₂) (qEmbed x₃) = 0 := by
    have h := congrArg (fun v => L_form v (qEmbed x₃)) hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      L_form_add_left, L_form_smul_left, L_form_qEmbed_self, hL0, mul_zero, add_zero] at h
    exact h
  rw [L_form_symm (qEmbed x₂) (qEmbed x₁), L_form_symm (qEmbed x₃) (qEmbed x₁)] at heq1
  rw [L_form_symm (qEmbed x₃) (qEmbed x₂)] at heq2
  have hc0 : c 0 = 0 := by
    have hmul : 2 * L_form (qEmbed x₁) (qEmbed x₂) * L_form (qEmbed x₁) (qEmbed x₃) * c 0 = 0 := by
      linear_combination L_form (qEmbed x₁) (qEmbed x₃) * heq2 +
        L_form (qEmbed x₁) (qEmbed x₂) * heq3 - L_form (qEmbed x₂) (qEmbed x₃) * heq1
    -- Wait: check signs! `heq2 * L13 + heq3 * L12 - heq1 * L23` = `2 c0 L12 L13 + c2 L23 L13 + c1 L23 L12 - (c1 L12 L23 + c2 L13 L23) = 2 c0 L12 L13`!
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (mul_ne_zero h2 hL12) hL13)
  rw [hc0, zero_mul, zero_add] at heq2 heq3
  have hc1 : c 1 = 0 := (mul_eq_zero.mp heq3).resolve_right hL23
  have hc2 : c 2 = 0 := (mul_eq_zero.mp heq2).resolve_right hL23
  intro i; fin_cases i <;> assumption

/-- Every complementary conic `C'` in a maximal pair `(C, C')` is contained in `W^⊥` for a
3-dimensional subspace `W ⊆ F_p^6`. -/
theorem maxCompConic_sub_orth_three_space [Fact p.Prime] (hp4 : p % 4 = 3)
    {C C' : Finset (F4 p)} (h : IsMaxCompConic C C') :
    ∃ W : Submodule (ZMod p) (F6 p),
      Module.finrank (ZMod p) W = 3 ∧
      ∀ y ∈ C', ∀ w ∈ W, L_form (qEmbed y) w = 0 := by
  obtain ⟨S, hSC, hScard⟩ := Finset.exists_subset_card_eq h.card_left
  obtain ⟨x₁, x₂, x₃, h12, h13, h23, hSeq⟩ := Finset.card_eq_three.mp hScard
  have hx₁ : x₁ ∈ C := hSC (by rw [hSeq]; simp)
  have hx₂ : x₂ ∈ C := hSC (by rw [hSeq]; simp)
  have hx₃ : x₃ ∈ C := hSC (by rw [hSeq]; simp)
  have hli := three_nonadj_qEmbed_linearIndependent hp4 h12 h13 h23
    (h.indep_left x₁ hx₁ x₂ hx₂) (h.indep_left x₁ hx₁ x₃ hx₃) (h.indep_left x₂ hx₂ x₃ hx₃)
  refine ⟨Submodule.span (ZMod p) (Set.range ![qEmbed x₁, qEmbed x₂, qEmbed x₃]), ?_, ?_⟩
  · rw [finrank_span_eq_card hli, Fintype.card_fin]
  · intro y hy w hw
    rw [Submodule.mem_span_range_iff_exists_fun] at hw
    rcases hw with ⟨c, rfl⟩
    rw [Fin.sum_univ_three, L_form_add_right, L_form_add_right, L_form_smul_right,
      L_form_smul_right, L_form_smul_right]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hL1 : L_form (qEmbed y) (qEmbed x₁) = 0 := by
      rw [L_form_qEmbed, (voAdj_symm (h.complete x₁ hx₁ y hy)).2, neg_zero]
    have hL2 : L_form (qEmbed y) (qEmbed x₂) = 0 := by
      rw [L_form_qEmbed, (voAdj_symm (h.complete x₂ hx₂ y hy)).2, neg_zero]
    have hL3 : L_form (qEmbed y) (qEmbed x₃) = 0 := by
      rw [L_form_qEmbed, (voAdj_symm (h.complete x₃ hx₃ y hy)).2, neg_zero]
    rw [hL1, hL2, hL3]; ring

/-- Hence every complementary conic `C'` meets `V'_T` in at most `6 L` points (Lemma 1(a)). -/
theorem card_maxCompConic_inter_VPrimeT_le [Fact p.Prime] (hp4 : p % 4 = 3)
    (N : AnisotropicCubic p) (T : Finset (ZMod p)) (hT : T.Nonempty)
    {C C' : Finset (F4 p)} (h : IsMaxCompConic C C') :
    (C' ∩ VPrimeT N T).card ≤ 6 * T.card := by
  obtain ⟨W, hdim, horth⟩ := maxCompConic_sub_orth_three_space hp4 h
  have hsub : C' ∩ VPrimeT N T ⊆ (VPrimeT N T).filter (fun u => ∀ w ∈ W, L_form (qEmbed u) w = 0) := by
    intro u hu
    rcases Finset.mem_inter.mp hu with ⟨huC', huVT⟩
    exact Finset.mem_filter.mpr ⟨huVT, horth u huC'⟩
  exact (Finset.card_le_card hsub).trans (subspace_three_bound hp4 N T hT W (by omega))

/-- Every vertex `y ∉ C'` in `VO_4^-(p)` has at most 2 neighbors in `C`! -/
theorem card_neighbors_in_maxCompConic_le_two [Fact p.Prime] (hp4 : p % 4 = 3)
    {C C' : Finset (F4 p)} (h : IsMaxCompConic C C') {y : F4 p} (hy : y ∉ C') :
    (C.filter (fun x => voAdj x y)).card ≤ 2 := by
  by_contra hgt; push Not at hgt
  -- Pick 3 distinct neighbors `x₁, x₂, x₃ ∈ C` of `y`.
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hgt
  obtain ⟨x₁, x₂, x₃, h12, h13, h23, hSeq⟩ := Finset.card_eq_three.mp hScard
  have hx₁ : x₁ ∈ C ∧ voAdj x₁ y := Finset.mem_filter.mp (hSsub (by rw [hSeq]; simp))
  have hx₂ : x₂ ∈ C ∧ voAdj x₂ y := Finset.mem_filter.mp (hSsub (by rw [hSeq]; simp))
  have hx₃ : x₃ ∈ C ∧ voAdj x₃ y := Finset.mem_filter.mp (hSsub (by rw [hSeq]; simp))
  have hli_x := three_nonadj_qEmbed_linearIndependent hp4 h12 h13 h23
    (h.indep_left x₁ hx₁.1 x₂ hx₂.1) (h.indep_left x₁ hx₁.1 x₃ hx₃.1) (h.indep_left x₂ hx₂.1 x₃ hx₃.1)
  -- Pick 3 distinct points `b₁, b₂, b₃ ∈ C'`.
  obtain ⟨S', hS'sub, hS'card⟩ := Finset.exists_subset_card_eq h.card_right
  obtain ⟨b₁, b₂, b₃, hb12, hb13, hb23, hS'eq⟩ := Finset.card_eq_three.mp hS'card
  have hb₁ : b₁ ∈ C' := hS'sub (by rw [hS'eq]; simp)
  have hb₂ : b₂ ∈ C' := hS'sub (by rw [hS'eq]; simp)
  have hb₃ : b₃ ∈ C' := hS'sub (by rw [hS'eq]; simp)
  have hli_b := three_nonadj_qEmbed_linearIndependent hp4 hb12 hb13 hb23
    (h.indep_right b₁ hb₁ b₂ hb₂) (h.indep_right b₁ hb₁ b₃ hb₃) (h.indep_right b₂ hb₂ b₃ hb₃)
  -- Consider the linear map `ψ : F6 p →ₗ[ZMod p] (Fin 3 → ZMod p)` given by `q ↦ (L(q, q_{x_i}))`.
  let ψ : F6 p →ₗ[ZMod p] (Fin 3 → ZMod p) :=
    { toFun := fun q => ![L_form q (qEmbed x₁), L_form q (qEmbed x₂), L_form q (qEmbed x₃)]
      map_add' := fun q₁ q₂ => by ext i; fin_cases i <;> simp [L_form_add_left]
      map_smul' := fun c q => by ext i; fin_cases i <;> simp [L_form_smul_left] }
  -- `L_form` is nondegenerate, so `q_{x₁}, q_{x₂}, q_{x₃}` linearly independent implies `finrank (range ψ) = 3`,
  -- hence `finrank (ker ψ) = 3`.
  have hker3 : Module.finrank (ZMod p) (LinearMap.ker ψ) = 3 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker ψ
    have hdim6 : Module.finrank (ZMod p) (F6 p) = 6 := by simp [F6, Module.finrank_pi]
    rw [hdim6] at hrn
    have hsurj : Module.finrank (ZMod p) (LinearMap.range ψ) = 3 := by
      have htop : LinearMap.range ψ = ⊤ := by
        by_contra hne
        obtain ⟨φ, hφ_ne, hφ_ker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
        let c : Fin 3 → ZMod p := fun i => φ (Pi.single i 1)
        have hc_ne : c 0 ≠ 0 ∨ c 1 ≠ 0 ∨ c 2 ≠ 0 := by
          by_contra h0; push Not at h0; apply hφ_ne; apply LinearMap.ext; intro v
          have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 + v 2 • Pi.single 2 1 := by
            ext j; fin_cases j <;> simp
          rw [hv]; simp [c, h0.1, h0.2.1, h0.2.2]
        let w : F6 p := c 0 • qEmbed x₁ + c 1 • qEmbed x₂ + c 2 • qEmbed x₃
        have hw_orth : ∀ q : F6 p, L_form q w = 0 := by
          intro q
          have h0 : φ (ψ q) = 0 := hφ_ker (LinearMap.mem_range_self ψ q)
          have hy : ψ q = (ψ q 0) • Pi.single 0 1 + (ψ q 1) • Pi.single 1 1 + (ψ q 2) • Pi.single 2 1 := by
            ext j; fin_cases j <;> simp
          rw [hy, map_add, map_add, map_smul, map_smul, map_smul] at h0
          simp only [smul_eq_mul, ψ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, w, L_form_add_right, L_form_smul_right] at h0 ⊢
          linear_combination h0
        have h2 := two_ne_zero_zmod hp4
        have hw0 : w = 0 := by
          ext j; fin_cases j
          · exact neg_eq_zero.mp (by simpa [L_form] using hw_orth ![0, 0, 0, 0, 1, 0])
          · exact (mul_eq_zero.mp (by simpa [L_form] using hw_orth ![0, 1, 0, 0, 0, 0])).resolve_left h2
          · exact (mul_eq_zero.mp (by simpa [L_form] using hw_orth ![0, 0, 1, 0, 0, 0])).resolve_left h2
          · exact (mul_eq_zero.mp (by simpa [L_form] using hw_orth ![0, 0, 0, 1, 0, 0])).resolve_left h2
          · exact neg_eq_zero.mp (by simpa [L_form] using hw_orth ![1, 0, 0, 0, 0, 0])
          · exact (mul_eq_zero.mp (neg_eq_zero.mp (by simpa [L_form] using hw_orth ![0, 0, 0, 0, 0, 1]))).resolve_left h2
        have hlin := Fintype.linearIndependent_iff.mp hli_x c (by simpa [Fin.sum_univ_three] using hw0)
        rcases hc_ne with h0 | h1 | h2'
        · exact h0 (hlin 0)
        · exact h1 (hlin 1)
        · exact h2' (hlin 2)
      rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin]
    omega
  -- `span {q_{b₁}, q_{b₂}, q_{b₃}} ≤ ker ψ` has dimension 3 = `finrank (ker ψ)`, so they are equal!
  have hspan_eq : Submodule.span (ZMod p) (Set.range ![qEmbed b₁, qEmbed b₂, qEmbed b₃]) =
      LinearMap.ker ψ := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      ext j; fin_cases i <;> fin_cases j <;> dsimp [ψ]
      · rw [L_form_qEmbed, (voAdj_symm (h.complete x₁ hx₁.1 b₁ hb₁)).2, neg_zero]
      · rw [L_form_qEmbed, (voAdj_symm (h.complete x₂ hx₂.1 b₁ hb₁)).2, neg_zero]
      · rw [L_form_qEmbed, (voAdj_symm (h.complete x₃ hx₃.1 b₁ hb₁)).2, neg_zero]
      · rw [L_form_qEmbed, (voAdj_symm (h.complete x₁ hx₁.1 b₂ hb₂)).2, neg_zero]
      · rw [L_form_qEmbed, (voAdj_symm (h.complete x₂ hx₂.1 b₂ hb₂)).2, neg_zero]
      · rw [L_form_qEmbed, (voAdj_symm (h.complete x₃ hx₃.1 b₂ hb₂)).2, neg_zero]
      · rw [L_form_qEmbed, (voAdj_symm (h.complete x₁ hx₁.1 b₃ hb₃)).2, neg_zero]
      · rw [L_form_qEmbed, (voAdj_symm (h.complete x₂ hx₂.1 b₃ hb₃)).2, neg_zero]
      · rw [L_form_qEmbed, (voAdj_symm (h.complete x₃ hx₃.1 b₃ hb₃)).2, neg_zero]
    · rw [finrank_span_eq_card hli_b, Fintype.card_fin, hker3]
  -- Since `qEmbed y ∈ ker ψ = span {q_{b₁}, q_{b₂}, q_{b₃}}`, `y` is adjacent to ALL of `C`!
  have hqy_mem : qEmbed y ∈ Submodule.span (ZMod p) (Set.range ![qEmbed b₁, qEmbed b₂, qEmbed b₃]) := by
    rw [hspan_eq, LinearMap.mem_ker]
    ext j; fin_cases j <;> dsimp [ψ]
    · rw [L_form_qEmbed, (voAdj_symm hx₁.2).2, neg_zero]
    · rw [L_form_qEmbed, (voAdj_symm hx₂.2).2, neg_zero]
    · rw [L_form_qEmbed, (voAdj_symm hx₃.2).2, neg_zero]
  have hy_adj_all : ∀ x ∈ C, voAdj x y := by
    intro x hx
    have hLxy : L_form (qEmbed x) (qEmbed y) = 0 := by
      rw [Submodule.mem_span_range_iff_exists_fun] at hqy_mem
      rcases hqy_mem with ⟨c, hc⟩
      rw [← hc, Fin.sum_univ_three, L_form_add_right, L_form_add_right, L_form_smul_right,
        L_form_smul_right, L_form_smul_right]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, L_form_qEmbed,
        (h.complete x hx b₁ hb₁).2, (h.complete x hx b₂ hb₂).2, (h.complete x hx b₃ hb₃).2]
      ring
    rw [L_form_qEmbed, neg_eq_zero] at hLxy
    refine ⟨?_, hLxy⟩
    rintro rfl
    exact h.indep_left x₁ hx₁.1 x hx hx₁.2
  -- Moreover, `y` is NOT adjacent to any `b ∈ C'` (else `span {q_y, q_b}` is a totally isotropic 2-space
  -- orthogonal to `q_{x₁}, q_{x₂}`, forcing `q_{x₁}, q_{x₂} ∈ span {q_y, q_b}` and `voAdj x₁ x₂`, contradiction!).
  have hy_nadj_C' : ∀ b ∈ C', ¬ voAdj y b := by
    intro b hb hyb
    let V := Submodule.span (ZMod p) (Set.range ![qEmbed y, qEmbed b])
    have hli_yb : LinearIndependent (ZMod p) ![qEmbed y, qEmbed b] := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have h0 : c 0 + c 1 = 0 := by have := congrFun hc 0; simpa [Fin.sum_univ_two, qEmbed] using this
      have hc1 : c 1 = -c 0 := eq_neg_of_add_eq_zero_right h0
      have hc0 : c 0 = 0 := by
        by_contra h0ne
        apply hyb.1; ext k; fin_cases k
        · have h := congrFun hc 1; simp [Fin.sum_univ_two, qEmbed, hc1] at h
          exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination -h : c 0 * (y 0 - b 0) = 0)).resolve_left h0ne)
        · have h := congrFun hc 2; simp [Fin.sum_univ_two, qEmbed, hc1] at h
          exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination -h : c 0 * (y 1 - b 1) = 0)).resolve_left h0ne)
        · have h := congrFun hc 3; simp [Fin.sum_univ_two, qEmbed, hc1] at h
          exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination -h : c 0 * (y 2 - b 2) = 0)).resolve_left h0ne)
        · have h := congrFun hc 5; simp [Fin.sum_univ_two, qEmbed, hc1] at h
          exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h : c 0 * (y 3 - b 3) = 0)).resolve_left h0ne)
      intro i; fin_cases i
      · exact hc0
      · change c 1 = 0; rw [hc1, hc0, neg_zero]
    have hVdim : Module.finrank (ZMod p) V = 2 := by rw [finrank_span_eq_card hli_yb, Fintype.card_fin]
    have hViso : ∀ u ∈ V, ∀ v ∈ V, L_form u v = 0 := by
      intro u hu v hv
      rw [Submodule.mem_span_range_iff_exists_fun] at hu hv
      rcases hu with ⟨cu, rfl⟩; rcases hv with ⟨cv, rfl⟩
      rw [Fin.sum_univ_two, Fin.sum_univ_two, L_form_add_left, L_form_add_right, L_form_add_right,
        L_form_smul_left, L_form_smul_left, L_form_smul_left, L_form_smul_left,
        L_form_smul_right, L_form_smul_right, L_form_smul_right, L_form_smul_right]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        L_form_qEmbed_self, L_form_qEmbed, hyb.2, (voAdj_symm hyb).2]
      ring
    have hx₁_V : qEmbed x₁ ∈ V := by
      refine witt_index_two_mem hp4 V hVdim hViso (L_form_qEmbed_self x₁) fun v hv => ?_
      rw [Submodule.mem_span_range_iff_exists_fun] at hv; rcases hv with ⟨cv, rfl⟩
      rw [Fin.sum_univ_two, L_form_add_right, L_form_smul_right, L_form_smul_right]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        L_form_qEmbed, hx₁.2.2, (h.complete x₁ hx₁.1 b hb).2]; ring
    have hx₂_V : qEmbed x₂ ∈ V := by
      refine witt_index_two_mem hp4 V hVdim hViso (L_form_qEmbed_self x₂) fun v hv => ?_
      rw [Submodule.mem_span_range_iff_exists_fun] at hv; rcases hv with ⟨cv, rfl⟩
      rw [Fin.sum_univ_two, L_form_add_right, L_form_smul_right, L_form_smul_right]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        L_form_qEmbed, hx₂.2.2, (h.complete x₂ hx₂.1 b hb).2]; ring
    have hL12 := hViso _ hx₁_V _ hx₂_V
    rw [L_form_qEmbed, neg_eq_zero] at hL12
    exact h.indep_left x₁ hx₁.1 x₂ hx₂.1 ⟨h12, hL12⟩
  -- Maximality of `(C, C')` now forces `y ∈ C'`, contradiction!
  exact hy (h.max_right y hy_adj_all hy_nadj_C')

end ComplementaryConics

section CitedZahlHypotheses

variable {p : ℕ}

/-- A pencil `P` in `VO_4^-(p)` is finite (concurrent in `H^-`, not parallel) if its Heisenberg
lines do not all share the same direction `(b₀, ω)`. -/
def IsFinitePencil (P : Finset (F4 p)) : Prop :=
  ∃ u ∈ P, ∃ v ∈ P, ¬ (heisB0 u = heisB0 v ∧ heisOmega u = heisOmega v)

/-- **CITED** published theorem: Zahl (2022), Theorem 1.8 (`arXiv:2002.11677v2`,
*Math. Proc. Cambridge Philos. Soc.* 172(2), 401–421, 2022). -/
structure ZahlThm18 (p : ℕ) [Fact p.Prime] where
  C_Z : ℝ
  hCZ_pos : 0 < C_Z
  rich_pencils_le : ∀ (U : Finset (F4 p)) (h : ℕ),
    U.card ≤ p ^ 2 → 3 ≤ h →
    ((Finset.univ.filter (fun P : Finset (F4 p) => IsPencil P ∧ h ≤ (P ∩ U).card)).card : ℝ) ≤
      C_Z * ((U.card : ℝ) / (h : ℝ)) ^ ((3 : ℝ) / 2)

/-- **CITED** published lemma: Zahl (2022), Lemma 3.2 (transferred to `H^-` via the
isomorphism `(x, y, z) ↦ (x, y, -z)` of Remark 1). -/
structure ZahlLem32 (p : ℕ) [Fact p.Prime] where
  C_1 : ℝ
  hC1_ge : 1 ≤ C_1
  bichrom_two_rich_le : ∀ (R B : Finset (F4 p)) (A : ℝ),
    Disjoint R B → R.card + B.card ≤ p ^ 2 →
    C_1 * Real.sqrt ((R.card + B.card : ℕ) : ℝ) ≤ A →
    (∀ C C' : Finset (F4 p), IsMaxCompConic C C' →
      ¬ (A ≤ ((C ∩ R).card : ℝ) ∧ A ≤ ((C' ∩ B).card : ℝ))) →
    ((Finset.univ.filter (fun P : Finset (F4 p) =>
      IsPencil P ∧ (P ∩ (R ∪ B)).card = 2 ∧
      (P ∩ R).Nonempty ∧ (P ∩ B).Nonempty ∧
      IsFinitePencil P)).card : ℝ) ≤
      C_1 * A * ((R.card + B.card : ℕ) : ℝ)

end CitedZahlHypotheses

section PeelingAndColoring

variable {p : ℕ}

/-- Ordered adjacent pairs `E(X, Y) = |{(x, y) ∈ X × Y : voAdj x y}|`. -/
def E_ordered (X Y : Finset (F4 p)) : ℕ :=
  ((X ×ˢ Y).filter (fun xy => voAdj xy.1 xy.2)).card

/-- Low-multiplicity ordered adjacent pairs `E_low(X, Y)`: ordered adjacent pairs `(x, y) ∈ X × Y`
whose unique pencil `P(x, y)` satisfies `min(|P ∩ X|, |P ∩ Y|) ≤ 2`. -/
noncomputable def E_low [Fact p.Prime] (X Y : Finset (F4 p)) : ℕ :=
  ((X ×ˢ Y).filter (fun xy => voAdj xy.1 xy.2 ∧
    ∃ P : Finset (F4 p), IsPencil P ∧ xy.1 ∈ P ∧ xy.2 ∈ P ∧
      min (P ∩ X).card (P ∩ Y).card ≤ 2)).card

lemma E_ordered_symm (X Y : Finset (F4 p)) : E_ordered X Y = E_ordered Y X := by
  refine Finset.card_bij (fun xy _ => (xy.2, xy.1)) ?_ ?_ ?_
  · intro ⟨x, y⟩ hxy
    have h := Finset.mem_filter.mp hxy
    have hm := Finset.mem_product.mp h.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm.2, hm.1⟩, voAdj_symm h.2⟩
  · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
  · intro ⟨y, x⟩ hyx
    have h := Finset.mem_filter.mp hyx
    have hm := Finset.mem_product.mp h.1
    exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm.2, hm.1⟩, voAdj_symm h.2⟩, rfl⟩

lemma E_low_symm [Fact p.Prime] (X Y : Finset (F4 p)) : E_low X Y = E_low Y X := by
  refine Finset.card_bij (fun xy _ => (xy.2, xy.1)) ?_ ?_ ?_
  · intro ⟨x, y⟩ hxy
    have h := Finset.mem_filter.mp hxy
    have hm := Finset.mem_product.mp h.1
    rcases h.2.2 with ⟨P, hP, hxP, hyP, hmin⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm.2, hm.1⟩, voAdj_symm h.2.1,
      P, hP, hyP, hxP, by rwa [min_comm]⟩
  · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
  · intro ⟨y, x⟩ hyx
    have h := Finset.mem_filter.mp hyx
    have hm := Finset.mem_product.mp h.1
    rcases h.2.2 with ⟨P, hP, hyP, hxP, hmin⟩
    exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm.2, hm.1⟩, voAdj_symm h.2.1,
      P, hP, hxP, hyP, by rwa [min_comm]⟩, rfl⟩

lemma E_ordered_le_mul (X Y : Finset (F4 p)) : E_ordered X Y ≤ X.card * Y.card := by
  calc E_ordered X Y ≤ (X ×ˢ Y).card := Finset.card_filter_le _ _
    _ = X.card * Y.card := Finset.card_product X Y

lemma E_low_le_E_ordered [Fact p.Prime] (X Y : Finset (F4 p)) : E_low X Y ≤ E_ordered X Y := by
  refine Finset.card_le_card fun xy hxy => ?_
  have h := Finset.mem_filter.mp hxy
  exact Finset.mem_filter.mpr ⟨h.1, h.2.1⟩

lemma E_ordered_union_left (X₁ X₂ Y : Finset (F4 p)) :
    E_ordered (X₁ ∪ X₂) Y ≤ E_ordered X₁ Y + E_ordered X₂ Y := by
  have hsub : ((X₁ ∪ X₂) ×ˢ Y).filter (fun xy => voAdj xy.1 xy.2) ⊆
      (X₁ ×ˢ Y).filter (fun xy => voAdj xy.1 xy.2) ∪ (X₂ ×ˢ Y).filter (fun xy => voAdj xy.1 xy.2) := by
    intro ⟨x, y⟩ hxy
    have h := Finset.mem_filter.mp hxy
    rcases Finset.mem_union.mp (Finset.mem_product.mp h.1).1 with hx₁ | hx₂
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx₁, (Finset.mem_product.mp h.1).2⟩, h.2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx₂, (Finset.mem_product.mp h.1).2⟩, h.2⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Reusable iterative complementary-conic peeling decomposition (used in both Lemma 3 and
Lemma 4 Subcase 2A): given `X0, Y0 ⊆ F_p^4`, threshold `τ > 0`, and bound `M` on `|C' ∩ Y0|`
for maximal complementary conic pairs `(C, C')`, there is a partition `X0 = X_del ⊔ X_rem`
such that:
- `E(X_del, Y0) ≤ M * |X_del| + 2 * (|X_del| / τ) * |Y0|`;
- no maximal complementary conic pair `(C, C')` has `|C ∩ X_rem| ≥ τ` and `|C' ∩ Y0| ≥ 3`. -/
theorem conic_peeling_decomp [Fact p.Prime] (hp4 : p % 4 = 3)
    (X0 Y0 : Finset (F4 p)) {M : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (hM : ∀ C C' : Finset (F4 p), IsMaxCompConic C C' → (C' ∩ Y0).card ≤ M) :
    ∃ X_del X_rem : Finset (F4 p),
      Disjoint X_del X_rem ∧ X_del ∪ X_rem = X0 ∧
      (E_ordered X_del Y0 : ℝ) ≤ (M : ℝ) * (X_del.card : ℝ) +
        2 * ((X_del.card : ℝ) / τ) * (Y0.card : ℝ) ∧
      (∀ C C' : Finset (F4 p), IsMaxCompConic C C' →
        ¬ (τ ≤ ((C ∩ X_rem).card : ℝ) ∧ 3 ≤ (C' ∩ Y0).card)) := by
  -- Strong induction on `n = X0.card`.
  induction hn : X0.card using Nat.strong_induction_on generalizing X0 with
  | ind n ih =>
    by_cases hex : ∃ C C' : Finset (F4 p), IsMaxCompConic C C' ∧
        τ ≤ ((C ∩ X0).card : ℝ) ∧ 3 ≤ (C' ∩ Y0).card
    · rcases hex with ⟨C, C', hCC', hCX, hCY⟩
      set S := C ∩ X0
      have hS_pos : 0 < S.card := by
        have : (0 : ℝ) < (S.card : ℝ) := lt_of_lt_of_le hτ hCX
        exact_mod_cast this
      set X1 := X0 \ S
      have hX1_lt : X1.card < n := by
        have hS_sub : S ⊆ X0 := Finset.inter_subset_right
        have hS_le : S.card ≤ X0.card := Finset.card_le_card hS_sub
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS_sub]; omega
      obtain ⟨Xd1, Xr1, hdisj1, hunion1, hE1, hrem1⟩ := ih X1.card hX1_lt X1 rfl
      refine ⟨S ∪ Xd1, Xr1, ?_, ?_, ?_, hrem1⟩
      · rw [Finset.disjoint_union_left]
        refine ⟨?_, hdisj1⟩
        rw [Finset.disjoint_left]
        intro x hxS hxXr
        have hxX1 : x ∈ X1 := hunion1 ▸ Finset.mem_union_right Xd1 hxXr
        exact (Finset.mem_sdiff.mp hxX1).2 hxS
      · rw [Finset.union_assoc, hunion1]
        exact Finset.union_sdiff_of_subset Finset.inter_subset_right
      · -- Bound `E(S, Y0) ≤ M * |S| + 2 * |Y0|`.
        have hES : E_ordered S Y0 ≤ M * S.card + 2 * Y0.card := by
          let P1 := (S ×ˢ (C' ∩ Y0)).filter (fun xy => voAdj xy.1 xy.2)
          let P2 := (S ×ˢ (Y0 \ C')).filter (fun xy => voAdj xy.1 xy.2)
          have hsub : (S ×ˢ Y0).filter (fun xy => voAdj xy.1 xy.2) ⊆ P1 ∪ P2 := by
            intro ⟨x, y⟩ hxy
            have h := Finset.mem_filter.mp hxy
            have hm := Finset.mem_product.mp h.1
            by_cases hyC' : y ∈ C'
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨hm.1, Finset.mem_inter.mpr ⟨hyC', hm.2⟩⟩, h.2⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨hm.1, Finset.mem_sdiff.mpr ⟨hm.2, hyC'⟩⟩, h.2⟩)
          have hP1 : P1.card ≤ M * S.card := by
            calc P1.card ≤ (S ×ˢ (C' ∩ Y0)).card := Finset.card_filter_le _ _
              _ = S.card * (C' ∩ Y0).card := Finset.card_product _ _
              _ ≤ S.card * M := Nat.mul_le_mul_left _ (hM C C' hCC')
              _ = M * S.card := mul_comm _ _
          have hP2 : P2.card ≤ 2 * Y0.card := by
            have hsum : P2.card = ∑ y ∈ Y0 \ C', (S.filter (fun x => voAdj x y)).card := by
              rw [Finset.card_filter, Finset.sum_product_right]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.card_filter]
            rw [hsum]
            calc ∑ y ∈ Y0 \ C', (S.filter (fun x => voAdj x y)).card
                ≤ ∑ y ∈ Y0 \ C', (C.filter (fun x => voAdj x y)).card := by
                  refine Finset.sum_le_sum fun y _ => Finset.card_le_card ?_
                  intro x hx; have hx' := Finset.mem_filter.mp hx
                  exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hx'.1).1, hx'.2⟩
              _ ≤ ∑ _y ∈ Y0 \ C', 2 := Finset.sum_le_sum fun y hy =>
                  card_neighbors_in_maxCompConic_le_two hp4 hCC' (Finset.mem_sdiff.mp hy).2
              _ = (Y0 \ C').card * 2 := by simp
              _ ≤ Y0.card * 2 := Nat.mul_le_mul_right 2 (Finset.card_le_card Finset.sdiff_subset)
              _ = 2 * Y0.card := mul_comm _ _
          calc E_ordered S Y0 ≤ (P1 ∪ P2).card := Finset.card_le_card hsub
            _ ≤ P1.card + P2.card := Finset.card_union_le _ _
            _ ≤ M * S.card + 2 * Y0.card := Nat.add_le_add hP1 hP2
        have hdisjSX : Disjoint S Xd1 := by
          rw [Finset.disjoint_left]; intro x hxS hxXd
          have hxX1 : x ∈ X1 := hunion1 ▸ Finset.mem_union_left Xr1 hxXd
          exact (Finset.mem_sdiff.mp hxX1).2 hxS
        have hcard_union : ((S ∪ Xd1).card : ℝ) = (S.card : ℝ) + (Xd1.card : ℝ) := by
          rw [Finset.card_union_of_disjoint hdisjSX, Nat.cast_add]
        have hE_union : (E_ordered (S ∪ Xd1) Y0 : ℝ) ≤ (E_ordered S Y0 : ℝ) + (E_ordered Xd1 Y0 : ℝ) := by
          exact_mod_cast E_ordered_union_left S Xd1 Y0
        have hES_r : (E_ordered S Y0 : ℝ) ≤ (M : ℝ) * (S.card : ℝ) + 2 * (Y0.card : ℝ) := by
          exact_mod_cast hES
        have h1_le : (1 : ℝ) ≤ (S.card : ℝ) / τ := (one_le_div hτ).mpr hCX
        have h2Y : 2 * (Y0.card : ℝ) ≤ 2 * ((S.card : ℝ) / τ) * (Y0.card : ℝ) := by
          have : (0 : ℝ) ≤ 2 * (Y0.card : ℝ) := by positivity
          nlinarith
        rw [hcard_union]
        have hdiv_add : ((S.card : ℝ) + (Xd1.card : ℝ)) / τ = (S.card : ℝ) / τ + (Xd1.card : ℝ) / τ := by ring
        rw [hdiv_add]
        linarith
    · refine ⟨∅, X0, Finset.disjoint_empty_left _, Finset.empty_union _, ?_,
        fun C C' h ⟨h1, h2⟩ => hex ⟨C, C', h, h1, h2⟩⟩
      simp [E_ordered]

/-- Random 2-coloring averaging: for any `X', Y' ⊆ F_p^4`, there exist disjoint `R ⊆ X'` and
`B ⊆ Y'` with `R ∪ B = X' ∪ Y'` such that at least half of the 2-rich pencils `P` with
`|P ∩ (X' ∪ Y')| = 2` meeting both `X'` and `Y'` are bichromatic (`(P ∩ R).Nonempty ∧ (P ∩ B).Nonempty`). -/
theorem exists_bichrom_partition [Fact p.Prime] (X' Y' : Finset (F4 p)) :
    ∃ R B : Finset (F4 p),
      Disjoint R B ∧ R ⊆ X' ∧ B ⊆ Y' ∧ R ∪ B = X' ∪ Y' ∧
      (Finset.univ.filter (fun P : Finset (F4 p) =>
        IsPencil P ∧ (P ∩ (X' ∪ Y')).card = 2 ∧
        (P ∩ X').Nonempty ∧ (P ∩ Y').Nonempty)).card ≤
      2 * (Finset.univ.filter (fun P : Finset (F4 p) =>
        IsPencil P ∧ (P ∩ (R ∪ B)).card = 2 ∧
        (P ∩ R).Nonempty ∧ (P ∩ B).Nonempty)).card := by
  let I := X' ∩ Y'
  let Penc := Finset.univ.filter (fun P : Finset (F4 p) =>
    IsPencil P ∧ (P ∩ (X' ∪ Y')).card = 2 ∧ (P ∩ X').Nonempty ∧ (P ∩ Y').Nonempty)
  -- For each coloring `f : I → Bool`, set `R f = (X' \ Y') ∪ {x ∈ I | f x = true}` and
  -- `B f = (Y' \ X') ∪ {x ∈ I | f x = false}`.
  let R (f : I → Bool) : Finset (F4 p) :=
    (X' \ Y') ∪ (I.attach.filter (fun x => f x = true)).image Subtype.val
  let B (f : I → Bool) : Finset (F4 p) :=
    (Y' \ X') ∪ (I.attach.filter (fun x => f x = false)).image Subtype.val
  have hdisj : ∀ f, Disjoint (R f) (B f) := by
    intro f; rw [Finset.disjoint_left]; intro x hxR hxB
    rcases Finset.mem_union.mp hxR with hx1 | hx2 <;> rcases Finset.mem_union.mp hxB with hy1 | hy2
    · exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hy1).1
    · rcases Finset.mem_image.mp hy2 with ⟨⟨y, hyI⟩, _, rfl⟩
      exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hyI).2
    · rcases Finset.mem_image.mp hx2 with ⟨⟨y, hyI⟩, _, rfl⟩
      exact (Finset.mem_sdiff.mp hy1).2 (Finset.mem_inter.mp hyI).1
    · rcases Finset.mem_image.mp hx2 with ⟨⟨y₁, hy₁⟩, h₁, rfl⟩
      rcases Finset.mem_image.mp hy2 with ⟨⟨y₂, hy₂⟩, h₂, heq⟩
      have hsub : (⟨y₁, hy₁⟩ : I) = ⟨y₂, hy₂⟩ := Subtype.ext heq.symm
      have hf1 : f ⟨y₁, hy₁⟩ = true := (Finset.mem_filter.mp h₁).2
      have hf2 : f ⟨y₂, hy₂⟩ = false := (Finset.mem_filter.mp h₂).2
      rw [hsub] at hf1; rw [hf1] at hf2; exact Bool.noConfusion hf2
  have hRsub : ∀ f, R f ⊆ X' := by
    intro f x hx
    rcases Finset.mem_union.mp hx with h1 | h2
    · exact (Finset.mem_sdiff.mp h1).1
    · rcases Finset.mem_image.mp h2 with ⟨⟨y, hyI⟩, _, rfl⟩
      exact (Finset.mem_inter.mp hyI).1
  have hBsub : ∀ f, B f ⊆ Y' := by
    intro f x hx
    rcases Finset.mem_union.mp hx with h1 | h2
    · exact (Finset.mem_sdiff.mp h1).1
    · rcases Finset.mem_image.mp h2 with ⟨⟨y, hyI⟩, _, rfl⟩
      exact (Finset.mem_inter.mp hyI).2
  have hunion : ∀ f, R f ∪ B f = X' ∪ Y' := by
    intro f; ext x; simp only [R, B, Finset.mem_union, Finset.mem_sdiff, Finset.mem_image,
      Finset.mem_filter, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ((⟨hx, _⟩ | ⟨a, ha, _, rfl⟩) | (⟨hy, _⟩ | ⟨a, ha, _, rfl⟩))
      · exact Or.inl hx
      · exact Or.inl (Finset.mem_inter.mp ha).1
      · exact Or.inr hy
      · exact Or.inr (Finset.mem_inter.mp ha).2
    · intro hxy
      by_cases hx : x ∈ X'
      · by_cases hy : x ∈ Y'
        · have hxI : x ∈ I := Finset.mem_inter.mpr ⟨hx, hy⟩
          cases hf : f ⟨x, hxI⟩
          · exact Or.inr (Or.inr ⟨x, hxI, hf, rfl⟩)
          · exact Or.inl (Or.inr ⟨x, hxI, hf, rfl⟩)
        · exact Or.inl (Or.inl ⟨hx, hy⟩)
      · exact Or.inr (Or.inl ⟨hxy.resolve_left hx, hx⟩)
  -- Double count over `f : I → Bool` and `P ∈ Penc`: each `P ∈ Penc` is bichromatic for at least
  -- half of all `f : I → Bool`!
  let Good (f : I → Bool) := Penc.filter (fun P => (P ∩ R f).Nonempty ∧ (P ∩ B f).Nonempty)
  have havg : Fintype.card (I → Bool) * Penc.card ≤ 2 * ∑ f : I → Bool, (Good f).card := by
    have hswap : (∑ f : I → Bool, (Good f).card) =
        ∑ P ∈ Penc, (Finset.univ.filter (fun f : I → Bool =>
          (P ∩ R f).Nonempty ∧ (P ∩ B f).Nonempty)).card := by
      simp only [Good, Finset.card_filter]
      rw [Finset.sum_comm]
    rw [hswap, Finset.mul_sum]
    calc Fintype.card (I → Bool) * Penc.card
        = ∑ _P ∈ Penc, Fintype.card (I → Bool) := by simp [mul_comm]
      _ ≤ ∑ P ∈ Penc, 2 * (Finset.univ.filter (fun f : I → Bool =>
            (P ∩ R f).Nonempty ∧ (P ∩ B f).Nonempty)).card := by
          refine Finset.sum_le_sum fun P hP => ?_
          have hP' := (Finset.mem_filter.mp hP).2
          obtain ⟨u, v, huv, hPeq⟩ := Finset.card_eq_two.mp hP'.2.1
          have huP : u ∈ P ∧ u ∈ X' ∪ Y' := Finset.mem_inter.mp (by rw [hPeq]; simp)
          have hvP : v ∈ P ∧ v ∈ X' ∪ Y' := Finset.mem_inter.mp (by rw [hPeq]; simp)
          -- Helper: if `z ∈ I`, flipping `f z` is an involution on `I → Bool`!
          -- Case split on whether `u ∈ I` and `v ∈ I`.
          by_cases huI : u ∈ I
          · -- Flip `f ⟨u, huI⟩`: for every `f`, at least one of `f` or `Function.update f ⟨u, huI⟩ (!f ⟨u, huI⟩)`
            -- makes `{u, v}` bichromatic!
            let flip (f : I → Bool) : I → Bool := Function.update f ⟨u, huI⟩ (!f ⟨u, huI⟩)
            have hflip_inv : Function.Involutive flip := by
              intro f; ext z; simp only [flip]
              by_cases hz : z = ⟨u, huI⟩
              · subst hz; simp
              · simp [hz]
            have hcover : ∀ f : I → Bool,
                ((P ∩ R f).Nonempty ∧ (P ∩ B f).Nonempty) ∨
                ((P ∩ R (flip f)).Nonempty ∧ (P ∩ B (flip f)).Nonempty) := by
              intro f
              -- `v` has the same color under `f` and `flip f` (since `v ≠ u`)!
              have hv_same : (v ∈ R f ↔ v ∈ R (flip f)) ∧ (v ∈ B f ↔ v ∈ B (flip f)) := by
                have hne : ∀ hvI : v ∈ I, (⟨v, hvI⟩ : I) ≠ ⟨u, huI⟩ := fun _ h =>
                  huv (congrArg Subtype.val h).symm
                simp only [R, B, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
                  Finset.mem_attach, true_and, Subtype.exists, flip]
                constructor <;> constructor <;> rintro (h | ⟨a, ha, hfa, rfl⟩)
                · exact Or.inl h
                · exact Or.inr ⟨a, ha, by simpa [hne ha] using hfa, rfl⟩
                · exact Or.inl h
                · exact Or.inr ⟨a, ha, by simpa [hne ha] using hfa, rfl⟩
                · exact Or.inl h
                · exact Or.inr ⟨a, ha, by simpa [hne ha] using hfa, rfl⟩
                · exact Or.inl h
                · exact Or.inr ⟨a, ha, by simpa [hne ha] using hfa, rfl⟩
              -- `u` lies in `R f` iff `f ⟨u, huI⟩ = true`, and in `B f` iff `f ⟨u, huI⟩ = false`!
              have hv_mem : v ∈ R f ∨ v ∈ B f := by
                have := hunion f; rw [← Finset.mem_union, this]; exact hvP.2
              rcases hv_mem with hvR | hvB
              · cases hfu : f ⟨u, huI⟩
                · left
                  exact ⟨⟨v, Finset.mem_inter.mpr ⟨hvP.1, hvR⟩⟩,
                    ⟨u, Finset.mem_inter.mpr ⟨huP.1, Finset.mem_union_right _
                      (Finset.mem_image.mpr ⟨⟨u, huI⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hfu⟩, rfl⟩)⟩⟩⟩
                · right
                  exact ⟨⟨v, Finset.mem_inter.mpr ⟨hvP.1, hv_same.1.mp hvR⟩⟩,
                    ⟨u, Finset.mem_inter.mpr ⟨huP.1, Finset.mem_union_right _
                      (Finset.mem_image.mpr ⟨⟨u, huI⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,
                        by simp [flip, hfu]⟩, rfl⟩)⟩⟩⟩
              · cases hfu : f ⟨u, huI⟩
                · right
                  exact ⟨⟨u, Finset.mem_inter.mpr ⟨huP.1, Finset.mem_union_right _
                      (Finset.mem_image.mpr ⟨⟨u, huI⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,
                        by simp [flip, hfu]⟩, rfl⟩)⟩⟩,
                    ⟨v, Finset.mem_inter.mpr ⟨hvP.1, hv_same.2.mp hvB⟩⟩⟩
                · left
                  exact ⟨⟨u, Finset.mem_inter.mpr ⟨huP.1, Finset.mem_union_right _
                      (Finset.mem_image.mpr ⟨⟨u, huI⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hfu⟩, rfl⟩)⟩⟩,
                    ⟨v, Finset.mem_inter.mpr ⟨hvP.1, hvB⟩⟩⟩
            let G := Finset.univ.filter (fun f : I → Bool => (P ∩ R f).Nonempty ∧ (P ∩ B f).Nonempty)
            have huniv_sub : (Finset.univ : Finset (I → Bool)) ⊆ G ∪ G.image flip := by
              intro f _
              rcases hcover f with h1 | h2
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
              · exact Finset.mem_union_right _ (Finset.mem_image.mpr
                  ⟨flip f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, hflip_inv f⟩)
            calc Fintype.card (I → Bool)
                = (Finset.univ : Finset (I → Bool)).card := rfl
              _ ≤ (G ∪ G.image flip).card := Finset.card_le_card huniv_sub
              _ ≤ G.card + (G.image flip).card := Finset.card_union_le _ _
              _ ≤ G.card + G.card := Nat.add_le_add_left Finset.card_image_le _
              _ = 2 * G.card := by omega
          · by_cases hvI : v ∈ I
            · -- Symmetric: flip `f ⟨v, hvI⟩`!
              let flip (f : I → Bool) : I → Bool := Function.update f ⟨v, hvI⟩ (!f ⟨v, hvI⟩)
              have hflip_inv : Function.Involutive flip := by
                intro f; ext z; simp only [flip]
                by_cases hz : z = ⟨v, hvI⟩
                · subst hz; simp
                · simp [hz]
              have hcover : ∀ f : I → Bool,
                  ((P ∩ R f).Nonempty ∧ (P ∩ B f).Nonempty) ∨
                  ((P ∩ R (flip f)).Nonempty ∧ (P ∩ B (flip f)).Nonempty) := by
                intro f
                have hu_same : (u ∈ R f ↔ u ∈ R (flip f)) ∧ (u ∈ B f ↔ u ∈ B (flip f)) := by
                  have hne : ∀ huI' : u ∈ I, (⟨u, huI'⟩ : I) ≠ ⟨v, hvI⟩ := fun huI' _ => huI huI'
                  simp only [R, B, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
                    Finset.mem_attach, true_and, Subtype.exists, flip]
                  constructor <;> constructor <;> rintro (h | ⟨a, ha, _, rfl⟩)
                  · exact Or.inl h
                  · exact absurd ha huI
                  · exact Or.inl h
                  · exact absurd ha huI
                  · exact Or.inl h
                  · exact absurd ha huI
                  · exact Or.inl h
                  · exact absurd ha huI
                have hu_mem : u ∈ R f ∨ u ∈ B f := by
                  have := hunion f; rw [← Finset.mem_union, this]; exact huP.2
                rcases hu_mem with huR | huB
                · cases hfv : f ⟨v, hvI⟩
                  · left
                    exact ⟨⟨u, Finset.mem_inter.mpr ⟨huP.1, huR⟩⟩,
                      ⟨v, Finset.mem_inter.mpr ⟨hvP.1, Finset.mem_union_right _
                        (Finset.mem_image.mpr ⟨⟨v, hvI⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hfv⟩, rfl⟩)⟩⟩⟩
                  · right
                    exact ⟨⟨u, Finset.mem_inter.mpr ⟨huP.1, hu_same.1.mp huR⟩⟩,
                      ⟨v, Finset.mem_inter.mpr ⟨hvP.1, Finset.mem_union_right _
                        (Finset.mem_image.mpr ⟨⟨v, hvI⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,
                          by simp [flip, hfv]⟩, rfl⟩)⟩⟩⟩
                · cases hfv : f ⟨v, hvI⟩
                  · right
                    exact ⟨⟨v, Finset.mem_inter.mpr ⟨hvP.1, Finset.mem_union_right _
                        (Finset.mem_image.mpr ⟨⟨v, hvI⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,
                          by simp [flip, hfv]⟩, rfl⟩)⟩⟩,
                      ⟨u, Finset.mem_inter.mpr ⟨huP.1, hu_same.2.mp huB⟩⟩⟩
                  · left
                    exact ⟨⟨v, Finset.mem_inter.mpr ⟨hvP.1, Finset.mem_union_right _
                        (Finset.mem_image.mpr ⟨⟨v, hvI⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hfv⟩, rfl⟩)⟩⟩,
                      ⟨u, Finset.mem_inter.mpr ⟨huP.1, huB⟩⟩⟩
              let G := Finset.univ.filter (fun f : I → Bool => (P ∩ R f).Nonempty ∧ (P ∩ B f).Nonempty)
              have huniv_sub : (Finset.univ : Finset (I → Bool)) ⊆ G ∪ G.image flip := by
                intro f _
                rcases hcover f with h1 | h2
                · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
                · exact Finset.mem_union_right _ (Finset.mem_image.mpr
                    ⟨flip f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, hflip_inv f⟩)
              calc Fintype.card (I → Bool)
                  = (Finset.univ : Finset (I → Bool)).card := rfl
                _ ≤ (G ∪ G.image flip).card := Finset.card_le_card huniv_sub
                _ ≤ G.card + (G.image flip).card := Finset.card_union_le _ _
                _ ≤ G.card + G.card := Nat.add_le_add_left Finset.card_image_le _
                _ = 2 * G.card := by omega
            · -- Neither `u` nor `v` is in `I = X' ∩ Y'`: ALWAYS bichromatic for every `f`!
              have hall : ∀ f : I → Bool, (P ∩ R f).Nonempty ∧ (P ∩ B f).Nonempty := by
                intro f
                rcases hP'.2.2.1 with ⟨x, hx⟩
                rcases hP'.2.2.2 with ⟨y, hy⟩
                have hx_mem : x ∈ P ∩ (X' ∪ Y') :=
                  Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, Finset.mem_union_left _ (Finset.mem_inter.mp hx).2⟩
                have hy_mem : y ∈ P ∩ (X' ∪ Y') :=
                  Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy).1, Finset.mem_union_right _ (Finset.mem_inter.mp hy).2⟩
                rw [hPeq] at hx_mem hy_mem
                have hxI : x ∉ I := by
                  rcases Finset.mem_insert.mp hx_mem with rfl | h
                  · exact huI
                  · rw [Finset.mem_singleton.mp h]; exact hvI
                have hyI : y ∉ I := by
                  rcases Finset.mem_insert.mp hy_mem with rfl | h
                  · exact huI
                  · rw [Finset.mem_singleton.mp h]; exact hvI
                have hxR : x ∈ R f := Finset.mem_union_left _
                  (Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx).2, fun hy' =>
                    hxI (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).2, hy'⟩)⟩)
                have hyB : y ∈ B f := Finset.mem_union_left _
                  (Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hy).2, fun hx' =>
                    hyI (Finset.mem_inter.mpr ⟨hx', (Finset.mem_inter.mp hy).2⟩)⟩)
                exact ⟨⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hxR⟩⟩,
                  ⟨y, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy).1, hyB⟩⟩⟩
              have hfull : (Finset.univ.filter (fun f : I → Bool =>
                  (P ∩ R f).Nonempty ∧ (P ∩ B f).Nonempty)).card = Fintype.card (I → Bool) := by
                have : Finset.univ.filter (fun f : I → Bool =>
                    (P ∩ R f).Nonempty ∧ (P ∩ B f).Nonempty) = Finset.univ := by
                  ext f; simp [hall f]
                rw [this, Finset.card_univ]
              rw [hfull]; omega
  -- By averaging, some `f : I → Bool` satisfies `Penc.card ≤ 2 * (Good f).card`!
  have hex_f : ∃ f : I → Bool, Penc.card ≤ 2 * (Good f).card := by
    by_contra hall; push Not at hall
    have hlt : 2 * ∑ f : I → Bool, (Good f).card < Fintype.card (I → Bool) * Penc.card := by
      rw [Finset.mul_sum]
      calc ∑ f : I → Bool, 2 * (Good f).card
          < ∑ _f : I → Bool, Penc.card := by
            refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun f _ => hall f
        _ = Fintype.card (I → Bool) * Penc.card := by simp
    omega
  rcases hex_f with ⟨f, hf⟩
  refine ⟨R f, B f, hdisj f, hRsub f, hBsub f, hunion f, ?_⟩
  have hGood_sub : Good f ⊆ Finset.univ.filter (fun P : Finset (F4 p) =>
      IsPencil P ∧ (P ∩ (R f ∪ B f)).card = 2 ∧ (P ∩ R f).Nonempty ∧ (P ∩ B f).Nonempty) := by
    intro P hP
    have h1 := Finset.mem_filter.mp hP
    have h2 := (Finset.mem_filter.mp h1.1).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.1, by rw [hunion f]; exact h2.2.1, h1.2.1, h1.2.2⟩
  exact hf.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card hGood_sub))

/-- Parallel (non-finite) pencils meeting a set `R` in at least 1 point number at most `|R|`,
because distinct parallel pencils are disjoint (each line `ℓ_u` has a unique direction `(b₀, ω)`). -/
theorem card_parallel_pencils_meeting_le [Fact p.Prime] (hp4 : p % 4 = 3) (R : Finset (F4 p)) :
    (Finset.univ.filter (fun P : Finset (F4 p) =>
      IsPencil P ∧ ¬ IsFinitePencil P ∧ (P ∩ R).Nonempty)).card ≤ R.card := by
  let Par := Finset.univ.filter (fun P : Finset (F4 p) =>
    IsPencil P ∧ ¬ IsFinitePencil P ∧ (P ∩ R).Nonempty)
  -- Pick a representative `r(P) ∈ P ∩ R` for each `P ∈ Par`.
  -- If `r(P₁) = r(P₂) = u`, then every `v₁ ∈ P₁` and `v₂ ∈ P₂` has the same `(b₀, ω)` as `u`!
  -- Wait: `heisB0 u = heisB0 v ∧ heisOmega u = heisOmega v` means `v - u = (0, 0, t, t)` for some `t ∈ F_p`,
  -- so there is a UNIQUE parallel pencil through `u`!
  have hunique_par : ∀ P₁ P₂ : Finset (F4 p), IsPencil P₁ → ¬ IsFinitePencil P₁ →
      IsPencil P₂ → ¬ IsFinitePencil P₂ → ∀ u, u ∈ P₁ → u ∈ P₂ → P₁ = P₂ := by
    intro P₁ P₂ hP₁ hnf₁ hP₂ hnf₂ u hu₁ hu₂
    have hdir : ∀ (P : Finset (F4 p)), IsPencil P → ¬ IsFinitePencil P → u ∈ P →
        P = Finset.univ.image (fun t : ZMod p => u + t • ![0, 0, 1, 1]) := by
      intro P hP hnf huP
      rcases hP with ⟨u₀, d, hd0, hQd, rfl⟩
      have h2 := two_ne_zero_zmod hp4
      -- Since `u ∈ P`, `u = u₀ + t₀ • d`, and `u + d ∈ P` has same `(b₀, ω)` as `u`!
      rcases Finset.mem_image.mp huP with ⟨t₀, _, rfl⟩
      have hv_mem : u₀ + (t₀ + 1) • d ∈ Finset.univ.image (fun t : ZMod p => u₀ + t • d) :=
        Finset.mem_image.mpr ⟨t₀ + 1, Finset.mem_univ _, rfl⟩
      have hsame : heisB0 (u₀ + t₀ • d) = heisB0 (u₀ + (t₀ + 1) • d) ∧
          heisOmega (u₀ + t₀ • d) = heisOmega (u₀ + (t₀ + 1) • d) := by
        by_contra hne; exact hnf ⟨_, huP, _, hv_mem, hne⟩
      have hd0_eq : d 0 = 0 := by
        have := congrArg Fp2.re hsame.2
        simp only [heisOmega, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
        linear_combination this
      have hd1_eq : d 1 = 0 := by
        have := congrArg Fp2.im hsame.2
        simp only [heisOmega, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
        linear_combination this
      have hd23 : d 2 = d 3 := by
        have := hsame.1
        simp only [heisB0, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
        linear_combination this
      have hd3_ne : d 3 ≠ 0 := by
        intro h3; apply hd0; ext i; fin_cases i
        · exact hd0_eq
        · exact hd1_eq
        · change d 2 = 0; rw [hd23, h3]
        · exact h3
      have hd_eq : d = d 3 • ![0, 0, 1, 1] := by
        ext i; fin_cases i
        · simp [hd0_eq]
        · simp [hd1_eq]
        · simp [hd23]
        · simp
      ext w
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨t, rfl⟩
        refine ⟨(t - t₀) * d 3, ?_⟩
        generalize hc : d 3 = c at hd_eq
        rw [hd_eq, smul_smul, smul_smul, add_assoc, ← add_smul]; congr 2; ring
      · rintro ⟨s, rfl⟩
        refine ⟨t₀ + s * (d 3)⁻¹, ?_⟩
        have hinv : d 3 * (d 3)⁻¹ = 1 := mul_inv_cancel₀ hd3_ne
        generalize hc : d 3 = c at hd_eq hinv
        rw [hd_eq, smul_smul, smul_smul, add_assoc, ← add_smul]; congr 2; linear_combination s * hinv
    exact (hdir P₁ hP₁ hnf₁ hu₁).trans (hdir P₂ hP₂ hnf₂ hu₂).symm
  -- Inject `Par` into `R` by picking an element of `P ∩ R`!
  let pick : Finset (F4 p) → F4 p := fun P =>
    if h : (P ∩ R).Nonempty then h.choose else 0
  refine Finset.card_le_card_of_injOn pick ?_ ?_
  · intro P hP
    have hne := (Finset.mem_filter.mp hP).2.2.2
    simp only [pick, dif_pos hne]
    exact (Finset.mem_inter.mp hne.choose_spec).2
  · intro P₁ hP₁ P₂ hP₂ heq
    have h1 := (Finset.mem_filter.mp hP₁).2
    have h2 := (Finset.mem_filter.mp hP₂).2
    simp only [pick, dif_pos h1.2.2, dif_pos h2.2.2] at heq
    have hu1 : h1.2.2.choose ∈ P₁ := (Finset.mem_inter.mp h1.2.2.choose_spec).1
    have hu2 : h1.2.2.choose ∈ P₂ := heq ▸ (Finset.mem_inter.mp h2.2.2.choose_spec).1
    exact hunique_par P₁ P₂ h1.1 h1.2.1 h2.1 h2.2.1 _ hu1 hu2

end PeelingAndColoring

section Lemma3

variable {p : ℕ}

private lemma sum_biUnion_le_sum_nonneg {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (f : ι → Finset α) (g : α → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ∑ x ∈ s.biUnion f, g x ≤ ∑ i ∈ s, ∑ x ∈ f i, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h := Finset.sum_union_inter (s₁ := f a) (s₂ := s.biUnion f) (f := g)
    have hnn : 0 ≤ ∑ x ∈ f a ∩ s.biUnion f, g x := Finset.sum_nonneg fun x _ => hg x
    linarith

/-- Dyadic summation of Zahl Thm. 1.8: for any `U ⊆ F_p^4` with `|U| ≤ p^2`,
`∑_{r_P(U) ≥ 3} r_P(U) ≤ 10 C_Z |U|^{3/2}` (and `∑_{r_P(U) ≥ 3} 1 ≤ C_Z (|U|/3)^{3/2}`). -/
theorem sum_ge3_pencil_occupancies_le [Fact p.Prime] (hz18 : ZahlThm18 p)
    (U : Finset (F4 p)) (hU : U.card ≤ p ^ 2) :
    (∑ P ∈ Finset.univ.filter (fun P : Finset (F4 p) => IsPencil P ∧ 3 ≤ (P ∩ U).card),
      ((P ∩ U).card : ℝ)) ≤ 10 * hz18.C_Z * ((U.card : ℝ) ^ ((3 : ℝ) / 2)) := by
  by_cases hU0 : U.card = 0
  · have hfilt : Finset.univ.filter (fun P : Finset (F4 p) => IsPencil P ∧ 3 ≤ (P ∩ U).card) = ∅ := by
      ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨_, h3⟩
      have : (P ∩ U).card ≤ U.card := Finset.card_le_card Finset.inter_subset_right
      omega
    rw [hfilt, Finset.sum_empty]
    have := le_of_lt hz18.hCZ_pos
    positivity
  · -- Dyadic scales `h_j = 3 * 2^j` for `j ∈ Finset.range (U.card + 1)`.
    let All3 := Finset.univ.filter (fun P : Finset (F4 p) => IsPencil P ∧ 3 ≤ (P ∩ U).card)
    let Dyad (j : ℕ) := Finset.univ.filter (fun P : Finset (F4 p) =>
      IsPencil P ∧ 3 * 2 ^ j ≤ (P ∩ U).card ∧ (P ∩ U).card < 3 * 2 ^ (j + 1))
    let Rich (h : ℕ) := Finset.univ.filter (fun P : Finset (F4 p) => IsPencil P ∧ h ≤ (P ∩ U).card)
    have hcover : All3 ⊆ (Finset.range (U.card + 1)).biUnion Dyad := by
      intro P hP
      have hP' := (Finset.mem_filter.mp hP).2
      have hleU : (P ∩ U).card ≤ U.card := Finset.card_le_card Finset.inter_subset_right
      let j := Nat.log 2 ((P ∩ U).card / 3)
      have hdiv1 : 1 ≤ (P ∩ U).card / 3 := Nat.div_pos hP'.2 (by norm_num)
      have hj_lo : 2 ^ j ≤ (P ∩ U).card / 3 := Nat.pow_log_le_self 2 (by omega)
      have hj_hi : (P ∩ U).card / 3 < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      have hj_lt : j < U.card + 1 := by
        have h1 : j < 2 ^ j := Nat.lt_two_pow_self
        omega
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP'.1, by omega, by omega⟩⟩
    have hsum_le : (∑ P ∈ All3, ((P ∩ U).card : ℝ)) ≤
        ∑ j ∈ Finset.range (U.card + 1), (3 * (2 : ℝ) ^ (j + 1)) * ((Rich (3 * 2 ^ j)).card : ℝ) := by
      calc (∑ P ∈ All3, ((P ∩ U).card : ℝ))
          ≤ ∑ P ∈ (Finset.range (U.card + 1)).biUnion Dyad, ((P ∩ U).card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => Nat.cast_nonneg _
        _ ≤ ∑ j ∈ Finset.range (U.card + 1), ∑ P ∈ Dyad j, ((P ∩ U).card : ℝ) :=
            sum_biUnion_le_sum_nonneg _ _ _ (fun _ => Nat.cast_nonneg _)
        _ ≤ ∑ j ∈ Finset.range (U.card + 1), (3 * (2 : ℝ) ^ (j + 1)) * ((Rich (3 * 2 ^ j)).card : ℝ) := by
            refine Finset.sum_le_sum fun j _ => ?_
            calc (∑ P ∈ Dyad j, ((P ∩ U).card : ℝ))
                ≤ ∑ _P ∈ Dyad j, (3 * (2 : ℝ) ^ (j + 1)) := by
                  refine Finset.sum_le_sum fun P hP => ?_
                  have hlt := (Finset.mem_filter.mp hP).2.2.2
                  have hlt' : ((P ∩ U).card : ℝ) ≤ ((3 * 2 ^ (j + 1) : ℕ) : ℝ) := by
                    exact_mod_cast le_of_lt hlt
                  simpa using hlt'
              _ = ((Dyad j).card : ℝ) * (3 * (2 : ℝ) ^ (j + 1)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ((Rich (3 * 2 ^ j)).card : ℝ) * (3 * (2 : ℝ) ^ (j + 1)) := by
                  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                  have hsub_dr : Dyad j ⊆ Rich (3 * 2 ^ j) := fun P hP =>
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hP).2.1,
                      (Finset.mem_filter.mp hP).2.2.1⟩
                  exact_mod_cast Finset.card_le_card hsub_dr
              _ = (3 * (2 : ℝ) ^ (j + 1)) * ((Rich (3 * 2 ^ j)).card : ℝ) := mul_comm _ _
    -- Apply `hz18.rich_pencils_le` at each scale `3 * 2^j`:
    -- `(3 * 2^(j+1)) * C_Z * (U / (3 * 2^j))^{3/2} = (2 / √3) * C_Z * U^{3/2} * (2^{-1/2})^j`.
    have hterm : ∀ j : ℕ,
        (3 * (2 : ℝ) ^ (j + 1)) * ((Rich (3 * 2 ^ j)).card : ℝ) ≤
        (2 / Real.sqrt 3) * hz18.C_Z * ((U.card : ℝ) ^ ((3 : ℝ) / 2)) * ((Real.sqrt 2)⁻¹) ^ j := by
      intro j
      have h3le : 3 ≤ 3 * 2 ^ j := Nat.le_mul_of_pos_right 3 (by positivity)
      have hz := hz18.rich_pencils_le U (3 * 2 ^ j) hU h3le
      have hpos : (0 : ℝ) < (3 * (2 : ℝ) ^ j) := by positivity
      have hrpow_div : ((U.card : ℝ) / ((3 * 2 ^ j : ℕ) : ℝ)) ^ ((3 : ℝ) / 2) =
          ((U.card : ℝ) ^ ((3 : ℝ) / 2)) / ((3 * (2 : ℝ) ^ j) ^ ((3 : ℝ) / 2)) := by
        rw [Real.div_rpow (Nat.cast_nonneg _) (by positivity)]; push_cast; rfl
      have hpow_32 : (3 * (2 : ℝ) ^ j) ^ ((3 : ℝ) / 2) =
          (3 * (2 : ℝ) ^ j) * Real.sqrt (3 * (2 : ℝ) ^ j) := by
        rw [show ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one,
          Real.sqrt_eq_rpow]
      have hsqrt_prod : Real.sqrt (3 * (2 : ℝ) ^ j) = Real.sqrt 3 * (Real.sqrt 2) ^ j := by
        rw [Real.sqrt_mul (by norm_num)]
        congr 1
        have hsq2_pow : ∀ n : ℕ, Real.sqrt ((2 : ℝ) ^ n) = (Real.sqrt 2) ^ n := by
          intro n
          induction n with
          | zero => simp
          | succ k ih => rw [pow_succ, pow_succ, Real.sqrt_mul (by positivity), ih]
        exact hsq2_pow j
      calc (3 * (2 : ℝ) ^ (j + 1)) * ((Rich (3 * 2 ^ j)).card : ℝ)
          ≤ (3 * (2 : ℝ) ^ (j + 1)) * (hz18.C_Z * ((U.card : ℝ) / ((3 * 2 ^ j : ℕ) : ℝ)) ^ ((3 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hz (by positivity)
        _ = (2 / Real.sqrt 3) * hz18.C_Z * ((U.card : ℝ) ^ ((3 : ℝ) / 2)) * ((Real.sqrt 2)⁻¹) ^ j := by
            rw [hrpow_div, hpow_32, hsqrt_prod, inv_pow, pow_succ]
            have hsq3 : Real.sqrt 3 ≠ 0 := by positivity
            have hsq2 : (Real.sqrt 2) ^ j ≠ 0 := by positivity
            have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
            field_simp [hsq3, hsq2, h2j]
    -- Geometric series `∑_{j=0}^{N} (1/√2)^j < 1 / (1 - 1/√2) = 2 + √2 < 4`, and `(2/√3) * 4 < 10`.
    have hgeom : (∑ j ∈ Finset.range (U.card + 1), ((Real.sqrt 2)⁻¹) ^ j) ≤ 4 := by
      have hr_lt : (Real.sqrt 2)⁻¹ < 1 := by
        rw [inv_lt_one_iff₀]; right
        have : (1 : ℝ) ^ 2 < (Real.sqrt 2) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg 2]
      have hsum_g := geom_sum_eq (ne_of_lt hr_lt) (U.card + 1)
      rw [hsum_g]
      have hden_pos : 0 < 1 - (Real.sqrt 2)⁻¹ := by linarith
      have hnum_le : 1 - ((Real.sqrt 2)⁻¹) ^ (U.card + 1) ≤ 1 := by
        have : 0 ≤ ((Real.sqrt 2)⁻¹) ^ (U.card + 1) := by positivity
        linarith
      have hfrac : (1 - ((Real.sqrt 2)⁻¹) ^ (U.card + 1)) / (1 - (Real.sqrt 2)⁻¹) ≤
          1 / (1 - (Real.sqrt 2)⁻¹) := div_le_div_of_nonneg_right hnum_le (le_of_lt hden_pos)
      have hflip : ((Real.sqrt 2)⁻¹ ^ (U.card + 1) - 1) / ((Real.sqrt 2)⁻¹ - 1) =
          (1 - ((Real.sqrt 2)⁻¹) ^ (U.card + 1)) / (1 - (Real.sqrt 2)⁻¹) := by
        rw [← neg_div_neg_eq]; congr 1 <;> ring
      rw [hflip]
      refine hfrac.trans ?_
      rw [div_le_iff₀ hden_pos]
      -- `1 ≤ 4 * (1 - 1/√2) ↔ 4/√2 ≤ 3 ↔ 16/2 ≤ 9 ↔ 8 ≤ 9`!
      have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have h4_le : 4 / Real.sqrt 2 ≤ 3 := by
        rw [div_le_iff₀ hsqrt2_pos]; nlinarith
      have : 4 * (1 - (Real.sqrt 2)⁻¹) = 4 - 4 / Real.sqrt 2 := by ring
      linarith
    have hconst : (2 / Real.sqrt 3) * 4 ≤ 10 := by
      have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have : (2 / Real.sqrt 3) * 4 = 8 / Real.sqrt 3 := by ring
      rw [this, div_le_iff₀ hsqrt3_pos]
      nlinarith
    calc (∑ P ∈ All3, ((P ∩ U).card : ℝ))
        ≤ ∑ j ∈ Finset.range (U.card + 1), (3 * (2 : ℝ) ^ (j + 1)) * ((Rich (3 * 2 ^ j)).card : ℝ) := hsum_le
      _ ≤ ∑ j ∈ Finset.range (U.card + 1),
            (2 / Real.sqrt 3) * hz18.C_Z * ((U.card : ℝ) ^ ((3 : ℝ) / 2)) * ((Real.sqrt 2)⁻¹) ^ j :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = ((2 / Real.sqrt 3) * hz18.C_Z * ((U.card : ℝ) ^ ((3 : ℝ) / 2))) *
            ∑ j ∈ Finset.range (U.card + 1), ((Real.sqrt 2)⁻¹) ^ j := by rw [← Finset.mul_sum]
      _ ≤ ((2 / Real.sqrt 3) * hz18.C_Z * ((U.card : ℝ) ^ ((3 : ℝ) / 2))) * 4 :=
          mul_le_mul_of_nonneg_left hgeom (by positivity [hz18.hCZ_pos])
      _ = ((2 / Real.sqrt 3) * 4) * hz18.C_Z * ((U.card : ℝ) ^ ((3 : ℝ) / 2)) := by ring
      _ ≤ 10 * hz18.C_Z * ((U.card : ℝ) ^ ((3 : ℝ) / 2)) := by
          have hnn : 0 ≤ hz18.C_Z * ((U.card : ℝ) ^ ((3 : ℝ) / 2)) := by positivity [hz18.hCZ_pos]
          nlinarith

/-- Partitioning a finite set `S` into `q` pieces of size `≤ m` whenever `S.card ≤ q * m`. -/
lemma exists_finset_partition_le {α : Type*} [DecidableEq α] (S : Finset α) (q m : ℕ)
    (hcard : S.card ≤ q * m) :
    ∃ pieces : Fin q → Finset α,
      (∀ i, (pieces i).card ≤ m) ∧ S ⊆ Finset.univ.biUnion pieces := by
  induction q generalizing S with
  | zero =>
    simp only [zero_mul, Nat.le_zero, Finset.card_eq_zero] at hcard
    subst hcard
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp⟩
  | succ q ih =>
    by_cases hle : S.card ≤ m
    · refine ⟨fun i => if i = 0 then S else ∅, ?_, ?_⟩
      · intro i; dsimp only; split_ifs <;> simp [hle]
      · intro x hx; exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, by simpa using hx⟩
    · push Not at hle
      obtain ⟨A, hAS, hAcard⟩ := Finset.exists_subset_card_eq (le_of_lt hle)
      have hrem : (S \ A).card ≤ q * m := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAS, hAcard]
        have : (q + 1) * m = q * m + m := by ring
        omega
      obtain ⟨rest, hrest_card, hrest_cov⟩ := ih (S \ A) hrem
      refine ⟨Fin.cons A rest, ?_, ?_⟩
      · intro i; refine Fin.cases ?_ ?_ i
        · simp [hAcard]
        · intro j; simpa using hrest_card j
      · intro x hx
        by_cases hxA : x ∈ A
        · exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, by simpa using hxA⟩
        · have hx' := hrest_cov (Finset.mem_sdiff.mpr ⟨hx, hxA⟩)
          rcases Finset.mem_biUnion.mp hx' with ⟨j, _, hxj⟩
          exact Finset.mem_biUnion.mpr ⟨j.succ, Finset.mem_univ _, by simpa using hxj⟩

set_option maxHeartbeats 400000 in
/-- Lemma 3 (`asymmetric_conic_peeling`):
Let `X, Y ⊆ V'_T` be nonempty with `|X| ≤ a`, `|Y| ≤ b`, and `1 ≤ a ≤ b ≤ p^2`. Then
`E_low(X, Y) ≤ C_peel * (b √a + L a)`, where `C_peel` depends only on `C_Z` and `C_1`. -/
theorem asymmetric_conic_peeling [Fact p.Prime] (hp4 : p % 4 = 3)
    (N : AnisotropicCubic p) (T : Finset (ZMod p)) (hT : T.Nonempty)
    (hz18 : ZahlThm18 p) (hz32 : ZahlLem32 p)
    (X Y : Finset (F4 p)) {a b : ℕ}
    (hX_sub : X ⊆ VPrimeT N T) (hY_sub : Y ⊆ VPrimeT N T)
    (hXa : X.card ≤ a) (hYb : Y.card ≤ b) (hab : a ≤ b) (hbp2 : b ≤ p ^ 2) :
    (E_low X Y : ℝ) ≤
      (120 * hz18.C_Z + 24 * hz32.C_1 ^ 2 + 18) *
        ((b : ℝ) * Real.sqrt (a : ℝ) + (T.card : ℝ) * (a : ℝ)) := by
  -- Reduce to `X₀, Y₀` with `a₀ = |X₀| ≤ b₀ = |Y₀|`, `a₀ ≤ a`, `b₀ ≤ b`.
  have hmain : ∀ (X0 Y0 : Finset (F4 p)),
      X0 ⊆ VPrimeT N T → Y0 ⊆ VPrimeT N T →
      X0.card ≤ Y0.card → Y0.card ≤ p ^ 2 →
      (E_low X0 Y0 : ℝ) ≤
        (120 * hz18.C_Z + 24 * hz32.C_1 ^ 2 + 18) *
          ((Y0.card : ℝ) * Real.sqrt (X0.card : ℝ) + (T.card : ℝ) * (X0.card : ℝ)) := by
    intro X0 Y0 hX0 hY0 hle hY0p2
    set a0 := X0.card
    set b0 := Y0.card
    by_cases ha9 : a0 < 9
    · -- Trivial bound `E_low(X0, Y0) ≤ a0 * b0 ≤ 3 b0 √a0`.
      have htriv : E_low X0 Y0 ≤ a0 * b0 := (E_low_le_E_ordered X0 Y0).trans (E_ordered_le_mul X0 Y0)
      have ha_sqrt : (a0 : ℝ) ≤ 3 * Real.sqrt (a0 : ℝ) := by
        have hle8 : (a0 : ℝ) ≤ 9 := by exact_mod_cast le_of_lt ha9
        have hsq : (a0 : ℝ) ^ 2 ≤ (3 * Real.sqrt (a0 : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; nlinarith
        nlinarith [Real.sqrt_nonneg (a0 : ℝ), Nat.cast_nonneg (α := ℝ) a0]
      have h1 : (E_low X0 Y0 : ℝ) ≤ 3 * ((b0 : ℝ) * Real.sqrt (a0 : ℝ)) := by
        have htriv_r : (E_low X0 Y0 : ℝ) ≤ (a0 : ℝ) * (b0 : ℝ) := by exact_mod_cast htriv
        nlinarith [Nat.cast_nonneg (α := ℝ) b0]
      have hC_ge : (3 : ℝ) ≤ 120 * hz18.C_Z + 24 * hz32.C_1 ^ 2 + 18 := by
        have := hz18.hCZ_pos; have := hz32.hC1_ge; nlinarith
      have hnn1 : 0 ≤ (b0 : ℝ) * Real.sqrt (a0 : ℝ) := by positivity
      have hnn2 : 0 ≤ (T.card : ℝ) * (a0 : ℝ) := by positivity
      nlinarith
    · push Not at ha9
      have ha0_pos : (0 : ℝ) < (a0 : ℝ) := by exact_mod_cast (by omega : 0 < a0)
      have hsqa_ge3 : 3 ≤ Real.sqrt (a0 : ℝ) := by
        have : (9 : ℝ) ≤ (a0 : ℝ) := by exact_mod_cast ha9
        have h1 : Real.sqrt 9 ≤ Real.sqrt (a0 : ℝ) := Real.sqrt_le_sqrt this
        have h9 : Real.sqrt 9 = 3 := by
          rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        linarith
      -- Step 1: Global complementary-conic peeling from `X0` at threshold `τ = √a0`, `M = 6 L`.
      have hM : ∀ C C' : Finset (F4 p), IsMaxCompConic C C' → (C' ∩ Y0).card ≤ 6 * T.card := by
        intro C C' hCC'
        calc (C' ∩ Y0).card ≤ (C' ∩ VPrimeT N T).card :=
              Finset.card_le_card (Finset.inter_subset_inter_left hY0)
          _ ≤ 6 * T.card := card_maxCompConic_inter_VPrimeT_le hp4 N T hT hCC'
      obtain ⟨X_del, X_rem, hdisj, hunion, hEdel, hrem_free⟩ :=
        conic_peeling_decomp hp4 X0 Y0 (M := 6 * T.card) (τ := Real.sqrt (a0 : ℝ))
          (Real.sqrt_pos.mpr ha0_pos) hM
      have hEdel_bound : (E_ordered X_del Y0 : ℝ) ≤
          6 * (T.card : ℝ) * (a0 : ℝ) + 2 * (b0 : ℝ) * Real.sqrt (a0 : ℝ) := by
        have hXd_le : (X_del.card : ℝ) ≤ (a0 : ℝ) := by
          exact_mod_cast Finset.card_le_card (hunion ▸ Finset.subset_union_left)
        have hdiv_le : (X_del.card : ℝ) / Real.sqrt (a0 : ℝ) ≤ Real.sqrt (a0 : ℝ) := by
          rw [div_le_iff₀ (Real.sqrt_pos.mpr ha0_pos), Real.mul_self_sqrt (le_of_lt ha0_pos)]
          exact hXd_le
        have h1 : ((6 * T.card : ℕ) : ℝ) * (X_del.card : ℝ) ≤ 6 * (T.card : ℝ) * (a0 : ℝ) := by
          push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) T.card]
        have h2 : 2 * ((X_del.card : ℝ) / Real.sqrt (a0 : ℝ)) * (b0 : ℝ) ≤
            2 * (b0 : ℝ) * Real.sqrt (a0 : ℝ) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) b0]
        linarith
      -- Step 2: Partition `X_rem` into 2 pieces of size `≤ ⌈a0/2⌉` and `Y0` into
      -- `q = ⌈b0 / ⌊a0/2⌋⌉ ≤ 3 b0 / a0` pieces of size `≤ ⌊a0/2⌋`.
      let mX := (a0 + 1) / 2
      let mY := a0 / 2
      have hmY_pos : 0 < mY := by omega
      let qY := (b0 + mY - 1) / mY
      have hqY_bound : (qY : ℝ) ≤ 3 * (b0 : ℝ) / (a0 : ℝ) := by
        -- For `b0 ≥ a0 ≥ 9`: `qY * a0 ≤ 3 * b0`!
        have hnat : qY * a0 ≤ 3 * b0 := by
          have hq_le : qY ≤ (b0 + mY - 1) / mY := le_rfl
          have hmul : qY * mY ≤ b0 + mY - 1 := Nat.div_mul_le_self _ _
          have h2mY : 2 * mY + 1 ≥ a0 := by omega
          have hmY_ge4 : 4 ≤ mY := by omega
          -- `qY * a0 ≤ qY * (2 * mY + 1) = 2 * (qY * mY) + qY ≤ 2 * (b0 + mY - 1) + (b0 + mY - 1) / 4`.
          -- Even simpler: `4 * (qY * mY) ≤ 4 * (b0 + mY - 1)` and `a0 * 4 ≤ 9 * mY` (since `a0 ≤ 2 mY + 1` and `mY ≥ 4 ⇒ 4(2 mY + 1) = 8 mY + 4 ≤ 9 mY`)!
          have ha_mY : 4 * a0 ≤ 9 * mY := by omega
          have hq_mY : qY * (9 * mY) ≤ 9 * (b0 + mY - 1) := by
            calc qY * (9 * mY) = 9 * (qY * mY) := by ring
              _ ≤ 9 * (b0 + mY - 1) := Nat.mul_le_mul_left 9 hmul
          have h1 : 4 * (qY * a0) ≤ 9 * (b0 + mY - 1) := by
            calc 4 * (qY * a0) = qY * (4 * a0) := by ring
              _ ≤ qY * (9 * mY) := Nat.mul_le_mul_left qY ha_mY
              _ ≤ 9 * (b0 + mY - 1) := hq_mY
          -- `9 * (b0 + mY - 1) ≤ 9 * b0 + 9 * (b0 / 2) ≤ 12 * b0`? Wait: `mY ≤ b0 / 2`, so `9 * mY ≤ 9 * b0 / 2`,
          -- `9 * b0 + 9 * mY - 9 ≤ 13.5 * b0` — oh! For `a0 = b0 = 9`, `mY = 4`, `qY = 3`, `qY * a0 = 27 = 3 * 9`!
          -- So `4 * (qY * a0)` was slightly loose; instead use `qY ≤ (b0 + mY - 1) / mY` directly:
          -- If `qY ≤ 3`: `qY * a0 ≤ 3 * a0 ≤ 3 * b0`!
          -- If `qY ≥ 4`: `qY * mY ≤ b0 + mY - 1` gives `(qY - 1) * mY < b0`, so `qY * a0 ≤ (9/4) * qY * mY ≤ (9/4) * (4/3) * (qY - 1) * mY = 3 * (qY - 1) * mY < 3 * b0`!!
          by_cases hq3 : qY ≤ 3
          · calc qY * a0 ≤ 3 * a0 := Nat.mul_le_mul_right a0 hq3
              _ ≤ 3 * b0 := Nat.mul_le_mul_left 3 hle
          · push Not at hq3
            have hq_sub : (qY - 1) * mY ≤ b0 := by
              have h1 : qY * mY = (qY - 1) * mY + mY := by
                have : qY = (qY - 1) + 1 := by omega
                nth_rw 1 [this]; ring
              omega
            have hstep : 3 * qY ≤ 4 * (qY - 1) := by omega
            have h1 : 4 * (qY * a0) ≤ 9 * (qY * mY) := by
              calc 4 * (qY * a0) = qY * (4 * a0) := by ring
                _ ≤ qY * (9 * mY) := Nat.mul_le_mul_left qY ha_mY
                _ = 9 * (qY * mY) := by ring
            have h2 : 3 * (qY * mY) ≤ 4 * ((qY - 1) * mY) := by
              calc 3 * (qY * mY) = (3 * qY) * mY := by ring
                _ ≤ (4 * (qY - 1)) * mY := Nat.mul_le_mul_right mY hstep
                _ = 4 * ((qY - 1) * mY) := by ring
            have h3 : 4 * (qY * a0) ≤ 12 * b0 := by omega
            omega
        rw [le_div_iff₀ ha0_pos]
        exact_mod_cast hnat
      have hXrem_le : X_rem.card ≤ 2 * mX := by
        have : X_rem.card ≤ a0 := Finset.card_le_card (hunion ▸ Finset.subset_union_right)
        omega
      have hY0_le : Y0.card ≤ qY * mY := by
        have h1 : b0 + mY - 1 < qY * mY + mY := Nat.lt_div_mul_add hmY_pos
        omega
      obtain ⟨pX, hpX_card, hpX_cov⟩ := exists_finset_partition_le X_rem 2 mX hXrem_le
      obtain ⟨pY, hpY_card, hpY_cov⟩ := exists_finset_partition_le Y0 qY mY hY0_le
      -- Intersect each piece with `X_rem` / `Y0` to guarantee `X' ⊆ X_rem`, `Y' ⊆ Y0`.
      let X' (i : Fin 2) := pX i ∩ X_rem
      let Y' (j : Fin qY) := pY j ∩ Y0
      -- Step 3: Bound `E_low(X' i, Y' j)` on each piece pair `(X' i, Y' j)` by
      -- `(20 C_Z + 4 C_1^2 + 2) * a0^{3/2}`!
      have hpiece : ∀ (i : Fin 2) (j : Fin qY),
          (E_low (X' i) (Y' j) : ℝ) ≤ (20 * hz18.C_Z + 4 * hz32.C_1 ^ 2 + 2) * ((a0 : ℝ) ^ ((3 : ℝ) / 2)) := by
        intro i j
        have hXi_sub : X' i ⊆ X_rem := Finset.inter_subset_right
        have hYj_sub : Y' j ⊆ Y0 := Finset.inter_subset_right
        have hsum_card : (X' i).card + (Y' j).card ≤ a0 := by
          have h1 : (X' i).card ≤ mX := (Finset.card_le_card Finset.inter_subset_left).trans (hpX_card i)
          have h2 : (Y' j).card ≤ mY := (Finset.card_le_card Finset.inter_subset_left).trans (hpY_card j)
          omega
        set U := X' i ∪ Y' j
        have hU_le_a0 : U.card ≤ a0 := (Finset.card_union_le _ _).trans hsum_card
        have hU_p2 : U.card ≤ p ^ 2 := hU_le_a0.trans (hle.trans hY0p2)
        -- Split `E_low(X' i, Y' j)` into pencils with `|P ∩ U| ≥ 3` and pencils with `|P ∩ U| = 2`.
        let Edges := ((X' i ×ˢ Y' j).filter (fun xy => voAdj xy.1 xy.2 ∧
          ∃ P : Finset (F4 p), IsPencil P ∧ xy.1 ∈ P ∧ xy.2 ∈ P ∧
            min (P ∩ X' i).card (P ∩ Y' j).card ≤ 2))
        let Penc3 := Finset.univ.filter (fun P : Finset (F4 p) => IsPencil P ∧ 3 ≤ (P ∩ U).card)
        let Penc2 := Finset.univ.filter (fun P : Finset (F4 p) =>
          IsPencil P ∧ (P ∩ U).card = 2 ∧ (P ∩ X' i).Nonempty ∧ (P ∩ Y' j).Nonempty)
        have hsplit_edges : Edges.card ≤
            (∑ P ∈ Penc3, 2 * (P ∩ U).card) + 2 * Penc2.card := by
          -- Every `(x, y) ∈ Edges` lies on a unique pencil `P(x, y)` with `2 ≤ |P ∩ U|`.
          have hsub : Edges ⊆
              (Penc3.biUnion (fun P => ((P ∩ X' i) ×ˢ (P ∩ Y' j)).filter (fun xy =>
                xy.1 ≠ xy.2 ∧ min (P ∩ X' i).card (P ∩ Y' j).card ≤ 2))) ∪
              (Penc2.biUnion (fun P => ((P ∩ X' i) ×ˢ (P ∩ Y' j)).filter (fun xy => xy.1 ≠ xy.2))) := by
            intro ⟨x, y⟩ hxy
            have h := Finset.mem_filter.mp hxy
            have hm := Finset.mem_product.mp h.1
            rcases h.2.2 with ⟨P, hP, hxP, hyP, hmin⟩
            have h2le : 2 ≤ (P ∩ U).card := by
              have hpair : ({x, y} : Finset (F4 p)) ⊆ P ∩ U := by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl
                · exact Finset.mem_inter.mpr ⟨hxP, Finset.mem_union_left _ hm.1⟩
                · exact Finset.mem_inter.mpr ⟨hyP, Finset.mem_union_right _ hm.2⟩
              calc 2 = ({x, y} : Finset (F4 p)).card := (Finset.card_pair h.2.1.1).symm
                _ ≤ (P ∩ U).card := Finset.card_le_card hpair
            by_cases h3 : 3 ≤ (P ∩ U).card
            · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
                ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP, h3⟩,
                 Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                   ⟨Finset.mem_inter.mpr ⟨hxP, hm.1⟩, Finset.mem_inter.mpr ⟨hyP, hm.2⟩⟩,
                   h.2.1.1, hmin⟩⟩)
            · have h2eq : (P ∩ U).card = 2 := by omega
              exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP, h2eq,
                   ⟨x, Finset.mem_inter.mpr ⟨hxP, hm.1⟩⟩, ⟨y, Finset.mem_inter.mpr ⟨hyP, hm.2⟩⟩⟩,
                 Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                   ⟨Finset.mem_inter.mpr ⟨hxP, hm.1⟩, Finset.mem_inter.mpr ⟨hyP, hm.2⟩⟩,
                   h.2.1.1⟩⟩)
          have hpart3 : (Penc3.biUnion (fun P => ((P ∩ X' i) ×ˢ (P ∩ Y' j)).filter (fun xy =>
              xy.1 ≠ xy.2 ∧ min (P ∩ X' i).card (P ∩ Y' j).card ≤ 2))).card ≤
              ∑ P ∈ Penc3, 2 * (P ∩ U).card := by
            refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun P _ => ?_)
            by_cases hmin : min (P ∩ X' i).card (P ∩ Y' j).card ≤ 2
            · have h1 : (P ∩ X' i).card ≤ (P ∩ U).card :=
                Finset.card_le_card (Finset.inter_subset_inter_left Finset.subset_union_left)
              have h2 : (P ∩ Y' j).card ≤ (P ∩ U).card :=
                Finset.card_le_card (Finset.inter_subset_inter_left Finset.subset_union_right)
              have hprod : (P ∩ X' i).card * (P ∩ Y' j).card ≤ 2 * (P ∩ U).card := by
                rcases le_total (P ∩ X' i).card (P ∩ Y' j).card with hle' | hle'
                · rw [min_eq_left hle'] at hmin
                  exact Nat.mul_le_mul hmin h2
                · rw [min_eq_right hle'] at hmin
                  calc (P ∩ X' i).card * (P ∩ Y' j).card
                      ≤ (P ∩ U).card * 2 := Nat.mul_le_mul h1 hmin
                    _ = 2 * (P ∩ U).card := mul_comm _ _
              calc (((P ∩ X' i) ×ˢ (P ∩ Y' j)).filter _).card
                  ≤ ((P ∩ X' i) ×ˢ (P ∩ Y' j)).card := Finset.card_filter_le _ _
                _ = (P ∩ X' i).card * (P ∩ Y' j).card := Finset.card_product _ _
                _ ≤ 2 * (P ∩ U).card := hprod
            · have hempty : (((P ∩ X' i) ×ˢ (P ∩ Y' j)).filter (fun xy =>
                  xy.1 ≠ xy.2 ∧ min (P ∩ X' i).card (P ∩ Y' j).card ≤ 2)) = ∅ := by
                ext xy; simp [hmin]
              rw [hempty]; simp
          have hpart2 : (Penc2.biUnion (fun P => ((P ∩ X' i) ×ˢ (P ∩ Y' j)).filter
              (fun xy => xy.1 ≠ xy.2))).card ≤ 2 * Penc2.card := by
            calc _ ≤ ∑ P ∈ Penc2, (((P ∩ X' i) ×ˢ (P ∩ Y' j)).filter (fun xy => xy.1 ≠ xy.2)).card :=
                  Finset.card_biUnion_le
              _ ≤ ∑ _P ∈ Penc2, 2 := by
                  refine Finset.sum_le_sum fun P hP => ?_
                  have h2eq : (P ∩ U).card = 2 := (Finset.mem_filter.mp hP).2.2.1
                  have hsub2 : ((P ∩ X' i) ×ˢ (P ∩ Y' j)).filter (fun xy => xy.1 ≠ xy.2) ⊆
                      ((P ∩ U) ×ˢ (P ∩ U)).filter (fun xy => xy.1 ≠ xy.2) := by
                    intro xy hxy
                    have h := Finset.mem_filter.mp hxy
                    have hm := Finset.mem_product.mp h.1
                    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                      ⟨Finset.inter_subset_inter_left Finset.subset_union_left hm.1,
                       Finset.inter_subset_inter_left Finset.subset_union_right hm.2⟩, h.2⟩
                  obtain ⟨u, v, huv, hPeq⟩ := Finset.card_eq_two.mp h2eq
                  have hoff : (((P ∩ U) ×ˢ (P ∩ U)).filter (fun xy => xy.1 ≠ xy.2)) ⊆ {(u, v), (v, u)} := by
                    intro ⟨x, y⟩ hxy
                    have h := Finset.mem_filter.mp hxy
                    have hm := Finset.mem_product.mp h.1
                    rw [hPeq] at hm
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
                    rcases hm.1 with rfl | rfl <;> rcases hm.2 with rfl | rfl
                    · exact absurd rfl h.2
                    · exact Or.inl rfl
                    · exact Or.inr rfl
                    · exact absurd rfl h.2
                  exact ((Finset.card_le_card hsub2).trans (Finset.card_le_card hoff)).trans Finset.card_le_two
              _ = Penc2.card * 2 := by simp
              _ = 2 * Penc2.card := mul_comm _ _
          exact ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans
            (Nat.add_le_add hpart3 hpart2)
        -- Bound the `≥ 3`-rich sum by `20 C_Z a0^{3/2}` using `sum_ge3_pencil_occupancies_le`.
        have h3_bound : (∑ P ∈ Penc3, (2 * (P ∩ U).card : ℝ)) ≤
            20 * hz18.C_Z * ((a0 : ℝ) ^ ((3 : ℝ) / 2)) := by
          rw [← Finset.mul_sum]
          have h1 := sum_ge3_pencil_occupancies_le hz18 U hU_p2
          have hUa0 : ((U.card : ℝ) ^ ((3 : ℝ) / 2)) ≤ ((a0 : ℝ) ^ ((3 : ℝ) / 2)) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hU_le_a0) (by norm_num)
          have hCZ := le_of_lt hz18.hCZ_pos
          nlinarith
        -- Bound `2 * Penc2.card` via random 2-coloring + `ZahlLem32` + parallel pencils!
        obtain ⟨R, B, hRB_disj, hRX, hBY, hRB_union, h2col⟩ := exists_bichrom_partition (X' i) (Y' j)
        have hRB_card : R.card + B.card ≤ a0 := by
          rw [← Finset.card_union_of_disjoint hRB_disj, hRB_union]; exact hU_le_a0
        have hRB_p2 : R.card + B.card ≤ p ^ 2 := hRB_card.trans (hle.trans hY0p2)
        let A : ℝ := hz32.C_1 * Real.sqrt (a0 : ℝ)
        have hA_ge : hz32.C_1 * Real.sqrt ((R.card + B.card : ℕ) : ℝ) ≤ A := by
          refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by linarith [hz32.hC1_ge])
          exact_mod_cast hRB_card
        have hA_ge_sqa : Real.sqrt (a0 : ℝ) ≤ A := by
          have := hz32.hC1_ge; nlinarith [Real.sqrt_nonneg (a0 : ℝ)]
        have hno_conic : ∀ C C' : Finset (F4 p), IsMaxCompConic C C' →
            ¬ (A ≤ ((C ∩ R).card : ℝ) ∧ A ≤ ((C' ∩ B).card : ℝ)) := by
          rintro C C' hCC' ⟨hCR, hC'B⟩
          apply hrem_free C C' hCC'
          refine ⟨?_, ?_⟩
          · have hsub : C ∩ R ⊆ C ∩ X_rem := Finset.inter_subset_inter_left (hRX.trans hXi_sub)
            have hle' : ((C ∩ R).card : ℝ) ≤ ((C ∩ X_rem).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
            linarith
          · have hsub : C' ∩ B ⊆ C' ∩ Y0 := Finset.inter_subset_inter_left (hBY.trans hYj_sub)
            have h3r : (3 : ℝ) ≤ ((C' ∩ Y0).card : ℝ) := by
              have hle' : ((C' ∩ B).card : ℝ) ≤ ((C' ∩ Y0).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
              linarith
            exact_mod_cast h3r
        have hfin_bound := hz32.bichrom_two_rich_le R B A hRB_disj hRB_p2 hA_ge hno_conic
        -- Split bichromatic 2-rich pencils into finite (`≤ C_1 A a0`) and parallel (`≤ R.card ≤ a0`).
        let Bichr := Finset.univ.filter (fun P : Finset (F4 p) =>
          IsPencil P ∧ (P ∩ (R ∪ B)).card = 2 ∧ (P ∩ R).Nonempty ∧ (P ∩ B).Nonempty)
        let BichrFin := Finset.univ.filter (fun P : Finset (F4 p) =>
          IsPencil P ∧ (P ∩ (R ∪ B)).card = 2 ∧ (P ∩ R).Nonempty ∧ (P ∩ B).Nonempty ∧ IsFinitePencil P)
        let BichrPar := Finset.univ.filter (fun P : Finset (F4 p) =>
          IsPencil P ∧ ¬ IsFinitePencil P ∧ (P ∩ R).Nonempty)
        have hBichr_le : Bichr.card ≤ BichrFin.card + BichrPar.card := by
          have hsub : Bichr ⊆ BichrFin ∪ BichrPar := by
            intro P hP
            have h := (Finset.mem_filter.mp hP).2
            by_cases hfin : IsFinitePencil P
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2.1, h.2.2.1, h.2.2.2, hfin⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, hfin, h.2.2.1⟩)
          exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hPar_le : (BichrPar.card : ℝ) ≤ (a0 : ℝ) := by
          have h1 : BichrPar.card ≤ R.card := card_parallel_pencils_meeting_le hp4 R
          have h2 : R.card ≤ a0 := by omega
          exact_mod_cast h1.trans h2
        have ha0_rpow : (a0 : ℝ) * Real.sqrt (a0 : ℝ) = (a0 : ℝ) ^ ((3 : ℝ) / 2) := by
          rw [show ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add ha0_pos, Real.rpow_one,
            Real.sqrt_eq_rpow]
        have ha0_le_rpow : (a0 : ℝ) ≤ (a0 : ℝ) ^ ((3 : ℝ) / 2) / 3 := by
          rw [← ha0_rpow, le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
          nlinarith
        have hBichr_r : (Bichr.card : ℝ) ≤ (hz32.C_1 ^ 2 + 1 / 2) * ((a0 : ℝ) ^ ((3 : ℝ) / 2)) := by
          have h1 : (Bichr.card : ℝ) ≤ (BichrFin.card : ℝ) + (BichrPar.card : ℝ) := by exact_mod_cast hBichr_le
          have h2 : hz32.C_1 * A * ((R.card + B.card : ℕ) : ℝ) ≤ hz32.C_1 ^ 2 * ((a0 : ℝ) ^ ((3 : ℝ) / 2)) := by
            have hRB_r : ((R.card + B.card : ℕ) : ℝ) ≤ (a0 : ℝ) := by exact_mod_cast hRB_card
            calc hz32.C_1 * A * ((R.card + B.card : ℕ) : ℝ)
                ≤ hz32.C_1 * (hz32.C_1 * Real.sqrt (a0 : ℝ)) * (a0 : ℝ) := by
                  refine mul_le_mul_of_nonneg_left hRB_r ?_
                  have := hz32.hC1_ge; positivity
              _ = hz32.C_1 ^ 2 * ((a0 : ℝ) * Real.sqrt (a0 : ℝ)) := by ring
              _ = hz32.C_1 ^ 2 * ((a0 : ℝ) ^ ((3 : ℝ) / 2)) := by rw [ha0_rpow]
          linarith
        have h2Penc2 : (2 * Penc2.card : ℝ) ≤ (4 * hz32.C_1 ^ 2 + 2) * ((a0 : ℝ) ^ ((3 : ℝ) / 2)) := by
          have h2col_r : (Penc2.card : ℝ) ≤ 2 * (Bichr.card : ℝ) := by exact_mod_cast h2col
          linarith
        have hE_cast : (E_low (X' i) (Y' j) : ℝ) ≤
            (∑ P ∈ Penc3, (2 * (P ∩ U).card : ℝ)) + (2 * Penc2.card : ℝ) := by
          have h := hsplit_edges
          have hcast : (Edges.card : ℝ) ≤ ((∑ P ∈ Penc3, 2 * (P ∩ U).card) : ℝ) + ((2 * Penc2.card : ℕ) : ℝ) := by
            exact_mod_cast h
          change (Edges.card : ℝ) ≤ _
          simpa [Nat.cast_sum, Nat.cast_mul] using hcast
        linarith
      -- Step 4: Sum `E_low(X' i, Y' j)` over all `2 * qY ≤ 6 b0 / a0` pairs `(i, j)`!
      have hErem_le : E_low X_rem Y0 ≤ ∑ i : Fin 2, ∑ j : Fin qY, E_low (X' i) (Y' j) := by
        have hsub : ((X_rem ×ˢ Y0).filter (fun xy => voAdj xy.1 xy.2 ∧
            ∃ P : Finset (F4 p), IsPencil P ∧ xy.1 ∈ P ∧ xy.2 ∈ P ∧
              min (P ∩ X_rem).card (P ∩ Y0).card ≤ 2)) ⊆
            (Finset.univ ×ˢ Finset.univ : Finset (Fin 2 × Fin qY)).biUnion (fun ij =>
              ((X' ij.1 ×ˢ Y' ij.2).filter (fun xy => voAdj xy.1 xy.2 ∧
                ∃ P : Finset (F4 p), IsPencil P ∧ xy.1 ∈ P ∧ xy.2 ∈ P ∧
                  min (P ∩ X' ij.1).card (P ∩ Y' ij.2).card ≤ 2))) := by
          intro ⟨x, y⟩ hxy
          have h := Finset.mem_filter.mp hxy
          have hm := Finset.mem_product.mp h.1
          rcases Finset.mem_biUnion.mp (hpX_cov hm.1) with ⟨i, _, hxi⟩
          rcases Finset.mem_biUnion.mp (hpY_cov hm.2) with ⟨j, _, hyj⟩
          rcases h.2.2 with ⟨P, hP, hxP, hyP, hmin⟩
          have hmin' : min (P ∩ X' i).card (P ∩ Y' j).card ≤ 2 := by
            have h1 : (P ∩ X' i).card ≤ (P ∩ X_rem).card :=
              Finset.card_le_card (Finset.inter_subset_inter_left Finset.inter_subset_right)
            have h2 : (P ∩ Y' j).card ≤ (P ∩ Y0).card :=
              Finset.card_le_card (Finset.inter_subset_inter_left Finset.inter_subset_right)
            exact (min_le_min h1 h2).trans hmin
          exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_inter.mpr ⟨hxi, hm.1⟩, Finset.mem_inter.mpr ⟨hyj, hm.2⟩⟩,
              h.2.1, P, hP, hxP, hyP, hmin'⟩⟩
        calc E_low X_rem Y0 ≤ _ := Finset.card_le_card hsub
          _ ≤ ∑ ij ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin 2 × Fin qY)), E_low (X' ij.1) (Y' ij.2) :=
              Finset.card_biUnion_le
          _ = ∑ i : Fin 2, ∑ j : Fin qY, E_low (X' i) (Y' j) := Finset.sum_product _ _ _
      have hErem_r : (E_low X_rem Y0 : ℝ) ≤
          (120 * hz18.C_Z + 24 * hz32.C_1 ^ 2 + 12) * ((b0 : ℝ) * Real.sqrt (a0 : ℝ)) := by
        have h1 : (E_low X_rem Y0 : ℝ) ≤ ∑ i : Fin 2, ∑ j : Fin qY, (E_low (X' i) (Y' j) : ℝ) := by
          exact_mod_cast hErem_le
        have h2 : (∑ i : Fin 2, ∑ j : Fin qY, (E_low (X' i) (Y' j) : ℝ)) ≤
            2 * (qY : ℝ) * ((20 * hz18.C_Z + 4 * hz32.C_1 ^ 2 + 2) * ((a0 : ℝ) ^ ((3 : ℝ) / 2))) := by
          calc _ ≤ ∑ _i : Fin 2, ∑ _j : Fin qY,
                (20 * hz18.C_Z + 4 * hz32.C_1 ^ 2 + 2) * ((a0 : ℝ) ^ ((3 : ℝ) / 2)) :=
                Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpiece i j
            _ = 2 * (qY : ℝ) * ((20 * hz18.C_Z + 4 * hz32.C_1 ^ 2 + 2) * ((a0 : ℝ) ^ ((3 : ℝ) / 2))) := by
                simp; ring
        have ha0_rpow : (a0 : ℝ) ^ ((3 : ℝ) / 2) = (a0 : ℝ) * Real.sqrt (a0 : ℝ) := by
          rw [show ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add ha0_pos, Real.rpow_one,
            Real.sqrt_eq_rpow]
        have h3 : 2 * (qY : ℝ) * ((a0 : ℝ) ^ ((3 : ℝ) / 2)) ≤ 6 * (b0 : ℝ) * Real.sqrt (a0 : ℝ) := by
          rw [ha0_rpow]
          have hq := mul_le_mul_of_nonneg_right hqY_bound (le_of_lt ha0_pos)
          rw [div_mul_cancel₀ _ (ne_of_gt ha0_pos)] at hq
          have hsq_nn : 0 ≤ Real.sqrt (a0 : ℝ) := Real.sqrt_nonneg _
          nlinarith
        have hposC : 0 ≤ 20 * hz18.C_Z + 4 * hz32.C_1 ^ 2 + 2 := by
          have := hz18.hCZ_pos; have := hz32.hC1_ge; positivity
        have h4 : 2 * (qY : ℝ) * ((20 * hz18.C_Z + 4 * hz32.C_1 ^ 2 + 2) * ((a0 : ℝ) ^ ((3 : ℝ) / 2))) ≤
            (20 * hz18.C_Z + 4 * hz32.C_1 ^ 2 + 2) * (6 * (b0 : ℝ) * Real.sqrt (a0 : ℝ)) := by
          have : 2 * (qY : ℝ) * ((20 * hz18.C_Z + 4 * hz32.C_1 ^ 2 + 2) * ((a0 : ℝ) ^ ((3 : ℝ) / 2))) =
              (20 * hz18.C_Z + 4 * hz32.C_1 ^ 2 + 2) * (2 * (qY : ℝ) * ((a0 : ℝ) ^ ((3 : ℝ) / 2))) := by ring
          rw [this]; exact mul_le_mul_of_nonneg_left h3 hposC
        linarith
      -- Step 5: Combine `E_ordered X_del Y0` and `E_low X_rem Y0`.
      have hElow_split : E_low X0 Y0 ≤ E_ordered X_del Y0 + E_low X_rem Y0 := by
        have hsub : ((X0 ×ˢ Y0).filter (fun xy => voAdj xy.1 xy.2 ∧
            ∃ P : Finset (F4 p), IsPencil P ∧ xy.1 ∈ P ∧ xy.2 ∈ P ∧
              min (P ∩ X0).card (P ∩ Y0).card ≤ 2)) ⊆
            ((X_del ×ˢ Y0).filter (fun xy => voAdj xy.1 xy.2)) ∪
            ((X_rem ×ˢ Y0).filter (fun xy => voAdj xy.1 xy.2 ∧
              ∃ P : Finset (F4 p), IsPencil P ∧ xy.1 ∈ P ∧ xy.2 ∈ P ∧
                min (P ∩ X_rem).card (P ∩ Y0).card ≤ 2)) := by
          intro ⟨x, y⟩ hxy
          have h := Finset.mem_filter.mp hxy
          have hm := Finset.mem_product.mp h.1
          rw [← hunion] at hm
          rcases Finset.mem_union.mp hm.1 with hxD | hxR
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨hxD, hm.2⟩, h.2.1⟩)
          · rcases h.2.2 with ⟨P, hP, hxP, hyP, hmin⟩
            have hmin' : min (P ∩ X_rem).card (P ∩ Y0).card ≤ 2 := by
              have hle' : (P ∩ X_rem).card ≤ (P ∩ X0).card :=
                Finset.card_le_card (Finset.inter_subset_inter_left (hunion ▸ Finset.subset_union_right))
              exact (min_le_min hle' le_rfl).trans hmin
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨hxR, hm.2⟩, h.2.1, P, hP, hxP, hyP, hmin'⟩)
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hElow_r : (E_low X0 Y0 : ℝ) ≤ (E_ordered X_del Y0 : ℝ) + (E_low X_rem Y0 : ℝ) := by
        exact_mod_cast hElow_split
      have hCZ := le_of_lt hz18.hCZ_pos
      have hC1 := hz32.hC1_ge
      have hnn1 : 0 ≤ (b0 : ℝ) * Real.sqrt (a0 : ℝ) := by positivity
      have hnn2 : 0 ≤ (T.card : ℝ) * (a0 : ℝ) := by positivity
      nlinarith
  -- Order `{X, Y}` as `X0, Y0` with `|X0| ≤ |Y0|`.
  have hC_nn : 0 ≤ 120 * hz18.C_Z + 24 * hz32.C_1 ^ 2 + 18 := by
    have := hz18.hCZ_pos; have := hz32.hC1_ge; positivity
  rcases le_total X.card Y.card with hXY | hYX
  · have h1 := hmain X Y hX_sub hY_sub hXY (hYb.trans hbp2)
    have hmono : (Y.card : ℝ) * Real.sqrt (X.card : ℝ) + (T.card : ℝ) * (X.card : ℝ) ≤
        (b : ℝ) * Real.sqrt (a : ℝ) + (T.card : ℝ) * (a : ℝ) := by
      have hXr : (X.card : ℝ) ≤ (a : ℝ) := by exact_mod_cast hXa
      have hYr : (Y.card : ℝ) ≤ (b : ℝ) := by exact_mod_cast hYb
      have hsq : Real.sqrt (X.card : ℝ) ≤ Real.sqrt (a : ℝ) := Real.sqrt_le_sqrt hXr
      have h1' : (Y.card : ℝ) * Real.sqrt (X.card : ℝ) ≤ (b : ℝ) * Real.sqrt (a : ℝ) :=
        mul_le_mul hYr hsq (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
      have h2' : (T.card : ℝ) * (X.card : ℝ) ≤ (T.card : ℝ) * (a : ℝ) :=
        mul_le_mul_of_nonneg_left hXr (Nat.cast_nonneg _)
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hmono hC_nn)
  · rw [E_low_symm]
    have h1 := hmain Y X hY_sub hX_sub hYX ((hXa.trans hab).trans hbp2)
    have hmono : (X.card : ℝ) * Real.sqrt (Y.card : ℝ) + (T.card : ℝ) * (Y.card : ℝ) ≤
        (b : ℝ) * Real.sqrt (a : ℝ) + (T.card : ℝ) * (a : ℝ) := by
      have hYr : (Y.card : ℝ) ≤ (a : ℝ) := by exact_mod_cast hYX.trans hXa
      have hXr : (X.card : ℝ) ≤ (b : ℝ) := by exact_mod_cast hXa.trans hab
      have hsq : Real.sqrt (Y.card : ℝ) ≤ Real.sqrt (a : ℝ) := Real.sqrt_le_sqrt hYr
      have h1' : (X.card : ℝ) * Real.sqrt (Y.card : ℝ) ≤ (b : ℝ) * Real.sqrt (a : ℝ) :=
        mul_le_mul hXr hsq (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
      have h2' : (T.card : ℝ) * (Y.card : ℝ) ≤ (T.card : ℝ) * (a : ℝ) :=
        mul_le_mul_of_nonneg_left hYr (Nat.cast_nonneg _)
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hmono hC_nn)

end Lemma3

end InfoTheory.PaperProofs.ExplicitRipMatricesBarriers
