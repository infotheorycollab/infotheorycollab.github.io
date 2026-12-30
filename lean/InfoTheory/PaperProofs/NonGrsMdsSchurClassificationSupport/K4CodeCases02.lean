import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.K4CodeCubic

/-!
# Cases 0 and 2 of the Dimension-4 MDS Classification

Eliminates:
- **Case 0 (`elim_case0_L_dep`):** `L₁, L₂` linearly dependent (pencil has a quadric cone over a
  conic in `P²`, reducing via `gcd(ℓ, b)` to a plane pair, twisted cubic `d = 3`, or lifted
  `R₄` at `d = 4`).
- **Case 2 (`elim_case2_cubic_reducible`):** `L₁, L₂` linearly independent and `F = L₁ B₂ - L₂ B₁`
  reducible over `AlgebraicClosure F` (conic descent to `F`, then `gcd(ℓ₁, ℓ₂)` reduces to a
  plane or twisted cubic `d = 3`).
-/

open scoped BigOperators
open Polynomial

namespace InfoTheory.PaperProofs.NonGrsMdsSchurClassification

universe u

section Helper

variable {F : Type*} [Field F] [DecidableEq F]

theorem evalQuadric_smul {r : ℕ} (B : Quadric F r) (c : F) (u : Fin r → F) :
    evalQuadric B (c • u) = c ^ 2 * evalQuadric B u := by
  simp only [evalQuadric, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => by ring

/-- On an arc `S ⊂ F⁴` containing `P = ![1, 0, 0, 0]`, if a subset `S' ⊆ S.erase P` has all
projections on the standard conic `u₀ u₂ - u₁² = 0`, then `v ↦ conicParam (projFromE0 v)` is
injective on `S'`. -/
theorem conicParam_injOn_of_arc {S S' : Finset (Fin 4 → F)}
    (harc : IsArc F S) (hP : (![1, 0, 0, 0] : Fin 4 → F) ∈ S)
    (hsub : S' ⊆ S.erase ![1, 0, 0, 0])
    (hcon : ∀ v ∈ S', projFromE0 v 0 * projFromE0 v 2 - projFromE0 v 1 ^ 2 = 0) :
    Set.InjOn (fun v => conicParam (projFromE0 v)) (S' : Set (Fin 4 → F)) := by
  obtain ⟨hinj_s, _, hbar_arc⟩ := projected_arc_of_isArc harc hP
  intro v hv w hw hvw
  by_contra hne
  have hv' := hsub hv; have hw' := hsub hw
  have hne_proj : projFromE0 v ≠ projFromE0 w := fun h => hne (hinj_s hv' hw' h)
  obtain ⟨cv, hcv, hv_eq⟩ := conicParam_spec (projFromE0_ne_zero_of_mem_erase harc hP hv') (hcon v hv)
  obtain ⟨cw, hcw, hw_eq⟩ := conicParam_spec (projFromE0_ne_zero_of_mem_erase harc hP hw') (hcon w hw)
  dsimp only at hvw
  have hprop : projFromE0 v = (cv / cw) • projFromE0 w := by
    calc projFromE0 v = cv • rncPoint F 3 (conicParam (projFromE0 v)) := hv_eq
      _ = cv • rncPoint F 3 (conicParam (projFromE0 w)) := by rw [hvw]
      _ = (cv / cw) • (cw • rncPoint F 3 (conicParam (projFromE0 w))) := by rw [smul_smul, div_mul_cancel₀ _ hcw]
      _ = (cv / cw) • projFromE0 w := by rw [← hw_eq]
  have hpair : ({projFromE0 v, projFromE0 w} : Finset (Fin 3 → F)) ⊆
      (S.erase ![1, 0, 0, 0]).image projFromE0 := by
    intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Finset.mem_image_of_mem _ (by assumption)
  have hli := hbar_arc _ hpair (by rw [Finset.card_pair hne_proj]; decide)
  let x1 : ({projFromE0 v, projFromE0 w} : Finset (Fin 3 → F)) := ⟨projFromE0 v, by simp⟩
  let x2 : ({projFromE0 v, projFromE0 w} : Finset (Fin 3 → F)) := ⟨projFromE0 w, by simp⟩
  have hxne : x1 ≠ x2 := fun h => hne_proj (congrArg Subtype.val h)
  have huniv : (Finset.univ : Finset ({projFromE0 v, projFromE0 w} : Finset (Fin 3 → F))) = {x1, x2} := by
    ext ⟨x, hx⟩; simp [x1, x2] at hx ⊢; tauto
  have h0' := Fintype.linearIndependent_iff.mp hli (fun x => if x = x1 then 1 else -(cv / cw)) (by
    rw [huniv, Finset.sum_pair hxne]
    simp only [ite_true, ite_false, hxne.symm, one_smul, neg_smul]
    change projFromE0 v + -((cv / cw) • projFromE0 w) = 0
    rw [← sub_eq_add_neg, sub_eq_zero]; exact hprop) x1
  simp at h0'

end Helper

variable {F : Type u} [Field F] [Fintype F] [DecidableEq F]

set_option maxHeartbeats 1600000 in
/-- **Case 0 (`L₁, L₂` linearly dependent):** Impossible for an arc `S ⊂ F⁴` with
`P = ![1, 0, 0, 0] ∈ S`, `(q + 7)/2 ≤ |S|`, `h(S) = 8`, and two linearly independent quadrics
`Q₁, Q₂ ∈ I₂(S)` whose linear parts `L₁, L₂` are linearly dependent. -/
theorem elim_case0_L_dep
    (hodd : Odd (Fintype.card F)) (hq : 205 ≤ Fintype.card F) (hHR3 : HypothesisHR3.{u})
    {S : Finset (Fin 4 → F)} (harc : IsArc F S) (hP : (![1, 0, 0, 0] : Fin 4 → F) ∈ S)
    (hS : (Fintype.card F + 7) / 2 ≤ S.card)
    (hrank : Module.finrank F (quadraticEvaluation (fun x : S => x.1)).range = 8)
    (Q₁ Q₂ : Quadric F 4) (hQ_li : LinearIndependent F ![Q₁, Q₂])
    (hQ1 : ∀ v ∈ S, evalQuadric Q₁ v = 0) (hQ2 : ∀ v ∈ S, evalQuadric Q₂ v = 0)
    (hL_dep : ¬ LinearIndependent F ![quadric4L Q₁, quadric4L Q₂]) : False := by
  classical
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_odd_card hodd
  rw [Fintype.linearIndependent_iff] at hL_dep
  push Not at hL_dep
  obtain ⟨c, hcL, idx, hidx⟩ := hL_dep
  let Q₂' : Quadric F 4 := c 0 • Q₁ + c 1 • Q₂
  have hQ2'_van : ∀ v ∈ S, evalQuadric Q₂' v = 0 := fun v hv => by
    have h1 := hQ1 v hv; have h2' := hQ2 v hv
    rw [evalQuadric] at h1 h2'
    simp only [Q₂', evalQuadric, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h1, h2']; ring
  have hQ2'_ne : Q₂' ≠ 0 := fun h0 =>
    hidx (Fintype.linearIndependent_iff.mp hQ_li c (by simpa [Fin.sum_univ_two] using h0) idx)
  have hL2'_zero : quadric4L Q₂' = 0 := by
    funext i
    have hi := congrFun hcL i
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hi
    fin_cases i <;> simpa [Q₂', quadric4L] using hi
  obtain ⟨Q₁', hQ1'_van, hQ'_li⟩ : ∃ Q₁' : Quadric F 4,
      (∀ v ∈ S, evalQuadric Q₁' v = 0) ∧ LinearIndependent F ![Q₁', Q₂'] := by
    by_cases hc1 : c 1 ≠ 0
    · refine ⟨Q₁, hQ1, ?_⟩
      rw [Fintype.linearIndependent_iff]
      intro a ha i
      have hrel : (a 0 + a 1 * c 0) • Q₁ + (a 1 * c 1) • Q₂ = 0 := by
        have h1 : a 0 • Q₁ + a 1 • Q₂' = 0 := by simpa [Fin.sum_univ_two] using ha
        funext m; have := congrFun h1 m; simp [Q₂'] at this ⊢; linear_combination this
      have h0 := Fintype.linearIndependent_iff.mp hQ_li ![a 0 + a 1 * c 0, a 1 * c 1]
        (by simpa [Fin.sum_univ_two] using hrel)
      have ha1 : a 1 = 0 := (mul_eq_zero.mp (h0 1)).resolve_right hc1
      have ha0 : a 0 = 0 := by have := h0 0; dsimp at this; rw [ha1, zero_mul, add_zero] at this; exact this
      fin_cases i <;> assumption
    · push Not at hc1
      have hc0 : c 0 ≠ 0 := by fin_cases idx; exact hidx; exact (hidx hc1).elim
      refine ⟨Q₂, hQ2, ?_⟩
      rw [Fintype.linearIndependent_iff]
      intro a ha i
      have hrel : (a 1 * c 0) • Q₁ + a 0 • Q₂ = 0 := by
        have h1 : a 0 • Q₂ + a 1 • Q₂' = 0 := by simpa [Fin.sum_univ_two] using ha
        funext m; have := congrFun h1 m; simp [Q₂', hc1] at this ⊢; linear_combination this
      have h0 := Fintype.linearIndependent_iff.mp hQ_li ![a 1 * c 0, a 0]
        (by simpa [Fin.sum_univ_two] using hrel)
      have ha1 : a 1 = 0 := (mul_eq_zero.mp (h0 0)).resolve_right hc0
      have ha0 : a 0 = 0 := h0 1
      fin_cases i <;> assumption
  obtain ⟨_, hSbar_card, hSbar_arc⟩ := projected_arc_of_isArc harc hP
  let S' := S.erase ![1, 0, 0, 0]
  let Sbar := S'.image projFromE0
  have hB2_ne : quadric4B Q₂' ≠ 0 := fun hB0 =>
    hQ2'_ne (quadric4_eq_zero_of_LB_zero Q₂' (hQ2'_van _ hP) hL2'_zero hB0)
  have hB2_van : ∀ u ∈ Sbar, evalQuadric (quadric4B Q₂') u = 0 := by
    intro u hu
    obtain ⟨v, hvS', rfl⟩ := Finset.mem_image.mp hu
    have hvQ2 := hQ2'_van v (Finset.mem_erase.mp hvS').2
    rw [evalQuadric4_of_vanish_e0 Q₂' (hQ2'_van _ hP)] at hvQ2
    simpa [hL2'_zero] using hvQ2
  rcases conic_normal_form_or_card_le_four h2 (quadric4B Q₂') hB2_ne hSbar_arc hB2_van with hle4 | ⟨T, cT, hcT, hconic⟩
  · omega
  let M4 := liftEquiv3to4 T
  let S_std := S.image M4.symm
  have hP_std : (![1, 0, 0, 0] : Fin 4 → F) ∈ S_std := by
    refine Finset.mem_image.mpr ⟨![1, 0, 0, 0], hP, ?_⟩
    have h0 : projFromE0 (![1, 0, 0, 0] : Fin 4 → F) = 0 := by funext j; fin_cases j <;> rfl
    funext i; fin_cases i <;> simp [M4, liftEquiv3to4, h0]
  have harc_std : IsArc F S_std := harc.map_linearEquiv M4.symm
  have hrank_std : Module.finrank F (quadraticEvaluation (fun x : S_std => x.1)).range = 8 := by
    rw [quadraticEvaluation_finrank_map_linearEquiv, hrank]
  have hSstd_card : S_std.card = S.card := Finset.card_image_of_injective S M4.symm.injective
  let L1s : Fin 3 → F := fun j => ∑ i : Fin 3, quadric4L Q₁' i * T (Pi.single j 1) i
  have hL1s_eval : ∀ u : Fin 3 → F, ∑ j : Fin 3, L1s j * u j = ∑ i : Fin 3, quadric4L Q₁' i * T u i := by
    intro u; have hu : u = ∑ j : Fin 3, u j • Pi.single j (1 : F) := by funext k; simp [Pi.single_apply]
    conv_rhs => rw [hu, map_sum]
    simp only [L1s, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  let B1s := pullbackQuadric3 (quadric4B Q₁') T
  have hB1s_eval : ∀ u : Fin 3 → F, evalQuadric B1s u = evalQuadric (quadric4B Q₁') (T u) :=
    evalQuadric_pullbackQuadric3 h2 (quadric4B Q₁') T
  have hstd_Q1 : ∀ v ∈ S_std, v 0 * (∑ j : Fin 3, L1s j * projFromE0 v j) +
      evalQuadric B1s (projFromE0 v) = 0 := by
    intro v hv; obtain ⟨w, hwS, rfl⟩ := Finset.mem_image.mp hv
    have hproj : projFromE0 (M4.symm w) = T.symm (projFromE0 w) := by funext i; fin_cases i <;> rfl
    have hw0 : (M4.symm w) 0 = w 0 := rfl
    rw [hw0, hproj, hL1s_eval, hB1s_eval, T.apply_symm_apply]
    have := hQ1'_van w hwS; rwa [evalQuadric4_of_vanish_e0 Q₁' (hQ1'_van _ hP)] at this
  have hstd_conic : ∀ v ∈ S_std, projFromE0 v 0 * projFromE0 v 2 - projFromE0 v 1 ^ 2 = 0 := by
    intro v hv; obtain ⟨w, hwS, rfl⟩ := Finset.mem_image.mp hv
    have hproj : projFromE0 (M4.symm w) = T.symm (projFromE0 w) := by funext i; fin_cases i <;> rfl
    rw [hproj]
    have hB := hconic (T.symm (projFromE0 w)); rw [T.apply_symm_apply] at hB
    by_cases hwP : w = ![1, 0, 0, 0]
    · subst hwP; have : projFromE0 (![1, 0, 0, 0] : Fin 4 → F) = 0 := by funext i; fin_cases i <;> rfl
      rw [this, map_zero]; simp
    · have h0 := hB2_van (projFromE0 w) (Finset.mem_image_of_mem projFromE0 (Finset.mem_erase.mpr ⟨hwP, hwS⟩))
      rw [h0] at hB; exact (mul_eq_zero.mp hB.symm).resolve_left hcT
  -- Subcase 0a: `L1s = 0`
  by_cases hL1s0 : L1s = 0
  · let S'_std := S_std.erase ![1, 0, 0, 0]
    let Tset : Finset (Option F) := S'_std.image (fun v => conicParam (projFromE0 v))
    have hTset_card : Tset.card = S'_std.card :=
      Finset.card_image_of_injOn (conicParam_injOn_of_arc harc_std hP_std Finset.Subset.rfl
        (fun v hv => hstd_conic v (Finset.mem_erase.mp hv).2))
    have hB1s_van : ∀ t ∈ Tset, evalQuadric B1s (rncPoint F 3 t) = 0 := by
      intro t ht; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨cv, hcv, hv_eq⟩ := conicParam_spec
        (projFromE0_ne_zero_of_mem_erase harc_std hP_std hv) (hstd_conic v (Finset.mem_erase.mp hv).2)
      have h0 := hstd_Q1 v (Finset.mem_erase.mp hv).2
      simp only [hL1s0, Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero, zero_add] at h0
      rw [hv_eq, evalQuadric_smul] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 hcv)
    have hT5 : 5 ≤ Tset.card := by
      dsimp only [S'_std] at hTset_card
      rw [hTset_card, Finset.card_erase_of_mem hP_std, hSstd_card]; omega
    obtain ⟨α, hα⟩ := quadric_eq_smul_conic_of_card_ge_five B1s Tset hT5 hB1s_van
    have hQ_rel : Q₁' - (α / cT) • Q₂' = 0 := by
      apply quadric4_eq_zero_of_LB_zero _ (by
        have h1 := hQ1'_van _ hP; have h2' := hQ2'_van _ hP
        rw [evalQuadric] at h1 h2'
        simp only [evalQuadric, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, mul_assoc,
          Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [h1, h2']; ring)
      · funext i
        have h1 : quadric4L Q₁' i = 0 := by
          have := hL1s_eval (T.symm (Pi.single i 1))
          simp [hL1s0, T.apply_symm_apply, Pi.single_apply] at this; exact this.symm
        have h2i : quadric4L Q₂' i = 0 := congrFun hL2'_zero i
        fin_cases i <;> simp [quadric4L] at h1 h2i ⊢ <;> rw [h1, h2i] <;> ring
      · have hall0 : ∀ u : Fin 3 → F, evalQuadric (quadric4B (Q₁' - (α / cT) • Q₂')) u = 0 := fun u => by
          have h1 : evalQuadric (quadric4B Q₁') u = α * (T.symm u 0 * T.symm u 2 - T.symm u 1 ^ 2) := by
            have := hB1s_eval (T.symm u); rw [T.apply_symm_apply] at this; rw [← this, hα]
          have h2' : evalQuadric (quadric4B Q₂') u = cT * (T.symm u 0 * T.symm u 2 - T.symm u 1 ^ 2) := by
            have := hconic (T.symm u); rwa [T.apply_symm_apply] at this
          have hlin : evalQuadric (quadric4B (Q₁' - (α / cT) • Q₂')) u =
              evalQuadric (quadric4B Q₁') u - (α / cT) * evalQuadric (quadric4B Q₂') u := by
            simp [evalQuadric, quadric4B, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
          rw [hlin, h1, h2']; field_simp [hcT]; ring
        let D := quadric4B (Q₁' - (α / cT) • Q₂')
        have hdiag : ∀ i : Fin 3, D ⟨(i, i), le_rfl⟩ = 0 := fun i => by
          have h := hall0 (Pi.single i 1)
          have h2' := two_mul_evalQuadric_eq_dot D (Pi.single i 1)
          rw [h, mul_zero] at h2'
          fin_cases i <;> simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Pi.single_apply,
            quadricSymMatrix, h2] at h2' <;> exact h2'
        funext ⟨⟨i, j⟩, hij⟩
        by_cases heq : i = j
        · subst heq; exact hdiag i
        · have h := hall0 (Pi.single i 1 + Pi.single j 1)
          have h2' := two_mul_evalQuadric_eq_dot D (Pi.single i 1 + Pi.single j 1)
          rw [h, mul_zero] at h2'
          have hd0 := hdiag 0; have hd1 := hdiag 1; have hd2 := hdiag 2
          fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | exact absurd rfl heq |
            (simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Pi.add_apply, Pi.single_apply,
              quadricSymMatrix, hd0, hd1, hd2] at h2'
             norm_num at h2'; rw [← two_mul] at h2'
             exact (mul_eq_zero.mp h2'.symm).resolve_left h2)
    have h0 := Fintype.linearIndependent_iff.mp hQ'_li ![1, -(α / cT)] (by
      rw [Fin.sum_univ_two]; simpa [sub_eq_add_neg, neg_smul] using hQ_rel) 0
    exact one_ne_zero h0
  · -- Subcase 0b: `L1s ≠ 0`
    obtain ⟨T2, hT2_con, hT2_L2⟩ := exists_conic_aut_L2_ne_zero h2 L1s hL1s0
    let M4' := liftEquiv3to4 T2
    let S2 := S_std.image M4'.symm
    have hP2 : (![1, 0, 0, 0] : Fin 4 → F) ∈ S2 := by
      refine Finset.mem_image.mpr ⟨![1, 0, 0, 0], hP_std, ?_⟩
      have h0 : projFromE0 (![1, 0, 0, 0] : Fin 4 → F) = 0 := by funext j; fin_cases j <;> rfl
      funext i; fin_cases i <;> simp [M4', liftEquiv3to4, h0]
    have harc2 : IsArc F S2 := harc_std.map_linearEquiv M4'.symm
    have hrank2 : Module.finrank F (quadraticEvaluation (fun x : S2 => x.1)).range = 8 := by
      rw [quadraticEvaluation_finrank_map_linearEquiv, hrank_std]
    have hS2_card : S2.card = S.card := by
      rw [Finset.card_image_of_injective _ M4'.symm.injective, hSstd_card]
    let Lf : Fin 3 → F := fun j => ∑ i : Fin 3, L1s i * T2 (Pi.single j 1) i
    have hLf_eval : ∀ u : Fin 3 → F, ∑ j : Fin 3, Lf j * u j = ∑ i : Fin 3, L1s i * T2 u i := by
      intro u; have hu : u = ∑ j : Fin 3, u j • Pi.single j (1 : F) := by funext k; simp [Pi.single_apply]
      conv_rhs => rw [hu, map_sum]
      simp only [Lf, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    have hLf2 : Lf 2 ≠ 0 := by
      have h := hLf_eval ![0, 0, 1]
      simp [Fin.sum_univ_three] at h
      rw [h]; simpa [Fin.sum_univ_three] using hT2_L2
    let Bf := pullbackQuadric3 B1s T2
    have hBf_eval : ∀ u : Fin 3 → F, evalQuadric Bf u = evalQuadric B1s (T2 u) :=
      evalQuadric_pullbackQuadric3 h2 B1s T2
    have hS2_Q1 : ∀ v ∈ S2, v 0 * (∑ j : Fin 3, Lf j * projFromE0 v j) +
        evalQuadric Bf (projFromE0 v) = 0 := by
      intro v hv; obtain ⟨w, hwS, rfl⟩ := Finset.mem_image.mp hv
      have hproj : projFromE0 (M4'.symm w) = T2.symm (projFromE0 w) := by funext i; fin_cases i <;> rfl
      have hw0 : (M4'.symm w) 0 = w 0 := rfl
      rw [hw0, hproj, hLf_eval, hBf_eval, T2.apply_symm_apply]; exact hstd_Q1 w hwS
    have hS2_conic : ∀ v ∈ S2, projFromE0 v 0 * projFromE0 v 2 - projFromE0 v 1 ^ 2 = 0 := by
      intro v hv; obtain ⟨w, hwS, rfl⟩ := Finset.mem_image.mp hv
      have hproj : projFromE0 (M4'.symm w) = T2.symm (projFromE0 w) := by funext i; fin_cases i <;> rfl
      rw [hproj, ← hT2_con, T2.apply_symm_apply]; exact hstd_conic w hwS
    let ℓ : F[X] := C (Lf 2) * X ^ 2 + C (Lf 1) * X + C (Lf 0)
    let b : F[X] :=
      C (Bf ⟨(2, 2), by decide⟩) * X ^ 4 + C (Bf ⟨(1, 2), by decide⟩) * X ^ 3 +
      C (Bf ⟨(0, 2), by decide⟩ + Bf ⟨(1, 1), by decide⟩) * X ^ 2 +
      C (Bf ⟨(0, 1), by decide⟩) * X + C (Bf ⟨(0, 0), by decide⟩)
    have hℓ_deg : ℓ.natDegree = 2 := by
      have h1 : (C (Lf 1) * X + C (Lf 0)).natDegree ≤ 1 :=
        (natDegree_add_le _ _).trans (max_le ((natDegree_mul_le).trans (by simp)) (by simp))
      have hlt : (C (Lf 1) * X + C (Lf 0)).natDegree < (C (Lf 2) * X ^ 2).natDegree := by
        rw [natDegree_C_mul_X_pow 2 (Lf 2) hLf2]; omega
      dsimp only [ℓ]; rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt hlt,
        natDegree_C_mul_X_pow 2 (Lf 2) hLf2]
    have hℓ_ne : ℓ ≠ 0 := fun h => by rw [h, natDegree_zero] at hℓ_deg; omega
    have hb_deg : b.natDegree ≤ 4 := by dsimp only [b]; compute_degree!
    have hℓ_eval : ∀ x : F, ℓ.eval x = ∑ j : Fin 3, Lf j * rncPoint F 3 (some x) j := fun x => by
      simp [ℓ, Fin.sum_univ_three, rncPoint]; ring
    have hb_eval : ∀ x : F, b.eval x = evalQuadric Bf (rncPoint F 3 (some x)) := fun x => by
      rw [Cubic3.evalQuadric_three_expand]; simp [b, rncPoint]; ring
    let g := EuclideanDomain.gcd ℓ b
    have hg_dvd_ℓ : g ∣ ℓ := EuclideanDomain.gcd_dvd_left ℓ b
    have hg_dvd_b : g ∣ b := EuclideanDomain.gcd_dvd_right ℓ b
    have hg_ne : g ≠ 0 := fun h => hℓ_ne (zero_dvd_iff.mp (h ▸ hg_dvd_ℓ))
    have hg_deg_le : g.natDegree ≤ 2 := by
      rw [← hℓ_deg]; exact Polynomial.natDegree_le_of_dvd hg_dvd_ℓ hℓ_ne
    by_cases hg2 : g.natDegree = 2
    · -- `ℓ ∣ b` → 2 planes (`|S2| ≤ 6`)
      obtain ⟨u, hu⟩ := hg_dvd_ℓ
      have hu_ne : u ≠ 0 := fun h => hℓ_ne (by rw [hu, h, mul_zero])
      have hu_deg : u.natDegree = 0 := by
        have := Polynomial.natDegree_mul hg_ne hu_ne; rw [← hu, hℓ_deg, hg2] at this; omega
      have hℓ_dvd_b : ℓ ∣ b := by
        obtain ⟨q, hq⟩ := hg_dvd_b
        have huC : u = C (u.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hu_deg
        have hu0 : u.coeff 0 ≠ 0 := fun h => hu_ne (by rw [huC, h, map_zero])
        refine ⟨C (u.coeff 0)⁻¹ * q, ?_⟩
        calc b = g * q := hq
          _ = (g * (C (u.coeff 0) * C (u.coeff 0)⁻¹)) * q := by
                rw [← map_mul, mul_inv_cancel₀ hu0, map_one, mul_one]
          _ = ℓ * (C (u.coeff 0)⁻¹ * q) := by
                have hℓu : ℓ = g * C (u.coeff 0) := by rw [hu, ← huC]
                rw [hℓu]; ring
      obtain ⟨q, hq_eq⟩ := hℓ_dvd_b
      have hq_deg : q.natDegree ≤ 2 := by
        by_cases hq0 : q = 0
        · simp [hq0]
        · have := Polynomial.natDegree_mul hℓ_ne hq0; rw [← hq_eq, hℓ_deg] at this; omega
      let w1 : Fin 4 → F := ![0, Lf 0, Lf 1, Lf 2]
      let w2 : Fin 4 → F := ![1, q.coeff 0, q.coeff 1, q.coeff 2]
      have hw1 : w1 ≠ 0 := fun h => hLf2 (by simpa [w1] using congrFun h 3)
      have hw2 : w2 ≠ 0 := fun h => one_ne_zero (α := F) (by simpa [w2] using congrFun h 0)
      have hsub : S2 ⊆ S2.filter (fun v => ∑ j : Fin 4, w1 j * v j = 0) ∪
          S2.filter (fun v => ∑ j : Fin 4, w2 j * v j = 0) := by
        intro v hv
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        by_cases hL0 : ∑ j : Fin 3, Lf j * projFromE0 v j = 0
        · left; exact ⟨hv, by simpa [w1, projFromE0, Fin.sum_univ_four, Fin.sum_univ_three] using hL0⟩
        · right; refine ⟨hv, ?_⟩
          have hu_ne' : projFromE0 v ≠ 0 := fun h0 => hL0 (by simp [h0])
          obtain ⟨cv, hcv, hv_eq⟩ := conicParam_spec hu_ne' (hS2_conic v hv)
          have hvQ := hS2_Q1 v hv; rw [hv_eq] at hvQ hL0
          have hq_coeff : q = C (q.coeff 2) * X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) := by
            ext n; rcases n with _ | _ | _ | n <;> simp [coeff_X_pow]
            exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          cases ht : conicParam (projFromE0 v) with
          | none =>
            rw [ht] at hvQ hL0 hv_eq
            have hB22 : Bf ⟨(2, 2), by decide⟩ = Lf 2 * q.coeff 2 := by
              have h4 := congrArg (fun p : F[X] => p.coeff 4) hq_eq
              have h4l : b.coeff 4 = Bf ⟨(2, 2), by decide⟩ := by
                simp only [b, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
              have h4r : (ℓ * q).coeff 4 = Lf 2 * q.coeff 2 := by
                have hprod : ℓ * q = C (Lf 2 * q.coeff 2) * X ^ 4 +
                    C (Lf 2 * q.coeff 1 + Lf 1 * q.coeff 2) * X ^ 3 +
                    C (Lf 2 * q.coeff 0 + Lf 1 * q.coeff 1 + Lf 0 * q.coeff 2) * X ^ 2 +
                    C (Lf 1 * q.coeff 0 + Lf 0 * q.coeff 1) * X + C (Lf 0 * q.coeff 0) := by
                  conv_lhs => rw [hq_coeff]
                  dsimp only [ℓ]; simp only [map_add, map_mul]; ring
                rw [hprod]; simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
              rw [h4l, h4r] at h4; exact h4
            rw [evalQuadric_smul] at hvQ
            have hv0_eq : v 0 * (cv * Lf 2) + cv ^ 2 * (Lf 2 * q.coeff 2) = 0 := by
              rw [Cubic3.evalQuadric_three_expand] at hvQ
              simp [Fin.sum_univ_three, rncPoint, hB22] at hvQ; linear_combination hvQ
            have hfac : cv * Lf 2 * (v 0 + cv * q.coeff 2) = 0 := by linear_combination hv0_eq
            have h0 := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hcv hLf2)
            have hv1 : v 1 = 0 := by have := congrFun hv_eq 0; simpa [projFromE0, rncPoint] using this
            have hv2 : v 2 = 0 := by have := congrFun hv_eq 1; simpa [projFromE0, rncPoint] using this
            have hv3 : v 3 = cv := by have := congrFun hv_eq 2; simpa [projFromE0, rncPoint] using this
            simp [w2, Fin.sum_univ_four, hv1, hv2, hv3]; linear_combination h0
          | some x =>
            rw [ht] at hvQ hL0 hv_eq
            rw [evalQuadric_smul, ← hb_eval, hq_eq, eval_mul] at hvQ
            have hLx : ∑ j : Fin 3, Lf j * (cv • rncPoint F 3 (some x)) j = cv * ℓ.eval x := by
              rw [hℓ_eval, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by simp; ring
            rw [hLx] at hvQ hL0
            have hfac : (cv * ℓ.eval x) * (v 0 + cv * q.eval x) = 0 := by linear_combination hvQ
            have h0 := (mul_eq_zero.mp hfac).resolve_left hL0
            have hv1 : v 1 = cv := by have := congrFun hv_eq 0; simpa [projFromE0, rncPoint] using this
            have hv2 : v 2 = cv * x := by have := congrFun hv_eq 1; simpa [projFromE0, rncPoint] using this
            have hv3 : v 3 = cv * x ^ 2 := by have := congrFun hv_eq 2; simpa [projFromE0, rncPoint] using this
            rw [hq_coeff] at h0; simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X] at h0
            simp [w2, Fin.sum_univ_four, hv1, hv2, hv3]; linear_combination h0
      have hc1 := plane_card_le_three_of_arc harc2 w1 hw1
      have hc2 := plane_card_le_three_of_arc harc2 w2 hw2
      have hle6 : S2.card ≤ 6 := by
        calc S2.card ≤ (S2.filter (fun v => ∑ j : Fin 4, w1 j * v j = 0) ∪
              S2.filter (fun v => ∑ j : Fin 4, w2 j * v j = 0)).card := Finset.card_le_card hsub
          _ ≤ (S2.filter (fun v => ∑ j : Fin 4, w1 j * v j = 0)).card +
              (S2.filter (fun v => ∑ j : Fin 4, w2 j * v j = 0)).card := Finset.card_union_le _ _
          _ ≤ 3 + 3 := Nat.add_le_add hc1 hc2
      omega
    · by_cases hg1 : g.natDegree = 1
      · -- `deg g = 1` → twisted cubic `d = 3`
        obtain ⟨m, hm_eq⟩ := hg_dvd_ℓ
        obtain ⟨q₃, hq3_eq⟩ := hg_dvd_b
        have hm_ne : m ≠ 0 := fun h => hℓ_ne (by rw [hm_eq, h, mul_zero])
        have hm_deg : m.natDegree = 1 := by
          have := Polynomial.natDegree_mul hg_ne hm_ne; rw [← hm_eq, hℓ_deg, hg1] at this; omega
        have hq3_deg : q₃.natDegree ≤ 3 := by
          by_cases hq0 : q₃ = 0
          · simp [hq0]
          · have := Polynomial.natDegree_mul hg_ne hq0; rw [← hq3_eq, hg1] at this; omega
        have hm1 : m.coeff 1 ≠ 0 := by
          intro h0; have := Polynomial.leadingCoeff_ne_zero.mpr hm_ne
          rw [leadingCoeff, hm_deg] at this; exact this h0
        have hm_poly : m = C (m.coeff 1) * X + C (m.coeff 0) := by
          ext n; rcases n with _ | _ | n <;> simp
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hq3_poly : q₃ = C (q₃.coeff 3) * X ^ 3 + C (q₃.coeff 2) * X ^ 2 +
            C (q₃.coeff 1) * X + C (q₃.coeff 0) := by
          ext n; rcases n with _ | _ | _ | _ | n <;> simp [coeff_X_pow]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        let r' : F := -m.coeff 0 / m.coeff 1
        have hmr' : m.eval r' = 0 := by
          rw [hm_poly]; simp only [r', eval_add, eval_mul, eval_C, eval_X]; field_simp [hm1]; ring
        have hq3r' : q₃.eval r' ≠ 0 := by
          intro h0
          have hdvd_g : g * (X - C r') ∣ g := EuclideanDomain.dvd_gcd
            (by rw [hm_eq]; exact mul_dvd_mul_left g (Polynomial.dvd_iff_isRoot.mpr hmr'))
            (by rw [hq3_eq]; exact mul_dvd_mul_left g (Polynomial.dvd_iff_isRoot.mpr h0))
          have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd_g hg_ne
          rw [Polynomial.natDegree_mul hg_ne (X_sub_C_ne_zero r'), natDegree_X_sub_C] at hdeg_le; omega
        let Mlin : (Fin 4 → F) →ₗ[F] (Fin 4 → F) :=
          { toFun := fun v =>
              ![-(q₃.coeff 0 * v 0 + q₃.coeff 1 * v 1 + q₃.coeff 2 * v 2 + q₃.coeff 3 * v 3),
                m.coeff 0 * v 0 + m.coeff 1 * v 1,
                m.coeff 0 * v 1 + m.coeff 1 * v 2,
                m.coeff 0 * v 2 + m.coeff 1 * v 3]
            map_add' := fun x y => by funext i; fin_cases i <;> simp <;> ring
            map_smul' := fun c x => by funext i; fin_cases i <;> simp <;> ring }
        have hMinj : Function.Injective Mlin := by
          rw [injective_iff_map_eq_zero]; intro v hv
          have h0 := congrFun hv 0; have h1 := congrFun hv 1
          have h2' := congrFun hv 2; have h3 := congrFun hv 3
          simp [Mlin] at h0 h1 h2' h3
          have hv1 : v 1 = r' * v 0 := by dsimp only [r']; field_simp [hm1]; linear_combination h1
          have hv2 : v 2 = r' ^ 2 * v 0 := by
            have : m.coeff 1 * v 2 = -m.coeff 0 * v 1 := by linear_combination h2'
            dsimp only [r'] at hv1 ⊢; rw [hv1] at this; field_simp [hm1] at this ⊢; linear_combination this
          have hv3 : v 3 = r' ^ 3 * v 0 := by
            have : m.coeff 1 * v 3 = -m.coeff 0 * v 2 := by linear_combination h3
            dsimp only [r'] at hv2 ⊢; rw [hv2] at this; field_simp [hm1] at this ⊢; linear_combination this
          have hv0_eq : -(q₃.eval r' * v 0) = 0 := by
            rw [hq3_poly]; simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
            rw [hv1, hv2, hv3] at h0; linear_combination h0
          have hv0 : v 0 = 0 := (mul_eq_zero.mp (neg_eq_zero.mp hv0_eq)).resolve_left hq3r'
          funext i; fin_cases i
          · exact hv0
          · simp [hv1, hv0]
          · simp [hv2, hv0]
          · simp [hv3, hv0]
        let Meq : (Fin 4 → F) ≃ₗ[F] (Fin 4 → F) :=
          LinearEquiv.ofBijective Mlin ⟨hMinj, LinearMap.surjective_of_injective hMinj⟩
        let r : F := -g.coeff 0 / g.coeff 1
        have hg1_ne : g.coeff 1 ≠ 0 := by
          intro h0; have := Polynomial.leadingCoeff_ne_zero.mpr hg_ne
          rw [leadingCoeff, hg1] at this; exact this h0
        have hg_poly : g = C (g.coeff 1) * X + C (g.coeff 0) := by
          ext n; rcases n with _ | _ | n <;> simp
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        let S2' := S2.erase ![1, 0, 0, 0]
        let Traw : Finset (Option F) := (S2'.image (fun v => conicParam (projFromE0 v))).erase (some r)
        have hTraw_card : (Fintype.card F + 3) / 2 ≤ Traw.card := by
          have hinj_cp := conicParam_injOn_of_arc harc2 hP2 Finset.Subset.rfl
            (fun v hv => hS2_conic v (Finset.mem_erase.mp hv).2)
          have h1 := Finset.pred_card_le_card_erase
            (s := S2'.image (fun v => conicParam (projFromE0 v))) (a := some r)
          rw [Finset.card_image_of_injOn hinj_cp, Finset.card_erase_of_mem hP2, hS2_card] at h1
          dsimp only [Traw]; omega
        refine elim_rnc3_subset hodd hq hHR3 harc2 hrank2 Meq Traw hTraw_card fun t ht => ?_
        have ht_ner : t ≠ some r := (Finset.mem_erase.mp ht).1
        obtain ⟨v, hvS2', htv⟩ := Finset.mem_image.mp (Finset.mem_erase.mp ht).2
        have hvS2 : v ∈ S2 := (Finset.mem_erase.mp hvS2').2
        obtain ⟨cv, hcv, hv_eq⟩ := conicParam_spec
          (projFromE0_ne_zero_of_mem_erase harc2 hP2 hvS2') (hS2_conic v hvS2)
        rw [htv] at hv_eq
        have hvQ := hS2_Q1 v hvS2; rw [hv_eq] at hvQ
        cases t with
        | none =>
          have hL2_eq : Lf 2 = g.coeff 1 * m.coeff 1 := by
            have := congrArg (fun p : F[X] => p.coeff 2) hm_eq
            have hprod : g * m = C (g.coeff 1 * m.coeff 1) * X ^ 2 +
                C (g.coeff 1 * m.coeff 0 + g.coeff 0 * m.coeff 1) * X + C (g.coeff 0 * m.coeff 0) := by
              conv_lhs => rw [hg_poly, hm_poly]
              simp only [map_add, map_mul]; ring
            rw [hprod] at this
            simp only [ℓ, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at this
            simpa using this
          have hB4_eq : Bf ⟨(2, 2), by decide⟩ = g.coeff 1 * q₃.coeff 3 := by
            have := congrArg (fun p : F[X] => p.coeff 4) hq3_eq
            have hprod : g * q₃ = C (g.coeff 1 * q₃.coeff 3) * X ^ 4 +
                C (g.coeff 1 * q₃.coeff 2 + g.coeff 0 * q₃.coeff 3) * X ^ 3 +
                C (g.coeff 1 * q₃.coeff 1 + g.coeff 0 * q₃.coeff 2) * X ^ 2 +
                C (g.coeff 1 * q₃.coeff 0 + g.coeff 0 * q₃.coeff 1) * X + C (g.coeff 0 * q₃.coeff 0) := by
              conv_lhs => rw [hg_poly, hq3_poly]
              simp only [map_add, map_mul]; ring
            rw [hprod] at this
            simp only [b, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at this
            simpa using this
          rw [evalQuadric_smul, Cubic3.evalQuadric_three_expand] at hvQ
          have hv0_eq : g.coeff 1 * cv * (v 0 * m.coeff 1 + cv * q₃.coeff 3) = 0 := by
            simp [Fin.sum_univ_three, rncPoint, hL2_eq, hB4_eq] at hvQ; linear_combination hvQ
          have hrel := (mul_eq_zero.mp hv0_eq).resolve_left (mul_ne_zero hg1_ne hcv)
          refine ⟨cv / m.coeff 1, div_ne_zero hcv hm1, ?_⟩
          have hveq : (cv / m.coeff 1) • Meq (rncPoint F 4 none) = v := by
            funext i; fin_cases i
            · simp [Meq, Mlin, rncPoint]; field_simp [hm1]; linear_combination -hrel
            · have := congrFun hv_eq 0; simp [Meq, Mlin, rncPoint, projFromE0] at this ⊢; exact this.symm
            · have := congrFun hv_eq 1; simp [Meq, Mlin, rncPoint, projFromE0] at this ⊢; exact this.symm
            · have := congrFun hv_eq 2; simp [Meq, Mlin, rncPoint, projFromE0] at this ⊢
              rw [div_mul_cancel₀ _ hm1]; exact this.symm
          rwa [hveq]
        | some x =>
          have hxr : x ≠ r := fun h => ht_ner (congrArg some h)
          have hgx : g.eval x ≠ 0 := by
            rw [hg_poly]; simp only [eval_add, eval_mul, eval_C, eval_X]
            intro h0; apply hxr; dsimp only [r]; field_simp [hg1_ne]; linear_combination h0
          rw [evalQuadric_smul, ← hb_eval, hq3_eq, eval_mul] at hvQ
          have hLx : ∑ j : Fin 3, Lf j * (cv • rncPoint F 3 (some x)) j = cv * (g.eval x * m.eval x) := by
            rw [← eval_mul, ← hm_eq, hℓ_eval, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by simp; ring
          rw [hLx] at hvQ
          have hrel : v 0 * m.eval x + cv * q₃.eval x = 0 := by
            have : cv * g.eval x * (v 0 * m.eval x + cv * q₃.eval x) = 0 := by linear_combination hvQ
            exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hcv hgx)
          have hmx : m.eval x ≠ 0 := by
            intro hm0; rw [hm0, mul_zero, zero_add] at hrel
            have hq0 := (mul_eq_zero.mp hrel).resolve_left hcv
            have hx_eq : x = r' := by
              rw [hm_poly] at hm0; simp only [eval_add, eval_mul, eval_C, eval_X] at hm0
              dsimp only [r']; field_simp [hm1]; linear_combination hm0
            exact hq3r' (hx_eq ▸ hq0)
          refine ⟨cv / m.eval x, div_ne_zero hcv hmx, ?_⟩
          have hveq : (cv / m.eval x) • Meq (rncPoint F 4 (some x)) = v := by
            funext i; fin_cases i
            · simp [Meq, Mlin, rncPoint]
              have hq3x : q₃.coeff 0 + q₃.coeff 1 * x + q₃.coeff 2 * x ^ 2 + q₃.coeff 3 * x ^ 3 =
                  q₃.eval x := by rw [hq3_poly]; simp; ring
              field_simp [hmx]; linear_combination -hrel - cv * hq3x
            · have := congrFun hv_eq 0; simp [Meq, Mlin, rncPoint, projFromE0] at this ⊢
              have hmx' : m.coeff 0 + m.coeff 1 * x = m.eval x := by rw [hm_poly]; simp; ring
              rw [hmx', div_mul_cancel₀ _ hmx]; exact this.symm
            · have := congrFun hv_eq 1; simp [Meq, Mlin, rncPoint, projFromE0] at this ⊢
              have hmx' : m.coeff 0 * x + m.coeff 1 * x ^ 2 = x * m.eval x := by rw [hm_poly]; simp; ring
              rw [hmx']; field_simp [hmx]; linear_combination this.symm
            · have := congrFun hv_eq 2; simp [Meq, Mlin, rncPoint, projFromE0] at this ⊢
              have hmx' : m.coeff 0 * x ^ 2 + m.coeff 1 * x ^ 3 = x ^ 2 * m.eval x := by rw [hm_poly]; simp; ring
              rw [hmx']; field_simp [hmx]; linear_combination this.symm
          rwa [hveq]
      · -- `deg g = 0` → lifted `R₄` at `d = 4`
        have hg0 : g.natDegree = 0 := by omega
        let π : (Fin 5 → F) →ₗ[F] (Fin 4 → F) :=
          { toFun := fun v =>
              ![-(b.coeff 0 * v 0 + b.coeff 1 * v 1 + b.coeff 2 * v 2 + b.coeff 3 * v 3 + b.coeff 4 * v 4),
                Lf 0 * v 0 + Lf 1 * v 1 + Lf 2 * v 2,
                Lf 0 * v 1 + Lf 1 * v 2 + Lf 2 * v 3,
                Lf 0 * v 2 + Lf 1 * v 3 + Lf 2 * v 4]
            map_add' := fun x y => by funext i; fin_cases i <;> simp <;> ring
            map_smul' := fun c x => by funext i; fin_cases i <;> simp <;> ring }
        have hπ_ker_dim : Module.finrank F (LinearMap.ker π) = 1 := by
          have hsurj : Function.Surjective π := by
            by_contra hns
            have hlt : Module.finrank F (LinearMap.range π) < 4 := by
              have hle : Module.finrank F (LinearMap.range π) ≤ 4 :=
                (Submodule.finrank_le _).trans (by rw [Module.finrank_fin_fun])
              rcases hle.eq_or_lt with heq | hlt
              · exfalso; apply hns; rw [← LinearMap.range_eq_top]
                exact Submodule.eq_top_of_finrank_eq (by rw [heq, Module.finrank_fin_fun])
              · exact hlt
            let ψ : (Fin 4 → F) →ₗ[F] (Fin 5 → F) :=
              { toFun := fun w j => ∑ i : Fin 4, w i * π (Pi.single j 1) i
                map_add' := fun x y => by funext j; simp [add_mul, Finset.sum_add_distrib]
                map_smul' := fun c x => by funext j; simp [Finset.mul_sum, mul_assoc] }
            have hker_ψ : 0 < Module.finrank F (LinearMap.ker ψ) := by
              have h1 := LinearMap.finrank_range_add_finrank_ker ψ
              let A : Matrix (Fin 4) (Fin 5) F := fun i j => π (Pi.single j 1) i
              have hπ_eq : ∀ v : Fin 5 → F, π v = A.mulVec v := fun v => by
                have hv : v = ∑ j : Fin 5, v j • Pi.single j (1 : F) := by funext k; simp [Pi.single_apply]
                conv_lhs => rw [hv, map_sum]
                funext i; simp [A, Matrix.mulVec, dotProduct, map_smul, Finset.sum_apply, mul_comm]
              have hψ_eq : ∀ w : Fin 4 → F, ψ w = A.transpose.mulVec w := fun w => by
                funext j
                change ∑ i : Fin 4, w i * π (Pi.single j 1) i = ∑ i : Fin 4, A.transpose j i * w i
                exact Finset.sum_congr rfl fun i _ => mul_comm (w i) (π (Pi.single j 1) i)
              have hrg_eq : Module.finrank F (LinearMap.range ψ) = Module.finrank F (LinearMap.range π) := by
                have h1' : LinearMap.range ψ = LinearMap.range A.transpose.mulVecLin := by
                  ext y; simp only [LinearMap.mem_range]
                  constructor
                  · rintro ⟨w, rfl⟩; exact ⟨w, (hψ_eq w).symm⟩
                  · rintro ⟨w, rfl⟩; exact ⟨w, hψ_eq w⟩
                have h2' : LinearMap.range π = LinearMap.range A.mulVecLin := by
                  ext y; simp only [LinearMap.mem_range]
                  constructor
                  · rintro ⟨v, rfl⟩; exact ⟨v, (hπ_eq v).symm⟩
                  · rintro ⟨v, rfl⟩; exact ⟨v, hπ_eq v⟩
                rw [h1', h2']; exact Matrix.rank_transpose A
              rw [hrg_eq, Module.finrank_fin_fun] at h1; omega
            have hne : LinearMap.ker ψ ≠ ⊥ := by
              intro hbot; rw [hbot, finrank_bot] at hker_ψ; omega
            obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
            have hpoly_zero : C (w 0) * b = (C (w 3) * X ^ 2 + C (w 2) * X + C (w 1)) * ℓ := by
              have hb_poly : b = C (b.coeff 4) * X ^ 4 + C (b.coeff 3) * X ^ 3 +
                  C (b.coeff 2) * X ^ 2 + C (b.coeff 1) * X + C (b.coeff 0) := by
                ext n; rcases n with _ | _ | _ | _ | _ | n <;> simp [coeff_X_pow]
                exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
              have hj : ∀ j : Fin 5, ∑ i : Fin 4, w i * π (Pi.single j 1) i = 0 := fun j =>
                congrFun (LinearMap.mem_ker.mp hw_mem) j
              have h0 := hj 0; have h1 := hj 1; have h2' := hj 2; have h3 := hj 3; have h4 := hj 4
              simp [π, Fin.sum_univ_four, Pi.single_apply] at h0 h1 h2' h3 h4
              have hprod : (C (w 3) * X ^ 2 + C (w 2) * X + C (w 1)) * ℓ =
                  C (w 3 * Lf 2) * X ^ 4 + C (w 3 * Lf 1 + w 2 * Lf 2) * X ^ 3 +
                  C (w 3 * Lf 0 + w 2 * Lf 1 + w 1 * Lf 2) * X ^ 2 +
                  C (w 2 * Lf 0 + w 1 * Lf 1) * X + C (w 1 * Lf 0) := by
                dsimp only [ℓ]; simp only [map_add, map_mul]; ring
              rw [hprod]
              ext n
              rcases n with _ | _ | _ | _ | _ | n
              · simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num; linear_combination -h0
              · simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num; linear_combination -h1
              · simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num; linear_combination -h2'
              · simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num; linear_combination -h3
              · simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num; linear_combination -h4
              · have hdegL : (C (w 0) * b).natDegree ≤ 4 :=
                  (natDegree_mul_le).trans (by rw [natDegree_C]; omega)
                have hdegR : (C (w 3 * Lf 2) * X ^ 4 + C (w 3 * Lf 1 + w 2 * Lf 2) * X ^ 3 +
                    C (w 3 * Lf 0 + w 2 * Lf 1 + w 1 * Lf 2) * X ^ 2 +
                    C (w 2 * Lf 0 + w 1 * Lf 1) * X + C (w 1 * Lf 0)).natDegree ≤ 4 := by compute_degree!
                rw [coeff_eq_zero_of_natDegree_lt (by omega : _ < n + 5),
                    coeff_eq_zero_of_natDegree_lt (by omega : _ < n + 5)]
            by_cases hw0 : w 0 = 0
            · rw [hw0, map_zero, zero_mul] at hpoly_zero
              have hq0 := (mul_eq_zero.mp hpoly_zero.symm).resolve_right hℓ_ne
              apply hw_ne; funext i; fin_cases i
              · exact hw0
              · have := congrArg (fun p : F[X] => p.coeff 0) hq0; simpa [coeff_X_pow] using this
              · have := congrArg (fun p : F[X] => p.coeff 1) hq0; simpa [coeff_X_pow] using this
              · have := congrArg (fun p : F[X] => p.coeff 2) hq0; simpa [coeff_X_pow] using this
            · have hℓ_dvd_b : ℓ ∣ b := by
                refine ⟨C (w 0)⁻¹ * (C (w 3) * X ^ 2 + C (w 2) * X + C (w 1)), ?_⟩
                calc b = C (w 0)⁻¹ * (C (w 0) * b) := by
                      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hw0, map_one, one_mul]
                  _ = _ := by rw [hpoly_zero]; ring
              have := Polynomial.natDegree_le_of_dvd (EuclideanDomain.dvd_gcd dvd_rfl hℓ_dvd_b) hg_ne
              dsimp only [g] at hg0; omega
          have h1 := LinearMap.finrank_range_add_finrank_ker π
          rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at h1
          omega
        have hne_ker : LinearMap.ker π ≠ ⊥ := by
          intro hbot; rw [hbot, finrank_bot] at hπ_ker_dim; omega
        obtain ⟨Q, hQ_mem, hQ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_ker
        have hker_eq : ∀ v, π v = 0 ↔ ∃ c : F, v = c • Q := by
          have hspan := eq_span_singleton_of_mem_of_finrank_eq_one hπ_ker_dim hQ_mem hQ_ne
          intro v; rw [← LinearMap.mem_ker, hspan, Submodule.mem_span_singleton]
          exact ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩
        have hQ_not_rnc : Q ∉ rationalNormalCone 4 := by
          rintro (⟨c, x, hQx⟩ | hQinf)
          · have hc_ne : c ≠ 0 := by
              intro hc0; apply hQ_ne; funext i; simp [hQx i, hc0]
            have hQ_eq : Q = c • rncPoint F 5 (some x) := by
              funext i; fin_cases i <;> simp [rncPoint, hQx]
            have hπ0 : π (rncPoint F 5 (some x)) = 0 := by
              have := LinearMap.mem_ker.mp hQ_mem
              rw [hQ_eq, map_smul] at this
              exact (smul_eq_zero.mp this).resolve_left hc_ne
            have h1 := congrFun hπ0 1; have h0 := congrFun hπ0 0
            simp [π, rncPoint] at h0 h1
            have hℓx : ℓ.eval x = 0 := by
              simp only [ℓ, eval_add, eval_mul, eval_pow, eval_C, eval_X]; linear_combination h1
            have hbx : b.eval x = 0 := by
              have hb_poly : b = C (b.coeff 4) * X ^ 4 + C (b.coeff 3) * X ^ 3 +
                  C (b.coeff 2) * X ^ 2 + C (b.coeff 1) * X + C (b.coeff 0) := by
                ext n; rcases n with _ | _ | _ | _ | _ | n <;> simp [coeff_X_pow]
                exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
              rw [hb_poly]; simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]; linear_combination -h0
            have hdvd : X - C x ∣ g := EuclideanDomain.dvd_gcd
              (Polynomial.dvd_iff_isRoot.mpr hℓx) (Polynomial.dvd_iff_isRoot.mpr hbx)
            have := Polynomial.natDegree_le_of_dvd hdvd hg_ne; rw [natDegree_X_sub_C] at this; omega
          · have hQ4 : Q 4 ≠ 0 := by
              intro h4; apply hQ_ne; funext i
              by_cases hi : (i : ℕ) < 4
              · exact hQinf i hi
              · have : i = 4 := Fin.ext (by omega); subst this; exact h4
            have hQ0 : Q 0 = 0 := hQinf 0 (by decide)
            have hQ1 : Q 1 = 0 := hQinf 1 (by decide)
            have hQ2 : Q 2 = 0 := hQinf 2 (by decide)
            have hQ3 : Q 3 = 0 := hQinf 3 (by decide)
            have h3 := congrFun (LinearMap.mem_ker.mp hQ_mem) 3
            simp [π, hQ0, hQ1, hQ2, hQ3] at h3
            exact hLf2 (h3.resolve_right hQ4)
        let S2' := S2.erase ![1, 0, 0, 0]
        let Tset : Finset (Option F) := S2'.image (fun v => conicParam (projFromE0 v))
        have hinj_cp := conicParam_injOn_of_arc harc2 hP2 Finset.Subset.rfl
          (fun v hv => hS2_conic v (Finset.mem_erase.mp hv).2)
        have hTset_card : (Fintype.card F + 5) / 2 ≤ Tset.card := by
          dsimp only [Tset]
          rw [Finset.card_image_of_injOn hinj_cp, Finset.card_erase_of_mem hP2, hS2_card]; omega
        refine elim_lifted_rnc4 hodd hq hHR3 harc2 π Q hQ_not_rnc hker_eq Tset hTset_card ?_ ?_
        · intro t ht
          obtain ⟨v, hvS2', htv⟩ := Finset.mem_image.mp ht
          have hvS2 : v ∈ S2 := (Finset.mem_erase.mp hvS2').2
          obtain ⟨cv, hcv, hv_eq⟩ := conicParam_spec
            (projFromE0_ne_zero_of_mem_erase harc2 hP2 hvS2') (hS2_conic v hvS2)
          rw [htv] at hv_eq
          have hvQ := hS2_Q1 v hvS2; rw [hv_eq] at hvQ
          cases t with
          | none =>
            rw [evalQuadric_smul, Cubic3.evalQuadric_three_expand] at hvQ
            have hrel : v 0 * Lf 2 + cv * Bf ⟨(2, 2), by decide⟩ = 0 := by
              have : cv * (v 0 * Lf 2 + cv * Bf ⟨(2, 2), by decide⟩) = 0 := by
                simp [Fin.sum_univ_three, rncPoint] at hvQ; linear_combination hvQ
              exact (mul_eq_zero.mp this).resolve_left hcv
            have hb4 : b.coeff 4 = Bf ⟨(2, 2), by decide⟩ := by
              simp only [b, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
            refine ⟨cv / Lf 2, div_ne_zero hcv hLf2, ?_⟩
            have hveq : (cv / Lf 2) • π (rncPoint F 5 none) = v := by
              funext i; fin_cases i
              · simp [π, rncPoint, hb4]; field_simp [hLf2]; linear_combination -hrel
              · have := congrFun hv_eq 0; simp [π, rncPoint, projFromE0] at this ⊢; exact this.symm
              · have := congrFun hv_eq 1; simp [π, rncPoint, projFromE0] at this ⊢; exact this.symm
              · have := congrFun hv_eq 2; simp [π, rncPoint, projFromE0] at this ⊢
                rw [div_mul_cancel₀ _ hLf2]; exact this.symm
            rwa [hveq]
          | some x =>
            rw [evalQuadric_smul, ← hb_eval] at hvQ
            have hLx : ∑ j : Fin 3, Lf j * (cv • rncPoint F 3 (some x)) j = cv * ℓ.eval x := by
              rw [hℓ_eval, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by simp; ring
            rw [hLx] at hvQ
            have hrel : v 0 * ℓ.eval x + cv * b.eval x = 0 := by
              have : cv * (v 0 * ℓ.eval x + cv * b.eval x) = 0 := by linear_combination hvQ
              exact (mul_eq_zero.mp this).resolve_left hcv
            have hℓx : ℓ.eval x ≠ 0 := by
              intro h0; rw [h0, mul_zero, zero_add] at hrel
              have hbx := (mul_eq_zero.mp hrel).resolve_left hcv
              have hdvd : X - C x ∣ g := EuclideanDomain.dvd_gcd
                (Polynomial.dvd_iff_isRoot.mpr h0) (Polynomial.dvd_iff_isRoot.mpr hbx)
              have := Polynomial.natDegree_le_of_dvd hdvd hg_ne; rw [natDegree_X_sub_C] at this; omega
            refine ⟨cv / ℓ.eval x, div_ne_zero hcv hℓx, ?_⟩
            have hveq : (cv / ℓ.eval x) • π (rncPoint F 5 (some x)) = v := by
              have hb_poly : b = C (b.coeff 4) * X ^ 4 + C (b.coeff 3) * X ^ 3 +
                  C (b.coeff 2) * X ^ 2 + C (b.coeff 1) * X + C (b.coeff 0) := by
                ext n; rcases n with _ | _ | _ | _ | _ | n <;> simp [coeff_X_pow]
                exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
              funext i; fin_cases i
              · simp [π, rncPoint]
                have hbx' : b.coeff 0 + b.coeff 1 * x + b.coeff 2 * x ^ 2 + b.coeff 3 * x ^ 3 +
                    b.coeff 4 * x ^ 4 = b.eval x := by rw [hb_poly]; simp; ring
                field_simp [hℓx]; linear_combination -hrel - cv * hbx'
              · have := congrFun hv_eq 0; simp [π, rncPoint, projFromE0] at this ⊢
                have hℓx' : Lf 0 + Lf 1 * x + Lf 2 * x ^ 2 = ℓ.eval x := by simp [ℓ]; ring
                rw [hℓx', div_mul_cancel₀ _ hℓx]; exact this.symm
              · have := congrFun hv_eq 1; simp [π, rncPoint, projFromE0] at this ⊢
                have hℓx' : Lf 0 * x + Lf 1 * x ^ 2 + Lf 2 * x ^ 3 = x * ℓ.eval x := by simp [ℓ]; ring
                rw [hℓx']; field_simp [hℓx]; linear_combination this.symm
              · have := congrFun hv_eq 2; simp [π, rncPoint, projFromE0] at this ⊢
                have hℓx' : Lf 0 * x ^ 2 + Lf 1 * x ^ 3 + Lf 2 * x ^ 4 = x ^ 2 * ℓ.eval x := by simp [ℓ]; ring
                rw [hℓx']; field_simp [hℓx]; linear_combination this.symm
            rwa [hveq]
        · intro t₁ h1 t₂ h2 a ha hprop
          have hℓ_ne_t : ∀ t ∈ Tset, projFromE0 (π (rncPoint F 5 t)) ≠ 0 := fun t ht => by
            obtain ⟨v, hvS2', htv⟩ := Finset.mem_image.mp ht
            cases t with
            | none => intro h0; exact hLf2 (by simpa [π, rncPoint, projFromE0] using congrFun h0 2)
            | some x =>
              intro h0
              have hℓ0 : ℓ.eval x = 0 := by
                have := congrFun h0 0; simp [π, rncPoint, projFromE0] at this
                simp only [ℓ, eval_add, eval_mul, eval_pow, eval_C, eval_X]; linear_combination this
              have hvS2 := (Finset.mem_erase.mp hvS2').2
              obtain ⟨cv, hcv, hv_eq⟩ := conicParam_spec
                (projFromE0_ne_zero_of_mem_erase harc2 hP2 hvS2') (hS2_conic v hvS2)
              rw [htv] at hv_eq
              have hvQ := hS2_Q1 v hvS2; rw [hv_eq, evalQuadric_smul, ← hb_eval] at hvQ
              have hLx : ∑ j : Fin 3, Lf j * (cv • rncPoint F 3 (some x)) j = 0 := by
                rw [show ∑ j : Fin 3, Lf j * (cv • rncPoint F 3 (some x)) j = cv * ℓ.eval x by
                  rw [hℓ_eval, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by simp; ring]
                rw [hℓ0, mul_zero]
              rw [hLx, mul_zero, zero_add] at hvQ
              have hbx := (mul_eq_zero.mp hvQ).resolve_left (pow_ne_zero 2 hcv)
              have hdvd : X - C x ∣ g := EuclideanDomain.dvd_gcd
                (Polynomial.dvd_iff_isRoot.mpr hℓ0) (Polynomial.dvd_iff_isRoot.mpr hbx)
              have := Polynomial.natDegree_le_of_dvd hdvd hg_ne; rw [natDegree_X_sub_C] at this; omega
          have h1_ne := hℓ_ne_t t₁ h1; have h2_ne := hℓ_ne_t t₂ h2
          cases t₁ with
          | none =>
            cases t₂ with
            | none => rfl
            | some x =>
              have h0 := congrFun hprop 1; simp [π, rncPoint] at h0
              have h0' : Lf 0 + Lf 1 * x + Lf 2 * x ^ 2 = 0 := by
                rcases h0 with ha0 | hlin
                · exact (ha ha0).elim
                · exact hlin
              exfalso; apply h2_ne; funext i; fin_cases i
              · simp [π, rncPoint, projFromE0]; linear_combination h0'
              · simp [π, rncPoint, projFromE0]; linear_combination x * h0'
              · simp [π, rncPoint, projFromE0]; linear_combination x ^ 2 * h0'
          | some x =>
            cases t₂ with
            | none =>
              have h0 := congrFun hprop 1; simp [π, rncPoint] at h0
              exfalso; apply h1_ne; funext i; fin_cases i
              · simp [π, rncPoint, projFromE0]; linear_combination h0
              · simp [π, rncPoint, projFromE0]; linear_combination x * h0
              · simp [π, rncPoint, projFromE0]; linear_combination x ^ 2 * h0
            | some y =>
              have hp1 := congrFun hprop 1; have hp2 := congrFun hprop 2
              simp [π, rncPoint] at hp1 hp2
              have hℓx : Lf 0 + Lf 1 * x + Lf 2 * x ^ 2 ≠ 0 := by
                intro h0; apply h1_ne; funext i; fin_cases i
                · simp [π, rncPoint, projFromE0]; linear_combination h0
                · simp [π, rncPoint, projFromE0]; linear_combination x * h0
                · simp [π, rncPoint, projFromE0]; linear_combination x ^ 2 * h0
              have hdiff : (Lf 0 + Lf 1 * x + Lf 2 * x ^ 2) * (x - y) = 0 := by
                linear_combination hp2 - y * hp1
              exact congrArg some (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hℓx))

set_option maxHeartbeats 800000 in
/-- **Case 2 (`L₁, L₂` linearly independent and `F` reducible over `AlgebraicClosure F`):**
Impossible for an arc `S ⊂ F⁴` with `P = ![1, 0, 0, 0] ∈ S`, `(q + 7)/2 ≤ |S|`, `h(S) = 8`,
and `(HR3)` over odd `q ≥ 205`. -/
theorem elim_case2_cubic_reducible
    (hodd : Odd (Fintype.card F)) (hq : 205 ≤ Fintype.card F) (hHR3 : HypothesisHR3.{u})
    {S : Finset (Fin 4 → F)} (harc : IsArc F S) (hP : (![1, 0, 0, 0] : Fin 4 → F) ∈ S)
    (hS : (Fintype.card F + 7) / 2 ≤ S.card)
    (hrank : Module.finrank F (quadraticEvaluation (fun x : S => x.1)).range = 8)
    (Q₁ Q₂ : Quadric F 4)
    (hQ1 : ∀ v ∈ S, evalQuadric Q₁ v = 0) (hQ2 : ∀ v ∈ S, evalQuadric Q₂ v = 0)
    (hL_li : LinearIndependent F ![quadric4L Q₁, quadric4L Q₂])
    (hred : ∃ (M : Fin 3 → AlgebraicClosure F) (CK : Quadric (AlgebraicClosure F) 3),
      M ≠ 0 ∧ CK ≠ 0 ∧
      ∀ u : Fin 3 → AlgebraicClosure F,
        ((Cubic3.pencilCubic (quadric4L Q₁) (quadric4L Q₂) (quadric4B Q₁) (quadric4B Q₂)).map
          (algebraMap F (AlgebraicClosure F))).eval u =
          (∑ i : Fin 3, M i * u i) * evalQuadric CK u) : False := by
  classical
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_odd_card hodd
  let K := AlgebraicClosure F
  let f : F →+* K := algebraMap F K
  obtain ⟨M, CK, hM_ne, hCK_ne, hfac⟩ := hred
  let L₁ := quadric4L Q₁; let L₂ := quadric4L Q₂
  let B₁ := quadric4B Q₁; let B₂ := quadric4B Q₂
  obtain ⟨_, hSbar_card, hSbar_arc⟩ := projected_arc_of_isArc harc hP
  let S' := S.erase ![1, 0, 0, 0]
  let Sbar := S'.image projFromE0
  let Sbar_C : Finset (Fin 3 → F) := Sbar.filter (fun u => ∑ i : Fin 3, M i * f (u i) ≠ 0)
  have hSbarC_card : S.card - 3 ≤ Sbar_C.card := by
    have hline := arc_three_line_card_le_two f hSbar_arc M hM_ne
    have hsplit := Finset.card_filter_add_card_filter_not (s := Sbar)
      (fun u : Fin 3 → F => ∑ i : Fin 3, M i * f (u i) = 0)
    change (Sbar.filter (fun u : Fin 3 → F => ∑ i : Fin 3, M i * f (u i) = 0)).card + Sbar_C.card = Sbar.card at hsplit
    dsimp only [Sbar, S'] at hsplit
    rw [hSbar_card] at hsplit; omega
  have hCK_van : ∀ u ∈ Sbar_C, evalQuadric CK (fun i => f (u i)) = 0 := by
    intro u hu
    have huSbar : u ∈ Sbar := (Finset.mem_filter.mp hu).1
    have hMu : ∑ i : Fin 3, M i * f (u i) ≠ 0 := (Finset.mem_filter.mp hu).2
    obtain ⟨v, hvS', rfl⟩ := Finset.mem_image.mp huSbar
    have hvS : v ∈ S := (Finset.mem_erase.mp hvS').2
    have h1 := hQ1 v hvS; rw [evalQuadric4_of_vanish_e0 Q₁ (hQ1 _ hP)] at h1
    have h2' := hQ2 v hvS; rw [evalQuadric4_of_vanish_e0 Q₂ (hQ2 _ hP)] at h2'
    have hF0 : (Cubic3.pencilCubic L₁ L₂ B₁ B₂).eval (projFromE0 v) = 0 := by
      rw [Cubic3.pencilCubic_eval]
      linear_combination (∑ i, L₁ i * projFromE0 v i) * h2' - (∑ i, L₂ i * projFromE0 v i) * h1
    have hFK0 : ((Cubic3.pencilCubic L₁ L₂ B₁ B₂).map f).eval (fun i => f (projFromE0 v i)) = 0 := by
      rw [Cubic3.eval_map, hF0, map_zero]
    rw [hfac] at hFK0
    exact (mul_eq_zero.mp hFK0).resolve_left hMu
  obtain ⟨C₀, hC0_ne, hC0_van⟩ := exists_nonzero_quadric_of_ext_vanish f Sbar_C CK hCK_ne hCK_van
  have hSbarC_arc : IsArc F Sbar_C := fun U hU hc => hSbar_arc U (hU.trans (Finset.filter_subset _ _)) hc
  rcases conic_normal_form_or_card_le_four h2 C₀ hC0_ne hSbarC_arc hC0_van with hle4 | ⟨T1, cT, hcT, hconic1⟩
  · omega
  let L1_tmp : Fin 3 → F := fun j => ∑ i : Fin 3, L₁ i * T1 (Pi.single j 1) i
  have hL1_tmp_ne : L1_tmp ≠ 0 := by
    intro h0
    have hL10 : L₁ = 0 := by
      funext i
      have h1 : ∀ u : Fin 3 → F, ∑ k : Fin 3, L₁ k * T1 u k = 0 := fun u => by
        have hu : u = ∑ j : Fin 3, u j • Pi.single j (1 : F) := by funext k; simp [Pi.single_apply]
        conv_lhs => rw [hu, map_sum]
        simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j _ => ?_
        have hj : L1_tmp j = 0 := congrFun h0 j
        have : ∑ k : Fin 3, L₁ k * (u j * T1 (Pi.single j 1) k) = u j * L1_tmp j := by
          dsimp only [L1_tmp]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        rw [this, hj, mul_zero]
      have := h1 (T1.symm (Pi.single i 1))
      rw [T1.apply_symm_apply] at this; simpa [Pi.single_apply] using this
    exact one_ne_zero (α := F) (Fintype.linearIndependent_iff.mp hL_li ![1, 0] (by
      simpa [Fin.sum_univ_two, L₁] using hL10) 0)
  obtain ⟨T2, hT2_con, hT2_L2⟩ := exists_conic_aut_L2_ne_zero h2 L1_tmp hL1_tmp_ne
  let T : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F) := T2.trans T1
  have hconic : ∀ u : Fin 3 → F, evalQuadric C₀ (T u) = cT * (u 0 * u 2 - u 1 ^ 2) := fun u => by
    simp only [T, LinearEquiv.trans_apply, hconic1, hT2_con]
  let M4 := liftEquiv3to4 T
  let S_std := S.image M4.symm
  have hP_std : (![1, 0, 0, 0] : Fin 4 → F) ∈ S_std := by
    refine Finset.mem_image.mpr ⟨![1, 0, 0, 0], hP, ?_⟩
    have h0 : projFromE0 (![1, 0, 0, 0] : Fin 4 → F) = 0 := by funext j; fin_cases j <;> rfl
    funext i; fin_cases i <;> simp [M4, liftEquiv3to4, h0]
  have harc_std : IsArc F S_std := harc.map_linearEquiv M4.symm
  have hrank_std : Module.finrank F (quadraticEvaluation (fun x : S_std => x.1)).range = 8 := by
    rw [quadraticEvaluation_finrank_map_linearEquiv, hrank]
  let L1s : Fin 3 → F := fun j => ∑ i : Fin 3, L₁ i * T (Pi.single j 1) i
  let L2s : Fin 3 → F := fun j => ∑ i : Fin 3, L₂ i * T (Pi.single j 1) i
  have hL1s_eval : ∀ u : Fin 3 → F, ∑ j : Fin 3, L1s j * u j = ∑ i : Fin 3, L₁ i * T u i := by
    intro u; have hu : u = ∑ j : Fin 3, u j • Pi.single j (1 : F) := by funext k; simp [Pi.single_apply]
    conv_rhs => rw [hu, map_sum]
    simp only [L1s, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have hL2s_eval : ∀ u : Fin 3 → F, ∑ j : Fin 3, L2s j * u j = ∑ i : Fin 3, L₂ i * T u i := by
    intro u; have hu : u = ∑ j : Fin 3, u j • Pi.single j (1 : F) := by funext k; simp [Pi.single_apply]
    conv_rhs => rw [hu, map_sum]
    simp only [L2s, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have hL1s2 : L1s 2 ≠ 0 := by
    have h1 := hL1s_eval ![0, 0, 1]
    have h1' : L1s 2 = ∑ j : Fin 3, L1s j * ![0, 0, 1] j := by simp [Fin.sum_univ_three]
    rw [h1', h1]
    have h2' : ∑ i : Fin 3, L₁ i * T ![0, 0, 1] i = ∑ j : Fin 3, L1_tmp j * T2 ![0, 0, 1] j := by
      have hu : T2 ![0, 0, 1] = ∑ j : Fin 3, T2 ![0, 0, 1] j • Pi.single j (1 : F) := by
        funext k; simp [Pi.single_apply]
      simp only [T, LinearEquiv.trans_apply]
      conv_lhs => rw [hu, map_sum]
      simp only [L1_tmp, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    rw [h2']; exact hT2_L2
  have hLs_li : LinearIndependent F ![L1s, L2s] := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have hrel : c 0 • L₁ + c 1 • L₂ = 0 := by
      funext k
      have hall : ∀ u : Fin 3 → F, c 0 * (∑ j, L1s j * u j) + c 1 * (∑ j, L2s j * u j) = 0 := fun u => by
        have : c 0 * (∑ j, L1s j * u j) + c 1 * (∑ j, L2s j * u j) =
            ∑ j : Fin 3, (c 0 * L1s j + c 1 * L2s j) * u j := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [this]; refine Finset.sum_eq_zero fun j _ => ?_
        have hj := congrFun hc j; simp [Fin.sum_univ_two] at hj; rw [hj, zero_mul]
      have hk := hall (T.symm (Pi.single k 1))
      rw [hL1s_eval, hL2s_eval, T.apply_symm_apply] at hk
      simpa [Pi.single_apply] using hk
    exact Fintype.linearIndependent_iff.mp hL_li c (by simpa [Fin.sum_univ_two] using hrel) i
  let B1s := pullbackQuadric3 B₁ T
  let B2s := pullbackQuadric3 B₂ T
  have hB1s_eval := evalQuadric_pullbackQuadric3 h2 B₁ T
  have hB2s_eval := evalQuadric_pullbackQuadric3 h2 B₂ T
  let S'_std := S_std.erase ![1, 0, 0, 0]
  let S'_C : Finset (Fin 4 → F) := S'_std.filter (fun v => T (projFromE0 v) ∈ Sbar_C)
  have hS'C_card : S'_C.card = Sbar_C.card := by
    have himg : S'_C.image (fun v => T (projFromE0 v)) = Sbar_C := by
      ext u; simp only [Finset.mem_image, Finset.mem_filter, S'_C, S'_std, S_std]
      constructor
      · rintro ⟨v, ⟨_, hvC⟩, rfl⟩; exact hvC
      · intro huC
        obtain ⟨w, hwS', rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp huC).1
        refine ⟨M4.symm w, ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_image_of_mem _ (Finset.mem_erase.mp hwS').2⟩, ?_⟩, ?_⟩
        · intro h0; apply (Finset.mem_erase.mp hwS').1
          have h0' : projFromE0 (![1, 0, 0, 0] : Fin 4 → F) = 0 := by funext j; fin_cases j <;> rfl
          have h1 := congrArg M4 h0; rw [M4.apply_symm_apply] at h1
          rw [h1]; funext i; fin_cases i <;> simp [M4, liftEquiv3to4, h0']
        · have hproj : projFromE0 (M4.symm w) = T.symm (projFromE0 w) := by funext i; fin_cases i <;> rfl
          rwa [hproj, T.apply_symm_apply]
        · have hproj : projFromE0 (M4.symm w) = T.symm (projFromE0 w) := by funext i; fin_cases i <;> rfl
          rw [hproj, T.apply_symm_apply]
    have hinj_s := (projected_arc_of_isArc harc_std hP_std).1
    rw [← himg]
    exact (Finset.card_image_of_injOn fun a ha b hb hab =>
      hinj_s (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 (T.injective hab)).symm
  have hS'C_Q1 : ∀ v ∈ S'_C, v 0 * (∑ j : Fin 3, L1s j * projFromE0 v j) +
      evalQuadric B1s (projFromE0 v) = 0 := by
    intro v hv
    obtain ⟨w, hwS, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hv).1).2
    have hproj : projFromE0 (M4.symm w) = T.symm (projFromE0 w) := by funext i; fin_cases i <;> rfl
    have hw0 : (M4.symm w) 0 = w 0 := rfl
    rw [hw0, hproj, hL1s_eval, hB1s_eval, T.apply_symm_apply]
    have := hQ1 w hwS; rwa [evalQuadric4_of_vanish_e0 Q₁ (hQ1 _ hP)] at this
  have hS'C_Q2 : ∀ v ∈ S'_C, v 0 * (∑ j : Fin 3, L2s j * projFromE0 v j) +
      evalQuadric B2s (projFromE0 v) = 0 := by
    intro v hv
    obtain ⟨w, hwS, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hv).1).2
    have hproj : projFromE0 (M4.symm w) = T.symm (projFromE0 w) := by funext i; fin_cases i <;> rfl
    have hw0 : (M4.symm w) 0 = w 0 := rfl
    rw [hw0, hproj, hL2s_eval, hB2s_eval, T.apply_symm_apply]
    have := hQ2 w hwS; rwa [evalQuadric4_of_vanish_e0 Q₂ (hQ2 _ hP)] at this
  have hS'C_conic : ∀ v ∈ S'_C, projFromE0 v 0 * projFromE0 v 2 - projFromE0 v 1 ^ 2 = 0 := by
    intro v hv; have h0 := hC0_van (T (projFromE0 v)) (Finset.mem_filter.mp hv).2
    rw [hconic] at h0; exact (mul_eq_zero.mp h0).resolve_left hcT
  let ℓ₁ : F[X] := C (L1s 2) * X ^ 2 + C (L1s 1) * X + C (L1s 0)
  let ℓ₂ : F[X] := C (L2s 2) * X ^ 2 + C (L2s 1) * X + C (L2s 0)
  let b₁ : F[X] :=
    C (B1s ⟨(2, 2), by decide⟩) * X ^ 4 + C (B1s ⟨(1, 2), by decide⟩) * X ^ 3 +
    C (B1s ⟨(0, 2), by decide⟩ + B1s ⟨(1, 1), by decide⟩) * X ^ 2 +
    C (B1s ⟨(0, 1), by decide⟩) * X + C (B1s ⟨(0, 0), by decide⟩)
  let b₂ : F[X] :=
    C (B2s ⟨(2, 2), by decide⟩) * X ^ 4 + C (B2s ⟨(1, 2), by decide⟩) * X ^ 3 +
    C (B2s ⟨(0, 2), by decide⟩ + B2s ⟨(1, 1), by decide⟩) * X ^ 2 +
    C (B2s ⟨(0, 1), by decide⟩) * X + C (B2s ⟨(0, 0), by decide⟩)
  have hℓ1_deg : ℓ₁.natDegree = 2 := by
    have h1 : (C (L1s 1) * X + C (L1s 0)).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le ((natDegree_mul_le).trans (by simp)) (by simp))
    have hlt : (C (L1s 1) * X + C (L1s 0)).natDegree < (C (L1s 2) * X ^ 2).natDegree := by
      rw [natDegree_C_mul_X_pow 2 (L1s 2) hL1s2]; omega
    dsimp only [ℓ₁]; rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt hlt,
      natDegree_C_mul_X_pow 2 (L1s 2) hL1s2]
  have hℓ1_ne : ℓ₁ ≠ 0 := fun h => by rw [h, natDegree_zero] at hℓ1_deg; omega
  have hℓ2_deg : ℓ₂.natDegree ≤ 2 := by dsimp only [ℓ₂]; compute_degree!
  have hb1_deg : b₁.natDegree ≤ 4 := by dsimp only [b₁]; compute_degree!
  have hb2_deg : b₂.natDegree ≤ 4 := by dsimp only [b₂]; compute_degree!
  have hℓ1_eval : ∀ x : F, ℓ₁.eval x = ∑ j : Fin 3, L1s j * rncPoint F 3 (some x) j := fun x => by
    simp [ℓ₁, Fin.sum_univ_three, rncPoint]; ring
  have hℓ2_eval : ∀ x : F, ℓ₂.eval x = ∑ j : Fin 3, L2s j * rncPoint F 3 (some x) j := fun x => by
    simp [ℓ₂, Fin.sum_univ_three, rncPoint]; ring
  have hb1_eval : ∀ x : F, b₁.eval x = evalQuadric B1s (rncPoint F 3 (some x)) := fun x => by
    rw [Cubic3.evalQuadric_three_expand]; simp [b₁, rncPoint]; ring
  have hb2_eval : ∀ x : F, b₂.eval x = evalQuadric B2s (rncPoint F 3 (some x)) := fun x => by
    rw [Cubic3.evalQuadric_three_expand]; simp [b₂, rncPoint]; ring
  have hinj_cp := conicParam_injOn_of_arc harc_std hP_std (Finset.filter_subset _ _) hS'C_conic
  let Tset : Finset (Option F) := S'_C.image (fun v => conicParam (projFromE0 v))
  have hTset_card : S.card - 3 ≤ Tset.card := by
    dsimp only [Tset]; rw [Finset.card_image_of_injOn hinj_cp, hS'C_card]; exact hSbarC_card
  have hpoly_eq : ℓ₁ * b₂ = ℓ₂ * b₁ := by
    rw [← sub_eq_zero]; by_contra hne
    have hdeg : (ℓ₁ * b₂ - ℓ₂ * b₁).natDegree ≤ 6 := by
      have h1 : (ℓ₁ * b₂).natDegree ≤ 6 := (natDegree_mul_le).trans (by omega)
      have h2' : (ℓ₂ * b₁).natDegree ≤ 6 := (natDegree_mul_le).trans (by omega)
      exact (natDegree_sub_le _ _).trans (max_le h1 h2')
    let Tfin : Finset F := (Tset.erase none).image (fun t => t.getD 0)
    have hTfin_card : 7 ≤ Tfin.card := by
      have h1 := Finset.pred_card_le_card_erase (s := Tset) (a := none)
      have hinj : Set.InjOn (fun t : Option F => t.getD 0) ((Tset.erase none) : Set (Option F)) := by
        intro a ha b hb hab
        cases a with
        | none => exact ((Finset.mem_erase.mp ha).1 rfl).elim
        | some x => cases b with
          | none => exact ((Finset.mem_erase.mp hb).1 rfl).elim
          | some y => simpa using hab
      dsimp only [Tfin]; rw [Finset.card_image_of_injOn hinj]; omega
    have hle := card_finset_roots_le_deg hne hdeg Tfin fun x hx => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
      cases t with
      | none => exact ((Finset.mem_erase.mp ht).1 rfl).elim
      | some y =>
        obtain ⟨v, hvC, htv⟩ := Finset.mem_image.mp (Finset.mem_erase.mp ht).2
        obtain ⟨cv, hcv, hv_eq⟩ := conicParam_spec
          (projFromE0_ne_zero_of_mem_erase harc_std hP_std (Finset.mem_filter.mp hvC).1) (hS'C_conic v hvC)
        rw [htv] at hv_eq
        have h1 := hS'C_Q1 v hvC; have h2' := hS'C_Q2 v hvC
        rw [hv_eq, evalQuadric_smul, ← hb1_eval] at h1
        rw [hv_eq, evalQuadric_smul, ← hb2_eval] at h2'
        have hL1x : ∑ j : Fin 3, L1s j * (cv • rncPoint F 3 (some y)) j = cv * ℓ₁.eval y := by
          rw [hℓ1_eval, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by simp; ring
        have hL2x : ∑ j : Fin 3, L2s j * (cv • rncPoint F 3 (some y)) j = cv * ℓ₂.eval y := by
          rw [hℓ2_eval, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by simp; ring
        rw [hL1x] at h1; rw [hL2x] at h2'
        have hrel : cv ^ 3 * (ℓ₁.eval y * b₂.eval y - ℓ₂.eval y * b₁.eval y) = 0 := by
          linear_combination cv * ℓ₁.eval y * h2' - cv * ℓ₂.eval y * h1
        simpa [eval_sub, eval_mul] using (mul_eq_zero.mp hrel).resolve_left (pow_ne_zero 3 hcv)
    omega
  let g := EuclideanDomain.gcd ℓ₁ ℓ₂
  have hg_dvd1 : g ∣ ℓ₁ := EuclideanDomain.gcd_dvd_left ℓ₁ ℓ₂
  have hg_dvd2 : g ∣ ℓ₂ := EuclideanDomain.gcd_dvd_right ℓ₁ ℓ₂
  have hg_ne : g ≠ 0 := fun h => hℓ1_ne (zero_dvd_iff.mp (h ▸ hg_dvd1))
  have hg_deg_le : g.natDegree ≤ 1 := by
    have hle2 : g.natDegree ≤ 2 := by rw [← hℓ1_deg]; exact Polynomial.natDegree_le_of_dvd hg_dvd1 hℓ1_ne
    by_contra hgt1
    have hg2 : g.natDegree = 2 := by omega
    obtain ⟨u₁, hu1⟩ := hg_dvd1; obtain ⟨u₂, hu2⟩ := hg_dvd2
    have hu1_ne : u₁ ≠ 0 := fun h => hℓ1_ne (by rw [hu1, h, mul_zero])
    have hu1_deg : u₁.natDegree = 0 := by
      have := Polynomial.natDegree_mul hg_ne hu1_ne; rw [← hu1, hℓ1_deg, hg2] at this; omega
    have hu1C : u₁ = C (u₁.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hu1_deg
    have hu10 : u₁.coeff 0 ≠ 0 := fun h => hu1_ne (by rw [hu1C, h, map_zero])
    have hu2_deg : u₂.natDegree = 0 := by
      by_cases hu20 : u₂ = 0
      · simp [hu20]
      · have := Polynomial.natDegree_mul hg_ne hu20; rw [← hu2, hg2] at this; omega
    have hu2C : u₂ = C (u₂.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hu2_deg
    have hℓ_rel : C (u₂.coeff 0) * ℓ₁ - C (u₁.coeff 0) * ℓ₂ = 0 := by
      have h1 : ℓ₁ = g * C (u₁.coeff 0) := by rw [hu1, ← hu1C]
      have h2' : ℓ₂ = g * C (u₂.coeff 0) := by rw [hu2, ← hu2C]
      rw [h1, h2']; ring
    have hL_rel : u₂.coeff 0 • L1s + (-u₁.coeff 0) • L2s = 0 := by
      funext j; fin_cases j
      · have := congrArg (fun p : F[X] => p.coeff 0) hℓ_rel
        rw [coeff_sub, coeff_C_mul, coeff_C_mul, coeff_zero] at this
        simp only [ℓ₁, ℓ₂, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at this
        simp at this ⊢; linear_combination this
      · have := congrArg (fun p : F[X] => p.coeff 1) hℓ_rel
        rw [coeff_sub, coeff_C_mul, coeff_C_mul, coeff_zero] at this
        simp only [ℓ₁, ℓ₂, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at this
        simp at this ⊢; linear_combination this
      · have := congrArg (fun p : F[X] => p.coeff 2) hℓ_rel
        rw [coeff_sub, coeff_C_mul, coeff_C_mul, coeff_zero] at this
        simp only [ℓ₁, ℓ₂, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at this
        simp at this ⊢; linear_combination this
    have h0 := Fintype.linearIndependent_iff.mp hLs_li ![u₂.coeff 0, -u₁.coeff 0]
      (by simpa [Fin.sum_univ_two] using hL_rel) 1
    exact hu10 (neg_eq_zero.mp h0)
  obtain ⟨m₁, hm1_eq⟩ := hg_dvd1; obtain ⟨m₂, hm2_eq⟩ := hg_dvd2
  have hm1_ne : m₁ ≠ 0 := fun h => hℓ1_ne (by rw [hm1_eq, h, mul_zero])
  have hmb_eq : m₁ * b₂ = m₂ * b₁ := by
    apply mul_left_cancel₀ hg_ne
    calc g * (m₁ * b₂) = ℓ₁ * b₂ := by rw [hm1_eq]; ring
      _ = ℓ₂ * b₁ := hpoly_eq
      _ = g * (m₂ * b₁) := by rw [hm2_eq]; ring
  have hbez_m : EuclideanDomain.gcdA ℓ₁ ℓ₂ * m₁ + EuclideanDomain.gcdB ℓ₁ ℓ₂ * m₂ = 1 := by
    apply mul_left_cancel₀ hg_ne
    have hb : EuclideanDomain.gcdA ℓ₁ ℓ₂ * ℓ₁ + EuclideanDomain.gcdB ℓ₁ ℓ₂ * ℓ₂ = g := by
      dsimp only [g]; rw [EuclideanDomain.gcd_eq_gcd_ab ℓ₁ ℓ₂]; ring
    calc g * (EuclideanDomain.gcdA ℓ₁ ℓ₂ * m₁ + EuclideanDomain.gcdB ℓ₁ ℓ₂ * m₂)
        = EuclideanDomain.gcdA ℓ₁ ℓ₂ * ℓ₁ + EuclideanDomain.gcdB ℓ₁ ℓ₂ * ℓ₂ := by rw [hm1_eq, hm2_eq]; ring
      _ = g * 1 := by rw [hb, mul_one]
  have hm1_dvd_b1 : m₁ ∣ b₁ := by
    refine ⟨EuclideanDomain.gcdA ℓ₁ ℓ₂ * b₁ + EuclideanDomain.gcdB ℓ₁ ℓ₂ * b₂, ?_⟩
    calc b₁ = (EuclideanDomain.gcdA ℓ₁ ℓ₂ * m₁ + EuclideanDomain.gcdB ℓ₁ ℓ₂ * m₂) * b₁ := by rw [hbez_m, one_mul]
      _ = EuclideanDomain.gcdA ℓ₁ ℓ₂ * m₁ * b₁ + EuclideanDomain.gcdB ℓ₁ ℓ₂ * (m₂ * b₁) := by ring
      _ = EuclideanDomain.gcdA ℓ₁ ℓ₂ * m₁ * b₁ + EuclideanDomain.gcdB ℓ₁ ℓ₂ * (m₁ * b₂) := by rw [← hmb_eq]
      _ = m₁ * (EuclideanDomain.gcdA ℓ₁ ℓ₂ * b₁ + EuclideanDomain.gcdB ℓ₁ ℓ₂ * b₂) := by ring
  obtain ⟨q, hq_b1⟩ := hm1_dvd_b1
  have hq_b2 : b₂ = m₂ * q := by
    apply mul_left_cancel₀ hm1_ne
    calc m₁ * b₂ = m₂ * b₁ := hmb_eq
      _ = m₁ * (m₂ * q) := by rw [hq_b1]; ring
  have helim_plane : g ∣ q → False := by
    rintro ⟨q₂, hq2_eq⟩
    have hq2_deg : q₂.natDegree ≤ 2 := by
      by_cases h0 : q₂ = 0
      · simp [h0]
      · have h1 : b₁ = ℓ₁ * q₂ := by rw [hq_b1, hq2_eq, hm1_eq]; ring
        have := Polynomial.natDegree_mul hℓ1_ne h0; rw [← h1, hℓ1_deg] at this; omega
    have hq2_poly : q₂ = C (q₂.coeff 2) * X ^ 2 + C (q₂.coeff 1) * X + C (q₂.coeff 0) := by
      ext n; rcases n with _ | _ | _ | n <;> simp [coeff_X_pow]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    let w : Fin 4 → F := ![1, q₂.coeff 0, q₂.coeff 1, q₂.coeff 2]
    have hw : w ≠ 0 := fun h => one_ne_zero (α := F) (by simpa [w] using congrFun h 0)
    let S_good := S'_C.filter (fun v =>
      match conicParam (projFromE0 v) with | none => False | some x => g.eval x ≠ 0)
    have hSgood_card : S'_C.card - 2 ≤ S_good.card := by
      let S_bad := S'_C.filter (fun v => ¬ match conicParam (projFromE0 v) with
        | none => False | some x => g.eval x ≠ 0)
      have hbad_le : S_bad.card ≤ 2 := by
        let Ibad := S_bad.image (fun v => conicParam (projFromE0 v))
        have hIbad_card : Ibad.card = S_bad.card :=
          Finset.card_image_of_injOn (hinj_cp.mono (Finset.filter_subset _ _))
        have hIbad_fin : (Ibad.erase none).card ≤ 1 := by
          let Xbad := (Ibad.erase none).image (fun t => t.getD 0)
          have hXcard : Xbad.card = (Ibad.erase none).card := Finset.card_image_of_injOn fun a ha b hb hab => by
            cases a with
            | none => exact ((Finset.mem_erase.mp ha).1 rfl).elim
            | some x => cases b with
              | none => exact ((Finset.mem_erase.mp hb).1 rfl).elim
              | some y => simpa using hab
          rw [← hXcard]
          refine card_finset_roots_le_deg hg_ne hg_deg_le Xbad fun x hx => ?_
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
          cases t with
          | none => exact ((Finset.mem_erase.mp ht).1 rfl).elim
          | some y =>
            obtain ⟨v, hvBad, htv⟩ := Finset.mem_image.mp (Finset.mem_erase.mp ht).2
            have hnot := (Finset.mem_filter.mp hvBad).2
            rw [htv] at hnot; simpa using hnot
        have h1 := Finset.pred_card_le_card_erase (s := Ibad) (a := none)
        omega
      have hsplit := Finset.card_filter_add_card_filter_not (s := S'_C) (fun v =>
        match conicParam (projFromE0 v) with | none => False | some x => g.eval x ≠ 0)
      change S_good.card + S_bad.card = S'_C.card at hsplit; omega
    have hSgood_plane : S_good ⊆ S_std.filter (fun v => ∑ j : Fin 4, w j * v j = 0) := by
      intro v hv
      have hvC := (Finset.mem_filter.mp hv).1
      have hvS : v ∈ S_std := (Finset.mem_erase.mp (Finset.mem_filter.mp hvC).1).2
      refine Finset.mem_filter.mpr ⟨hvS, ?_⟩
      have hcond := (Finset.mem_filter.mp hv).2
      cases ht : conicParam (projFromE0 v) with
      | none => rw [ht] at hcond; exact hcond.elim
      | some x =>
        rw [ht] at hcond
        obtain ⟨cv, hcv, hv_eq⟩ := conicParam_spec
          (projFromE0_ne_zero_of_mem_erase harc_std hP_std (Finset.mem_filter.mp hvC).1) (hS'C_conic v hvC)
        rw [ht] at hv_eq
        have h1 := hS'C_Q1 v hvC; have h2' := hS'C_Q2 v hvC
        rw [hv_eq, evalQuadric_smul, ← hb1_eval, hq_b1, hq2_eq, eval_mul, eval_mul] at h1
        rw [hv_eq, evalQuadric_smul, ← hb2_eval, hq_b2, hq2_eq, eval_mul, eval_mul] at h2'
        have hL1x : ∑ j : Fin 3, L1s j * (cv • rncPoint F 3 (some x)) j = cv * (g.eval x * m₁.eval x) := by
          rw [← eval_mul, ← hm1_eq, hℓ1_eval, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by simp; ring
        have hL2x : ∑ j : Fin 3, L2s j * (cv • rncPoint F 3 (some x)) j = cv * (g.eval x * m₂.eval x) := by
          rw [← eval_mul, ← hm2_eq, hℓ2_eval, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by simp; ring
        rw [hL1x] at h1; rw [hL2x] at h2'
        have hm1_or_m2 : m₁.eval x ≠ 0 ∨ m₂.eval x ≠ 0 := by
          by_contra hboth; push Not at hboth
          have := congrArg (eval x) hbez_m; simp [hboth.1, hboth.2] at this
        have hrel : v 0 + cv * q₂.eval x = 0 := by
          rcases hm1_or_m2 with hm1x | hm2x
          · have : cv * g.eval x * m₁.eval x * (v 0 + cv * q₂.eval x) = 0 := by linear_combination h1
            exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (mul_ne_zero hcv hcond) hm1x)
          · have : cv * g.eval x * m₂.eval x * (v 0 + cv * q₂.eval x) = 0 := by linear_combination h2'
            exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (mul_ne_zero hcv hcond) hm2x)
        have hv1 : v 1 = cv := by have := congrFun hv_eq 0; simpa [projFromE0, rncPoint] using this
        have hv2 : v 2 = cv * x := by have := congrFun hv_eq 1; simpa [projFromE0, rncPoint] using this
        have hv3 : v 3 = cv * x ^ 2 := by have := congrFun hv_eq 2; simpa [projFromE0, rncPoint] using this
        rw [hq2_poly] at hrel; simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X] at hrel
        simp [w, Fin.sum_univ_four, hv1, hv2, hv3]; linear_combination hrel
    have hle3 := (Finset.card_le_card hSgood_plane).trans (plane_card_le_three_of_arc harc_std w hw)
    omega
  by_cases hg0 : g.natDegree = 0
  · have hgC : g = C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hg0
    have hg0_ne : g.coeff 0 ≠ 0 := fun h => hg_ne (by rw [hgC, h, map_zero])
    exact helim_plane ⟨C (g.coeff 0)⁻¹ * q, by
      calc q = (C (g.coeff 0) * C (g.coeff 0)⁻¹) * q := by rw [← map_mul, mul_inv_cancel₀ hg0_ne, map_one, one_mul]
        _ = g * (C (g.coeff 0)⁻¹ * q) := by rw [← hgC, mul_assoc]⟩
  · have hg1 : g.natDegree = 1 := by omega
    have hm1_deg : m₁.natDegree = 1 := by
      have := Polynomial.natDegree_mul hg_ne hm1_ne; rw [← hm1_eq, hℓ1_deg, hg1] at this; omega
    have hq_deg : q.natDegree ≤ 3 := by
      by_cases hq0 : q = 0
      · simp [hq0]
      · have := Polynomial.natDegree_mul hm1_ne hq0; rw [← hq_b1, hm1_deg] at this; omega
    have hg1_ne : g.coeff 1 ≠ 0 := by
      intro h0; have := Polynomial.leadingCoeff_ne_zero.mpr hg_ne
      rw [leadingCoeff, hg1] at this; exact this h0
    have hg_poly : g = C (g.coeff 1) * X + C (g.coeff 0) := by
      ext n; rcases n with _ | _ | n <;> simp
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hq_poly : q = C (q.coeff 3) * X ^ 3 + C (q.coeff 2) * X ^ 2 +
        C (q.coeff 1) * X + C (q.coeff 0) := by
      ext n; rcases n with _ | _ | _ | _ | n <;> simp [coeff_X_pow]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    let r : F := -g.coeff 0 / g.coeff 1
    have hgr : g.eval r = 0 := by
      rw [hg_poly]; simp only [r, eval_add, eval_mul, eval_C, eval_X]; field_simp [hg1_ne]; ring
    have hqr : q.eval r ≠ 0 := by
      intro h0; apply helim_plane
      obtain ⟨k, hk⟩ := Polynomial.dvd_iff_isRoot.mpr h0
      refine ⟨C (g.coeff 1)⁻¹ * k, ?_⟩
      have hg_fac : g = C (g.coeff 1) * (X - C r) := by
        conv_lhs => rw [hg_poly]
        rw [mul_sub, ← map_mul]
        have hr_eq : g.coeff 1 * r = -g.coeff 0 := by dsimp only [r]; field_simp [hg1_ne]
        rw [hr_eq, map_neg, sub_neg_eq_add]
      have hinv : C (g.coeff 1) * C (g.coeff 1)⁻¹ = (1 : F[X]) := by
        rw [← map_mul, mul_inv_cancel₀ hg1_ne, map_one]
      rw [hk]
      conv_rhs => lhs; rw [hg_fac]
      linear_combination -((X - C r) * k) * hinv
    let Mlin : (Fin 4 → F) →ₗ[F] (Fin 4 → F) :=
      { toFun := fun v =>
          ![-(q.coeff 0 * v 0 + q.coeff 1 * v 1 + q.coeff 2 * v 2 + q.coeff 3 * v 3),
            g.coeff 0 * v 0 + g.coeff 1 * v 1,
            g.coeff 0 * v 1 + g.coeff 1 * v 2,
            g.coeff 0 * v 2 + g.coeff 1 * v 3]
        map_add' := fun x y => by funext i; fin_cases i <;> simp <;> ring
        map_smul' := fun c x => by funext i; fin_cases i <;> simp <;> ring }
    have hMinj : Function.Injective Mlin := by
      rw [injective_iff_map_eq_zero]; intro v hv
      have h0 := congrFun hv 0; have h1 := congrFun hv 1
      have h2' := congrFun hv 2; have h3 := congrFun hv 3
      simp [Mlin] at h0 h1 h2' h3
      have hv1 : v 1 = r * v 0 := by dsimp only [r]; field_simp [hg1_ne]; linear_combination h1
      have hv2 : v 2 = r ^ 2 * v 0 := by
        have : g.coeff 1 * v 2 = -g.coeff 0 * v 1 := by linear_combination h2'
        dsimp only [r] at hv1 ⊢; rw [hv1] at this; field_simp [hg1_ne] at this ⊢; linear_combination this
      have hv3 : v 3 = r ^ 3 * v 0 := by
        have : g.coeff 1 * v 3 = -g.coeff 0 * v 2 := by linear_combination h3
        dsimp only [r] at hv2 ⊢; rw [hv2] at this; field_simp [hg1_ne] at this ⊢; linear_combination this
      have hv0_eq : -(q.eval r * v 0) = 0 := by
        rw [hq_poly]; simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
        rw [hv1, hv2, hv3] at h0; linear_combination h0
      have hv0 : v 0 = 0 := (mul_eq_zero.mp (neg_eq_zero.mp hv0_eq)).resolve_left hqr
      funext i; fin_cases i
      · exact hv0
      · simp [hv1, hv0]
      · simp [hv2, hv0]
      · simp [hv3, hv0]
    let Meq : (Fin 4 → F) ≃ₗ[F] (Fin 4 → F) :=
      LinearEquiv.ofBijective Mlin ⟨hMinj, LinearMap.surjective_of_injective hMinj⟩
    have hr_not_Tset : some r ∉ Tset := by
      intro hmem
      obtain ⟨v, hvC, htv⟩ := Finset.mem_image.mp hmem
      obtain ⟨cv, hcv, hv_eq⟩ := conicParam_spec
        (projFromE0_ne_zero_of_mem_erase harc_std hP_std (Finset.mem_filter.mp hvC).1) (hS'C_conic v hvC)
      rw [htv] at hv_eq
      have h1 := hS'C_Q1 v hvC; have h2' := hS'C_Q2 v hvC
      rw [hv_eq, evalQuadric_smul, ← hb1_eval, hq_b1, eval_mul] at h1
      rw [hv_eq, evalQuadric_smul, ← hb2_eval, hq_b2, eval_mul] at h2'
      have hL1r : ∑ j : Fin 3, L1s j * (cv • rncPoint F 3 (some r)) j = 0 := by
        have : ∑ j : Fin 3, L1s j * (cv • rncPoint F 3 (some r)) j = cv * ℓ₁.eval r := by
          rw [hℓ1_eval, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by simp; ring
        rw [this, hm1_eq, eval_mul, hgr, zero_mul, mul_zero]
      have hL2r : ∑ j : Fin 3, L2s j * (cv • rncPoint F 3 (some r)) j = 0 := by
        have : ∑ j : Fin 3, L2s j * (cv • rncPoint F 3 (some r)) j = cv * ℓ₂.eval r := by
          rw [hℓ2_eval, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by simp; ring
        rw [this, hm2_eq, eval_mul, hgr, zero_mul, mul_zero]
      rw [hL1r, mul_zero, zero_add] at h1; rw [hL2r, mul_zero, zero_add] at h2'
      have hm1r : m₁.eval r = 0 := ((mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hcv))).resolve_right hqr)
      have hm2r : m₂.eval r = 0 := ((mul_eq_zero.mp ((mul_eq_zero.mp h2').resolve_left (pow_ne_zero 2 hcv))).resolve_right hqr)
      have := congrArg (eval r) hbez_m; simp [hm1r, hm2r] at this
    let T_full := insert (some r) Tset
    have hTfull_card : (Fintype.card F + 3) / 2 ≤ T_full.card := by
      dsimp only [T_full]; rw [Finset.card_insert_of_notMem hr_not_Tset]; omega
    refine elim_rnc3_subset hodd hq hHR3 harc_std hrank_std Meq T_full hTfull_card fun t ht => ?_
    rw [Finset.mem_insert] at ht
    rcases ht with rfl | htT
    · refine ⟨(-q.eval r)⁻¹, inv_ne_zero (neg_ne_zero.mpr hqr), ?_⟩
      have hPe : (-q.eval r)⁻¹ • Meq (rncPoint F 4 (some r)) = ![1, 0, 0, 0] := by
        have hqr' : q.coeff 0 + q.coeff 1 * r + q.coeff 2 * r ^ 2 + q.coeff 3 * r ^ 3 = q.eval r := by
          rw [hq_poly]; simp; ring
        have hgr' : g.coeff 0 + g.coeff 1 * r = 0 := by rw [hg_poly] at hgr; simp at hgr; linear_combination hgr
        funext i; fin_cases i
        · simp [Meq, Mlin, rncPoint]
          field_simp [hqr]; linear_combination hqr'
        · simp [Meq, Mlin, rncPoint]; right; linear_combination hgr'
        · simp [Meq, Mlin, rncPoint]; right; linear_combination r * hgr'
        · simp [Meq, Mlin, rncPoint]; right; linear_combination r ^ 2 * hgr'
      rwa [hPe]
    · obtain ⟨v, hvC, htv⟩ := Finset.mem_image.mp htT
      have hvS : v ∈ S_std := (Finset.mem_erase.mp (Finset.mem_filter.mp hvC).1).2
      obtain ⟨cv, hcv, hv_eq⟩ := conicParam_spec
        (projFromE0_ne_zero_of_mem_erase harc_std hP_std (Finset.mem_filter.mp hvC).1) (hS'C_conic v hvC)
      rw [htv] at hv_eq
      have h1 := hS'C_Q1 v hvC; have h2' := hS'C_Q2 v hvC
      cases t with
      | none =>
        have hm1_1 : m₁.coeff 1 ≠ 0 := by
          intro h0; have := Polynomial.leadingCoeff_ne_zero.mpr hm1_ne
          rw [leadingCoeff, hm1_deg] at this; exact this h0
        have hm1_poly : m₁ = C (m₁.coeff 1) * X + C (m₁.coeff 0) := by
          ext n; rcases n with _ | _ | n <;> simp
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hL1_2 : L1s 2 = g.coeff 1 * m₁.coeff 1 := by
          have := congrArg (fun p : F[X] => p.coeff 2) hm1_eq
          have hprod : g * m₁ = C (g.coeff 1 * m₁.coeff 1) * X ^ 2 +
              C (g.coeff 1 * m₁.coeff 0 + g.coeff 0 * m₁.coeff 1) * X + C (g.coeff 0 * m₁.coeff 0) := by
            conv_lhs => rw [hg_poly, hm1_poly]
            simp only [map_add, map_mul]; ring
          rw [hprod] at this
          simp only [ℓ₁, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at this
          simpa using this
        have hB1_4 : B1s ⟨(2, 2), by decide⟩ = m₁.coeff 1 * q.coeff 3 := by
          have := congrArg (fun p : F[X] => p.coeff 4) hq_b1
          have hprod : m₁ * q = C (m₁.coeff 1 * q.coeff 3) * X ^ 4 +
              C (m₁.coeff 1 * q.coeff 2 + m₁.coeff 0 * q.coeff 3) * X ^ 3 +
              C (m₁.coeff 1 * q.coeff 1 + m₁.coeff 0 * q.coeff 2) * X ^ 2 +
              C (m₁.coeff 1 * q.coeff 0 + m₁.coeff 0 * q.coeff 1) * X + C (m₁.coeff 0 * q.coeff 0) := by
            conv_lhs => rw [hm1_poly, hq_poly]
            simp only [map_add, map_mul]; ring
          rw [hprod] at this
          simp only [b₁, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at this
          simpa using this
        rw [hv_eq, evalQuadric_smul, Cubic3.evalQuadric_three_expand] at h1
        have hrel : v 0 * g.coeff 1 + cv * q.coeff 3 = 0 := by
          have : m₁.coeff 1 * cv * (v 0 * g.coeff 1 + cv * q.coeff 3) = 0 := by
            simp [Fin.sum_univ_three, rncPoint, hL1_2, hB1_4] at h1; linear_combination h1
          exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hm1_1 hcv)
        refine ⟨cv / g.coeff 1, div_ne_zero hcv hg1_ne, ?_⟩
        have hveq : (cv / g.coeff 1) • Meq (rncPoint F 4 none) = v := by
          funext i; fin_cases i
          · simp [Meq, Mlin, rncPoint]; field_simp [hg1_ne]; linear_combination -hrel
          · have := congrFun hv_eq 0; simp [Meq, Mlin, rncPoint, projFromE0] at this ⊢; exact this.symm
          · have := congrFun hv_eq 1; simp [Meq, Mlin, rncPoint, projFromE0] at this ⊢; exact this.symm
          · have := congrFun hv_eq 2; simp [Meq, Mlin, rncPoint, projFromE0] at this ⊢
            rw [div_mul_cancel₀ _ hg1_ne]; exact this.symm
        rwa [hveq]
      | some x =>
        have hxr : x ≠ r := fun h => hr_not_Tset (h ▸ htT)
        have hgx : g.eval x ≠ 0 := by
          rw [hg_poly]; simp only [eval_add, eval_mul, eval_C, eval_X]
          intro h0; apply hxr; dsimp only [r]; field_simp [hg1_ne]; linear_combination h0
        rw [hv_eq, evalQuadric_smul, ← hb1_eval, hq_b1, eval_mul] at h1
        rw [hv_eq, evalQuadric_smul, ← hb2_eval, hq_b2, eval_mul] at h2'
        have hL1x : ∑ j : Fin 3, L1s j * (cv • rncPoint F 3 (some x)) j = cv * (g.eval x * m₁.eval x) := by
          rw [← eval_mul, ← hm1_eq, hℓ1_eval, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by simp; ring
        have hL2x : ∑ j : Fin 3, L2s j * (cv • rncPoint F 3 (some x)) j = cv * (g.eval x * m₂.eval x) := by
          rw [← eval_mul, ← hm2_eq, hℓ2_eval, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by simp; ring
        rw [hL1x] at h1; rw [hL2x] at h2'
        have hm1_or_m2 : m₁.eval x ≠ 0 ∨ m₂.eval x ≠ 0 := by
          by_contra hboth; push Not at hboth
          have := congrArg (eval x) hbez_m; simp [hboth.1, hboth.2] at this
        have hrel : v 0 * g.eval x + cv * q.eval x = 0 := by
          rcases hm1_or_m2 with hm1x | hm2x
          · have : cv * m₁.eval x * (v 0 * g.eval x + cv * q.eval x) = 0 := by linear_combination h1
            exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hcv hm1x)
          · have : cv * m₂.eval x * (v 0 * g.eval x + cv * q.eval x) = 0 := by linear_combination h2'
            exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hcv hm2x)
        refine ⟨cv / g.eval x, div_ne_zero hcv hgx, ?_⟩
        have hveq : (cv / g.eval x) • Meq (rncPoint F 4 (some x)) = v := by
          funext i; fin_cases i
          · simp [Meq, Mlin, rncPoint]
            have hqx' : q.coeff 0 + q.coeff 1 * x + q.coeff 2 * x ^ 2 + q.coeff 3 * x ^ 3 = q.eval x := by
              rw [hq_poly]; simp; ring
            field_simp [hgx]; linear_combination -hrel - cv * hqx'
          · have := congrFun hv_eq 0; simp [Meq, Mlin, rncPoint, projFromE0] at this ⊢
            have hgx' : g.coeff 0 + g.coeff 1 * x = g.eval x := by rw [hg_poly]; simp; ring
            rw [hgx', div_mul_cancel₀ _ hgx]; exact this.symm
          · have := congrFun hv_eq 1; simp [Meq, Mlin, rncPoint, projFromE0] at this ⊢
            have hgx' : g.coeff 0 * x + g.coeff 1 * x ^ 2 = x * g.eval x := by rw [hg_poly]; simp; ring
            rw [hgx']; field_simp [hgx]; linear_combination this.symm
          · have := congrFun hv_eq 2; simp [Meq, Mlin, rncPoint, projFromE0] at this ⊢
            have hgx' : g.coeff 0 * x ^ 2 + g.coeff 1 * x ^ 3 = x ^ 2 * g.eval x := by rw [hg_poly]; simp; ring
            rw [hgx']; field_simp [hgx]; linear_combination this.symm
        rwa [hveq]

end InfoTheory.PaperProofs.NonGrsMdsSchurClassification
