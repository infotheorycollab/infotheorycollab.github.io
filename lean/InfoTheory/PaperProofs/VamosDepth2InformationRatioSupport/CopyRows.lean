import InfoTheory.PaperProofs.VamosDepth2InformationRatioSupport.CanonDepthOne

/-! Marginal and conditional-independence rows for the averaged copy profiles. -/

open InfoTheory
open InfoTheory.Bridge
open scoped BigOperators

namespace InfoTheory.PaperProofs.VamosDepth2InformationRatio

noncomputable section

/-- The parent mask read by the single nonempty page. -/
def pageParent (l : CopyLayout) (m : ℕ) : ℕ :=
  l.toParent (l.spineMask m) ((nonemptyPages l m).headD 0)

/-- The parent mask containing the full spine and the selected page atoms. -/
def fullParent (l : CopyLayout) (pg : ℕ) : ℕ := l.toParent (2 ^ l.spine.length - 1) pg

theorem flatCopyDist_marginal (l : CopyLayout) (hcopies : 0 < l.copies) (m : ℕ)
    (hle : (nonemptyPages l m).length ≤ 1) {N : ℕ} {A : Type*} [Fintype A]
    (P : ProbDist (Fin N → A)) :
    maskEnt (flatCopyDist l P) m = maskEnt P (pageParent l m) := by
  obtain ⟨j, hj⟩ := flatCopyDistPerm_marginal l (fun _ => 1) m hcopies hle
  have h := hj P
  rw [permMask_one (headD_nonemptyPages_lt l m)] at h
  exact h

theorem flatCopyDist_independent (l : CopyLayout) (m : ℕ)
    (hsp : l.spineMask m = 2 ^ l.spine.length - 1) {N : ℕ} {A : Type*} [Fintype A]
    (P : ProbDist (Fin N → A)) :
    maskEnt (flatCopyDist l P) m +
        ((nonemptyPages l m).length - 1 : ℝ) * maskEnt P (fullParent l 0) =
      ((nonemptyPages l m).map fun pg => maskEnt P (fullParent l pg)).sum := by
  refine (flatCopyDistPerm_independent l (fun _ => 1) P m hsp).trans ?_
  apply active_sum l m (fun pg => maskEnt P (fullParent l pg))
  intro j hj
  rw [dite_eq_left hj, permMask_one (pageMasks_lt (List.getElem_mem _))]
  rfl

/-- Averages of a copy profile satisfy the conditional-independence identity. -/
theorem avg_independent {e : ℕ} (he : e = 0 ∨ e = 4) (l : CopyLayout) (m : ℕ)
    (hsp : l.spineMask m = 2 ^ l.spine.length - 1) {N : ℕ} {A : Type*} [Fintype A]
    (Q : List ℕ → ProbDist (Fin N → A)) (a : ℝ) :
    avgStab e (fun p => maskEnt (flatCopyDist l (Q p)) m / a) +
        ((nonemptyPages l m).length - 1 : ℝ) *
          avgStab e (fun p => maskEnt (Q p) (fullParent l 0) / a) =
      ((nonemptyPages l m).map fun pg =>
        avgStab e fun p => maskEnt (Q p) (fullParent l pg) / a).sum := by
  rw [avgStab_mul, ← avgStab_add, avgStab_list_sum he]
  refine avgStab_congr fun p _ => ?_
  have h := flatCopyDist_independent l m hsp (Q p)
  simp only [div_eq_mul_inv, List.sum_map_mul_right]
  rw [← h]
  ring

/-! ### Base atoms seen by the depth-one block -/

theorem toParent_swap_eq : ∀ sp : Fin 16, ∀ pg : Fin 8,
    (Case.threeThree.layout .depthOne).toParent sp.val
        (permMask (Equiv.swap (1 : Fin 3) 2) pg.val) =
      permute [0, 1, 2, 3, 5, 4, 6, 7]
        ((Case.threeThree.layout .depthOne).toParent sp.val pg.val) := by decide

/-- Per-page symmetries fix the spine, so the averaged base profile cannot see them. -/
theorem gBar_toParent_pp {k : ℕ} (c : Case) (P : ProbDist (Fin 8 → Fin k))
    {τ : Equiv.Perm (Fin (c.layout .depthOne).page.length)} (hτ : τ ∈ ppSubgroup c)
    {sp pg : ℕ} (hs : sp < 16) (hp : pg < 8) :
    gBar c P ((c.layout .depthOne).toParent sp (permMask τ pg)) =
      gBar c P ((c.layout .depthOne).toParent sp pg) := by
  have hone (h : τ = 1) : gBar c P ((c.layout .depthOne).toParent sp (permMask τ pg)) =
      gBar c P ((c.layout .depthOne).toParent sp pg) := by
    rw [h, permMask_one (by rw [page_length c (by decide)]; exact hp)]
  cases c with
  | twoPure => exact hone (by simpa [ppSubgroup, Case.dealer] using hτ)
  | twoCoupled => exact hone (by simpa [ppSubgroup, Case.dealer] using hτ)
  | threeThree =>
    have hτ' : τ = 1 ∨ τ = Equiv.swap ⟨1, by decide⟩ ⟨2, by decide⟩ := by
      simpa [ppSubgroup, Case.dealer] using hτ
    rcases hτ' with h | h
    · exact hone h
    · subst h
      exact (congrArg (gBar .threeThree P) (toParent_swap_eq ⟨sp, hs⟩ ⟨pg, hp⟩)).trans
        (gBar_permute .threeThree P (q := [0, 1, 2, 3, 5, 4, 6, 7]) (by decide) _)
  | threeFour =>
    have hτ' : τ = 1 ∨ τ = Equiv.swap ⟨1, by decide⟩ ⟨2, by decide⟩ := by
      simpa [ppSubgroup, Case.dealer] using hτ
    rcases hτ' with h | h
    · exact hone h
    · subst h
      exact (congrArg (gBar .threeFour P) (toParent_swap_eq ⟨sp, hs⟩ ⟨pg, hp⟩)).trans
        (gBar_permute .threeFour P (q := [0, 1, 2, 3, 5, 4, 6, 7]) (by decide) _)

theorem spine_length_depthOne (c : Case) : (c.layout .depthOne).spine.length = 4 := by
  cases c <;> rfl

theorem copies_depthOne (c : Case) : (c.layout .depthOne).copies = c.depthOneCopies := by
  cases c <;> rfl

/-- A constant summand factors out of the average over per-page symmetries. -/
theorem hd1Bar_of_terms {k : ℕ} (c : Case) (P : ProbDist (Fin 8 → Fin k)) (m : ℕ) {a : ℝ}
    (h : ∀ ps ∈ pagePerms c, hd1Term c P m ps = a) : hd1Bar c P m = a := by
  rw [hd1Bar_eq, Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (pagePerms_card_pos c).ne']

theorem hd1Bar_marginal {k : ℕ} (c : Case) (hc : c.depthOneCopies ≠ 0)
    (P : ProbDist (Fin 8 → Fin k)) (m : ℕ)
    (hle : (nonemptyPages (c.layout .depthOne) m).length ≤ 1) :
    hd1Bar c P m = gBar c P (pageParent (c.layout .depthOne) m) := by
  apply hd1Bar_of_terms
  intro ps hps
  obtain ⟨j, hj⟩ := flatCopyDistPerm_marginal (c.layout .depthOne) ps m
    (by rw [copies_depthOne]; omega) hle
  have hs := spineMask_lt (c.layout .depthOne) m
  have hp := headD_nonemptyPages_lt (c.layout .depthOne) m
  rw [spine_length_depthOne] at hs
  rw [page_length c (by decide)] at hp
  refine Eq.trans ?_ (gBar_toParent_pp c P (Fintype.mem_piFinset.mp hps j) hs hp)
  exact avgStab_congr fun p _ => congrArg (· / maskEnt P (2 ^ c.dealer)) (hj (relabelByList p P))

theorem hd1Bar_independent {k : ℕ} (c : Case) (P : ProbDist (Fin 8 → Fin k)) (m : ℕ)
    (hsp : (c.layout .depthOne).spineMask m = 2 ^ (c.layout .depthOne).spine.length - 1) :
    hd1Bar c P m + ((nonemptyPages (c.layout .depthOne) m).length - 1 : ℝ) *
        gBar c P (fullParent (c.layout .depthOne) 0) =
      ((nonemptyPages (c.layout .depthOne) m).map fun pg =>
        gBar c P (fullParent (c.layout .depthOne) pg)).sum := by
  rw [← eq_sub_iff_add_eq]
  apply hd1Bar_of_terms
  intro ps hps
  rw [eq_sub_iff_add_eq]
  have hfull : 2 ^ (c.layout .depthOne).spine.length - 1 < 16 := by
    rw [spine_length_depthOne]; decide
  rw [← active_sum (c.layout .depthOne) m
    (fun pg => gBar c P (fullParent (c.layout .depthOne) pg))
    (fun j => avgStab c.dealer fun p => (if h : j < (c.layout .depthOne).copies then
        maskEnt (relabelByList p P) (fullParent (c.layout .depthOne)
          (permMask (ps ⟨j, h⟩) (((c.layout .depthOne).pageMasks m)[j]'(by
            rw [pageMasks_length]; exact h)))) else 0) / maskEnt P (2 ^ c.dealer))
    (fun j hj => by
      simp only [dite_eq_left hj]
      exact gBar_toParent_pp c P (Fintype.mem_piFinset.mp hps ⟨j, hj⟩) hfull
        (pageMasks_lt_eight c (by decide) m _ (List.getElem_mem _)))]
  rw [avgStab_list_sum (dealer_cases c)]
  unfold hd1Term gBar
  rw [avgStab_mul, ← avgStab_add]
  refine avgStab_congr fun p _ => ?_
  have h := flatCopyDistPerm_independent (c.layout .depthOne) ps (relabelByList p P) m hsp
  simp only [div_eq_mul_inv, List.sum_map_mul_right]
  refine Eq.trans ?_ (congrArg (· * (maskEnt P (2 ^ c.dealer))⁻¹) h)
  change _ = (_ + _ * maskEnt (relabelByList p P) (fullParent (c.layout .depthOne) 0)) * _
  ring

end

end InfoTheory.PaperProofs.VamosDepth2InformationRatio
