import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ObjectiveRow
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open StrictLinearIipUndecidability StrictLinearIipUndecidability.FM
namespace LP

lemma active_exists {rs : List Row} {v : ℝ} (hv : IsGreatest {t | Attains 0 rs t} v) :
    ∃ r ∈ rs, active rs r = true := by
  classical
  obtain ⟨x,hx,hf⟩ := hv.1
  have h0 (r : Row) (hr : r ∈ rs) : 0 ≤ (r.1.value:ℝ) + slope 0 r * v := by
    simpa [eval,hx] using hf r hr
  let U := rs.toFinset.filter (fun r => slope 0 r < 0)
  have hupper (r : Row) (hr : r ∈ U) : v ≤ val r := by
    obtain ⟨hr,hn⟩ := Finset.mem_filter.mp hr
    rw [val,le_div_iff_of_neg hn]
    linarith only [h0 r (List.mem_toFinset.mp hr)]
  have hmax (t : ℝ) (ht : v ≤ t) (hb : ∀ r ∈ U, t ≤ val r) : t ≤ v := by
    apply hv.2
    refine ⟨fun _ => t,rfl,fun r hr => ?_⟩
    simp only [eval,Nat.zero_add,Finset.range_one,Finset.sum_singleton]
    by_cases hn : slope 0 r < 0
    · have hh := hb r (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hr,hn⟩)
      rw [val,le_div_iff_of_neg hn] at hh
      linarith only [hh]
    exact (h0 r hr).trans (add_le_add_right (mul_le_mul_of_nonneg_left ht (le_of_not_gt hn)) _)
  have hne : U.Nonempty := by
    by_contra h
    exact (lt_add_one v).not_ge (hmax _ (lt_add_one v).le fun r hr => (h ⟨r,hr⟩).elim)
  obtain ⟨r,hr,hmin⟩ := Finset.exists_min_image U val hne
  have h := hmax _ (hupper r hr) hmin
  obtain ⟨hr,hn⟩ := Finset.mem_filter.mp hr
  refine ⟨r,List.mem_toFinset.mp hr,Bool.and_eq_true _ _ |>.mpr ⟨?_,(test_iff _ _).mpr ?_⟩⟩
  · apply decide_eq_true
    simpa [slope,SignedCode.value,sub_neg] using hn
  · refine ⟨x,fun s hs => ?_⟩
    rcases List.mem_cons.mp hs with rfl | hs
    · rw [opposite_eval]
      rw [val,div_le_iff_of_neg hn] at h
      simp [eval,hx]
      linarith only [h]
    exact hf s hs

/-- A signed numerator and positive denominator, both read from
the active row. The returned ratio need not be in lowest terms. -/
def solve (k : ℕ) (rs : List Row) : SignedCode × ℕ :=
  let r := pick (toLine k rs)
  let a := coeff 0 r.2
  (r.1, a.2-a.1)

theorem prim_solve : Primrec₂ solve := by
  change Primrec (fun x : ℕ × List Row => solve x.1 x.2)
  have hr : Primrec (fun x : ℕ × List Row => pick (toLine x.1 x.2)) :=
    prim_pick.comp (prim_toLine.comp Primrec.fst Primrec.snd)
  have ha := prim_coeff.comp (Primrec.const 0) (Primrec.snd.comp hr)
  exact (Primrec.fst.comp hr).pair
    (Primrec.nat_sub.comp (Primrec.snd.comp ha) (Primrec.fst.comp ha))

theorem solve_exact {k : ℕ} {rs : List Row} {v : ℝ}
    (h : IsGreatest {t | Attains k rs t} v) :
    0 < (solve k rs).2 ∧ ((solve k rs).1.value:ℝ) / (solve k rs).2 = v := by
  have he : {t | Attains 0 (toLine k rs) t} = {t | Attains k rs t} := by
    ext; exact line_iff _ _ _
  rw [← he] at h
  obtain ⟨hm,ha⟩ := pick_mem (active_exists h)
  have hv := (optimal hm ha).unique h
  let r := pick (toLine k rs)
  let a := coeff 0 r.2
  have hn : a.1 < a.2 := of_decide_eq_true ((Bool.and_eq_true _ _).mp ha).1
  refine ⟨Nat.sub_pos_of_lt hn,?_⟩
  change (r.1.value:ℝ) / ((a.2-a.1:ℕ):ℝ) = v
  have hs : ((a.2-a.1:ℕ):ℝ) = -slope 0 r := by
    rw [Nat.cast_sub hn.le]
    simp [slope,SignedCode.value,a]
  rw [hs,div_neg,← neg_div]
  exact hv

end LP

open Lean in
run_cmd do
  for n in #[``LP.active_exists, ``LP.prim_solve, ``LP.solve_exact] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
