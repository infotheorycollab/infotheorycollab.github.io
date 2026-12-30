import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.GadgetOne
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.GadgetForward
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Subcode
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.ScheduledRate
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
variable {V K M t : ℕ} {N : MultiSourceDAG V K}

variable {n b : ℕ}

open Filter

theorem old_restrict {m : ℕ} {e : Encoder N M (units V t)} (hm : m ≤ M)
    (hd : Decodes e univ) :
    ∃ e : Encoder N m (units V t), Free e ∧ Decodes e univ := by
  let f := fun _ : Fin K => Fin.castLE hm
  refine ⟨restrict e f,trivial,?_⟩
  intro v i hi x _ y _ hv
  have hx := hd v i hi (liftMsg f x) (mem_univ _) (liftMsg f y) (mem_univ _)
    ⟨hv.1,fun j hj => congrArg (f j) (hv.2 j hj)⟩
  exact Fin.ext (congrArg (fun z : Fin (M) => z.val) hx)

theorem old_below (h : capacity (Exact (Free (N := N))) = 1)
    {R : ℝ} (hr : 0 ≤ R) (hu : R < 1) : Exact (Free (N := N)) R := by
  have hl : ENNReal.ofReal R < capacity (Exact (Free (N := N))) := by
    rw [h,ENNReal.ofReal_lt_one]
    exact hu
  unfold capacity at hl
  obtain ⟨r,hr'⟩ := lt_iSup_iff.mp hl
  obtain ⟨ha,hb⟩ := lt_iSup_iff.mp hr'
  have he : R < r := lt_of_not_ge fun he => hb.not_ge (ENNReal.ofReal_le_ofReal he)
  refine ⟨hr,?_⟩
  filter_upwards [ha.2,double_messages hr he] with t ht hm
  obtain ⟨e,_,hd⟩ := ht
  have hm' : messages t R ≤ messages t r := (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans hm
  exact old_restrict hm' hd

theorem hub_perfect (h : capacity (Exact (Free (N := N))) = 1)
    (R : ℝ) (hr : 0 ≤ R) (hu : R < 1) : Perfect (HubCode N) R := by
  refine ⟨hr,?_⟩
  filter_upwards [(old_below h hr hu).2] with t ht
  obtain ⟨e,_,hd⟩ := ht
  exact hub_forward hd (by simpa using payload_fits (b := 1) hr (by simpa using hu.le) t)

theorem gadget_one (h : capacity (Exact (Free (N := N))) = 1)
    (i : Fin K) {δ : ℝ} (hd : 0 < δ) (hu : δ < 1) :
    RateOne (HubCode N) δ ∧ RateOne (JoinedCode N i) δ := by
  refine ⟨scheme_one hd hu (fun _ hp => ⟨fun _ => ⟨0,hp⟩⟩) (hub_perfect h)
    (fun h => hub_cut i h),scheme_one hd hu (fun _ hp =>
    ⟨⟨0,hp⟩,fun _ => ⟨0,hp⟩⟩) ?_ (fun h => joined_cut h)⟩
  intro R hr hl
  refine ⟨hr,?_⟩
  filter_upwards [(hub_perfect h R hr hl).2] with t ht
  exact joint_forward i ht (by simpa using payload_fits (b := 1) hr (by simpa using hl.le) t)

open Lean in
run_cmd do
  for n in #[``old_restrict, ``old_below, ``hub_perfect, ``gadget_one] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
