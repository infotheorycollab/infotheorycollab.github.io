import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.FaceBounds

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

open MultiReceiverWiretapXorEve.Shearer
namespace FaceCode
variable {G : Type} [Fintype G] [AddCommGroup G] (ν : ProbDist G) (C : ∀ n, FaceCode G n)

theorem shift_lims {x y : ℕ → ℝ} {b : ℝ}
    (hh : IsBoundedUnder (· ≤ ·) atTop x) (hl : IsBoundedUnder (· ≥ ·) atTop x)
    (hy : Tendsto y atTop (𝓝 b)) :
    limsup (x+y) atTop = limsup x atTop+b ∧
      liminf (x+y) atTop = liminf x atTop+b := by
  constructor
  · refine le_antisymm ?_ ?_
    · simpa only [hy.limsup_eq] using
        limsup_add_le hl hh hy.isBoundedUnder_ge.isCoboundedUnder_le hy.isBoundedUnder_le
    simpa only [hy.liminf_eq] using
      le_limsup_add hh hl.isCoboundedUnder_le hy.isBoundedUnder_le hy.isBoundedUnder_ge
  · rw [add_comm x y, add_comm (liminf x atTop)]
    refine le_antisymm ?_ ?_
    · simpa only [hy.limsup_eq] using
        liminf_add_le hy.isBoundedUnder_ge hy.isBoundedUnder_le hl hh.isCoboundedUnder_ge
    simpa only [hy.liminf_eq] using
      le_liminf_add hy.isBoundedUnder_ge hy.isBoundedUnder_le hl hh.isCoboundedUnder_ge

def spills (n : ℕ) := (C n).spill ν
def reaches (n : ℕ) := (C n).reach ν
def directs (n : ℕ) := (C n).direct ν

structure Reliable (r R S : ℝ) : Prop where
  rates : Tendsto (fun n => (C n).rate) atTop (𝓝 r)
  error : Tendsto (fun n => (C n).error ν) atTop (𝓝 0)
  links : ∃ a b : ℕ → ℝ, Tendsto a atTop (𝓝 R) ∧ Tendsto b atTop (𝓝 S) ∧
    ∀ᶠ n in atTop, (C n).first ≤ a n ∧ (C n).second ≤ b n

variable {ν C} {r R S : ℝ}

lemma Reliable.delivered_rate (h : Reliable ν C r R S) :
    Tendsto (fun n => (C n).lower ν) atTop (𝓝 r) := by
  simpa only [lower,sub_zero,zero_mul] using
    (h.rates.sub tendsto_one_div_atTop_nhds_zero_nat).sub (h.error.mul h.rates)

lemma Reliable.upper (h : Reliable ν C r R S) :
    IsBoundedUnder (· ≤ ·) atTop (spills ν C) ∧
    r + limsup (spills ν C) atTop ≤ S := by
  obtain ⟨a,b,_,hb,he⟩ := h.links
  let g := fun n => b n - (C n).lower ν
  have hg : Tendsto g atTop (𝓝 (S-r)) := hb.sub h.delivered_rate
  have hu : ∀ᶠ n in atTop, spills ν C n ≤ g n := by
    filter_upwards [he] with n hn
    exact le_sub_iff_add_le'.mpr (((C n).hidden_bound ν).trans hn.2)
  have hl : IsBoundedUnder (· ≥ ·) atTop (spills ν C) := by
    refine ⟨0,?_⟩
    change ∀ᶠ n in atTop, 0 ≤ spills ν C n
    exact Eventually.of_forall fun n => div_nonneg (cinfo_nonnegative _ _ _ _) (Nat.cast_nonneg n)
  have hs := limsup_le_limsup hu hl.isCoboundedUnder_le hg.isBoundedUnder_le
  rw [hg.limsup_eq] at hs
  refine ⟨?_,by linarith⟩
  obtain ⟨m,hm⟩ := hg.isBoundedUnder_le
  change ∀ᶠ n in atTop, g n ≤ m at hm
  refine ⟨m,?_⟩
  change ∀ᶠ n in atTop, spills ν C n ≤ m
  exact (hu.and hm).mono fun _ h' => h'.1.trans h'.2
end FaceCode

open Lean in
run_cmd do
  for n in #[``FaceCode.shift_lims, ``FaceCode.Reliable.delivered_rate, ``FaceCode.Reliable.upper] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
