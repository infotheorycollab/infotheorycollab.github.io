import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.FaceAsymptotic

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

open MultiReceiverWiretapXorEve.Shearer
namespace FaceCode
variable {G : Type} [Fintype G] [AddCommGroup G] {ν : ProbDist G} {C : ∀ n, FaceCode G n}
  {R S : ℝ}

/-- In order, the eight deviations are H(B)-L, H(U)-R, I(U;T,B), I(X;V)-c,
I(X;T,B|V), H(X|V)-R, I(U;V), and H(U|X,V), with normalized entropies. -/
theorem rigidity
    (h : Reliable ν C (log2 (Fintype.card G)-shannonEntropy ν+R) R S) :
    let L := log2 (Fintype.card G)
    let c := L-shannonEntropy ν
    (∀ i, Tendsto (fun n => (C n).facts ν R c L i) atTop (𝓝 0)) ∧
    (∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, R - e n ≤ given ((C n).law ν) (C n).v (C n).b/n) ∧
    c+R+limsup (spills ν C) atTop ≤ S ∧
    c+R+limsup (spills ν C) atTop = limsup (reaches ν C) atTop + R ∧
    (R ≤ liminf (spills ν C) atTop ↔ c+R ≤ liminf (reaches ν C) atTop) ∧
    (R ≤ liminf (spills ν C) atTop → c+2*R ≤ S) := by
  intro L c
  obtain ⟨a,b,ha,_,hab⟩ := h.links
  let e := fun n => max (a n - R) (max ((C n).rate-(c+R)) (c+R-(C n).lower ν))
  have he : Tendsto e atTop (𝓝 0) := by
    have hi := (ha.sub (tendsto_const_nhds (x:=R))).max
      ((h.rates.sub (tendsto_const_nhds (x:=c+R))).max
      ((tendsto_const_nhds (x:=c+R)).sub h.delivered_rate))
    simpa only [e,c,L,sub_self,max_self] using hi
  have hh : ∀ᶠ n in atTop, (∀ i, |(C n).facts ν R c L i| ≤ 3*e n) ∧
      R-e n ≤ given ((C n).law ν) (C n).v (C n).b/n := by
    filter_upwards [hab,eventually_gt_atTop 0] with n hn hn'
    have h₁ : a n-R ≤ e n := le_max_left _ _
    have h₂ : (C n).rate-(c+R) ≤ e n := (le_max_left _ _).trans (le_max_right _ _)
    have h₃ : c+R-(C n).lower ν ≤ e n := (le_max_right _ _).trans (le_max_right _ _)
    exact (C n).estimates ν hn' (R:=R) (e:=e n)
      (by linarith [hn.1]) (by linarith) (by linarith)
  have ht (i) : Tendsto (fun n => (C n).facts ν R c L i) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    refine squeeze_zero' (.of_forall fun n => abs_nonneg _) (hh.mono fun _ hn => hn.1 i) ?_
    simpa using he.const_mul 3
  have hd : Tendsto (directs ν C) atTop (𝓝 c) := by
    have hh' : Tendsto (fun n => directs ν C n-c) atTop (𝓝 0) := ht 3
    simpa using hh'.add_const c
  have hl : IsBoundedUnder (· ≥ ·) atTop (spills ν C) := by
    refine ⟨0,?_⟩
    change ∀ᶠ n in atTop, 0 ≤ spills ν C n
    exact Eventually.of_forall fun n => div_nonneg (cinfo_nonnegative _ _ _ _) (Nat.cast_nonneg n)
  have hx : reaches ν C = spills ν C + directs ν C := funext fun n => (C n).balance ν
  obtain ⟨hu,hs⟩ := shift_lims h.upper.1 hl hd
  rw [← hx] at hu hs
  have hv := liminf_le_limsup h.upper.1 hl
  have hy : c+R+limsup (spills ν C) atTop ≤ S := h.upper.2
  refine ⟨ht,⟨e,he,hh.mono fun _ hn => hn.2⟩,hy,by linarith,?_,?_
    ⟩
  · constructor <;> intro hi <;> linarith
  intro hi
  linarith
end FaceCode

open Lean in
run_cmd do
  for n in #[``FaceCode.rigidity] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
