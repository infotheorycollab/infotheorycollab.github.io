import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Signs
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
variable {A B X Y D E : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

open Filter Topology
variable {G H O : Type} [Fintype G] [Fintype H] [Fintype O] [Nonempty O]
  [Nonempty X] [Nonempty Y] [Nonempty D] [Nonempty E]
namespace Channel
variable (C : Channel A B X Y G H O D E)

open Packing Sensing
variable [Nonempty A] [Nonempty B] (U : Cloud X Y) {x z : Point}
  {r s η W : ℝ} {t : Tests} {b k R n m : ℕ}

theorem fixed_blocks
    (hr : r ∈ Set.Icc 0 x.1) (hs : s ∈ Set.Icc 0 x.2.1)
    (hz : z.1 ≤ shannonEntropy C.a ∧ z.2.1 ≤ shannonEntropy C.b)
    (hg : margins C z x r s t η) (ht : valid C U t) (he : 0 < η)
    (hp : ∀ᶠ m : ℕ in atTop, ∃ S : Sensing A B D E m k, packed C.a C.b C.d C.e z η S)
    (hd : z.2.2.1 ≤ x.2.2.1) (hf : z.2.2.2 ≤ x.2.2.2)
    (hd₀ : ∀ i j w, 0 ≤ C.d i j w) (he₀ : ∀ i j w, 0 ≤ C.e i j w)
    (hW : 0 ≤ W) (hd' : ∀ i j w, |C.d i j w| ≤ W) (he' : ∀ i j w, |C.e i j w| ≤ W)
    (hR : b+k ≤ R) (hb : b < R) :
    C.achievable (operating b R W η x) := by
  obtain ⟨m,S,hS⟩ := hp.exists
  obtain ⟨hx,hy⟩ := C.distortion_sign hd₀ he₀ S hS
  have hx' := hx.trans (add_le_add_left hd η)
  have hy' := hy.trans (add_le_add_left hf η)
  have hq : 0 ≤ Stream.fraction b R := by unfold Stream.fraction; positivity
  have hq' : 0 ≤ 1-Stream.fraction b R := by
    unfold Stream.fraction
    rw [sub_nonneg,div_le_iff₀ (by positivity),one_mul]
    exact (show (b:ℝ) ≤ R by exact_mod_cast hb.le).trans (by linarith)
  have hR' : 0 < R := by omega
  have hlim := growing hR'
  have henv := ((envelope_limit C U t η ht he).comp hlim).const_mul (R:ℝ)
  rw [mul_zero] at henv
  refine C.eventual_codes (mul_nonneg hq (hr.1.trans hr.2))
    (mul_nonneg hq (hs.1.trans hs.2)) (add_nonneg hx' (mul_nonneg hq' hW))
    (add_nonneg hy' (mul_nonneg hq' hW)) (2*W) _ henv ?_
  have htiny : Tendsto (fun j : ℕ => 1/(j:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (R*R), hlim.eventually hp,
    hlim.eventually (htiny.eventually (ge_mem_nhds he))] with i hi hpack hsmall
  obtain ⟨hm,h₁,h₂⟩ := lengths hR' (show R*R ≤ i+1 by omega)
  letI : NeZero ((i+1)/R) := ⟨hm.ne'⟩
  obtain ⟨T,hT⟩ := hpack
  exact C.blocks U hr hs hz hg he hsmall T hT hd hf hx' hy' hW hd' he' hR hb h₁ h₂
end Channel
open Lean in
run_cmd do
  for n in #[``Channel.fixed_blocks] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
