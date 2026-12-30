import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockLocal
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockNoisyEnv
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Real

open Matrix Set
open scoped Matrix Kronecker ComplexOrder ComplexConjugate
open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
open InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
namespace Block
variable {I : Type} [Fintype I] [DecidableEq I]
variable {d : ℕ}
variable {J L : Type} [Fintype J] [Fintype L] [DecidableEq J] [DecidableEq L]
variable {R X B E : Type} [Fintype R] [Fintype X] [Fintype B] [Fintype E]
  [DecidableEq R] [DecidableEq X] [DecidableEq B] [DecidableEq E]

theorem given_trace {A : Op (Bit × Bit)} (ha : A.PosDef) (hs : Perturb.Mixture A)
    {t : ℝ} (ht : 0 < t) (he : A.trace = (t:ℂ)) :
    let X := ((t⁻¹:ℝ):ℂ) • A
    IsState X ∧ X.PosDef ∧ Tie.Separable X := by
  have hp := ha.smul (Complex.zero_lt_real.mpr (inv_pos.mpr ht))
  have hh : (((t⁻¹:ℝ):ℂ) • A).trace = 1 := by
    rw [trace_smul,smul_eq_mul,he,← Complex.ofReal_mul,inv_mul_cancel₀ ht.ne',Complex.ofReal_one]
  exact ⟨⟨hp.posSemidef,hh⟩,hp,(hs.scale (inv_pos.mpr ht).le).separable hh⟩

theorem remove_scale {V F : Op I} {W D : Op B} {t : ℝ} (ht : 0 < t)
    (h : Dominates ((t:ℂ) • V) ((t:ℂ) • F) ((t:ℂ) • W) ((t:ℂ) • D)) :
    Dominates V F W D := by
  rintro u hu _ ⟨G,hg,rfl⟩
  have hx : t*u ∈ upperBounds (scores ((t:ℂ) • V) ((t:ℂ) • F)) := by
    rintro _ ⟨H,hh,rfl⟩
    rw [score_scale]
    exact mul_le_mul_of_nonneg_left (hu ⟨_,hh,rfl⟩) ht.le
  exact le_of_mul_le_mul_left (h hx ⟨_,hg,score_scale _ _ G t⟩) ht

theorem trL_scale (A : Op (R × X)) (z : ℂ) : trL (z • A) = z • trL A := by
  ext i j
  simp [trL,Finset.mul_sum]

theorem ref_scale (N : Chan X B E) (z : ℂ) (A : Op (R × X)) :
    N.refOut (z • A) = z • N.refOut A := by
  rw [← carry_out,← carry_out,out_smul]

theorem local_measured (N : Chan Bit Bit E) (h : SeparatelyMeasured N)
    {K : Op Bit} (hk : IsUnit K) {A C : Op (Bit × Bit)}
    (ha : A.PosDef) (hc : C.PosDef) (sa : Tie.Separable A) (sc : Tie.Separable C)
    (he : trL C = trL A) :
    MeasuredAt N (act K C) (act K A) := by
  have hp := local_pos hk ha
  have ht := Complex.pos_iff.mp hp.trace_pos
  have hr : (act K A).trace = ((act K A).trace.re : ℂ) := by apply Complex.ext <;> simp [ht.2]
  have hl : trL (act K C) = trL (act K A) := by rw [local_trace,local_trace,he]
  obtain ⟨hs,hf,hm⟩ := given_trace hp (local_mixture K sa) ht.1 hr
  obtain ⟨hs',hf',hm'⟩ := given_trace (local_pos hk hc) (local_mixture K sc) ht.1
    (by rw [← trace_trL,hl,trace_trL]; exact hr)
  have hx := h _ _ hs' hs hf' hf hm' hm (by rw [trL_scale,trL_scale,hl])
  simp only [MeasuredAt,env_scale,ref_scale,← smul_sub] at hx
  exact remove_scale (inv_pos.mpr ht.1) hx
end Block
open Lean in
run_cmd do
  for n in #[``Block.given_trace, ``Block.remove_scale, ``Block.trL_scale, ``Block.ref_scale, ``Block.local_measured] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
