import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.BlockSource
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set Filter Bridge
namespace Operational
variable {X Z T Y U : Type} [Fintype X] [Fintype Z] [Fintype T]
    [Fintype Y] [Fintype U] [Nonempty Y] [Nonempty U]
    (p : ProbDist X) (W : X → ProbDist Z) (V : X → ProbDist T)
    (d : X → Y → ℝ) (e : X → U → ℝ)

/-- A feasible point at a stricter distortion absorbs the common code
tolerance. The same mixing coefficient works for every blocklength. -/
theorem mix_point {n : ℕ} {R T D F a b t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hb : b = t*a)
    (h : (n:ℝ)*(R+b) ∈ Block.feasible n p W V d e (D+b) (F+b))
    (k : (n:ℝ)*(T+b) ∈ Block.feasible n p W V d e (D-a+b) (F-a+b)) :
    (n:ℝ)*((1-t)*R+t*T+b) ∈ Block.feasible n p W V d e D F := by
  rw [Block.rates_eq] at h k ⊢
  let A := Block.layer n W d
  let B := Block.layer n V e
  let q := (iidDist p n).pmf
  have hh := Broadcast.convex A B q
    (show ((n:ℝ)*(R+b),n*(D+b),n*(F+b)) ∈ Broadcast.slice A B q from h)
    (show ((n:ℝ)*(T+b),n*(D-a+b),n*(F-a+b)) ∈ Broadcast.slice A B q from k)
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  change ((n:ℝ)*((1-t)*R+t*T+b),n*D,n*F) ∈ Broadcast.slice A B q
  convert hh using 1
  ext <;> simp [hb] <;> ring

theorem weight {T R δ ε : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R) (hd : 0 < δ) (he : 0 < ε) :
    ∃ t ∈ Icc (0:ℝ) 1, 0 < t*δ ∧ (1-t)*R+t*T+t*δ < R+ε := by
  let t := ε/(δ+T+ε)
  have hk : 0 < δ+T+ε := by positivity
  have ht : 0 < t := div_pos he hk
  have hu : t ≤ 1 := (div_le_one hk).mpr (by linarith)
  have hh : t*(δ+T+ε) = ε := div_mul_cancel₀ _ hk.ne'
  exact ⟨t,⟨ht.le,hu⟩,mul_pos ht hd,by linarith only [hh,mul_nonneg ht.le hR,mul_pos ht he]⟩

end Operational

open Lean in
run_cmd do
  for n in #[``Operational.mix_point, ``Operational.weight] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
