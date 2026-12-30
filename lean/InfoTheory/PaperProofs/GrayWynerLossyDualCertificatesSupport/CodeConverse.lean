import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Deterministic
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

theorem log_cap {n m : ℕ} {R : ℝ} (hR : 0 ≤ R) (hm : 0 < m) (hc : m ≤ cap n R) :
    InfoTheory.log2 m ≤ n*R := by
  have h := Real.log_le_log (show (0:ℝ) < m by exact_mod_cast hm)
    ((Nat.cast_le.mpr hc).trans (cap_bound n hR))
  rw [Real.log_rpow (by norm_num : (0:ℝ) < 2)] at h
  exact (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr h

theorem code_point {n m : ℕ} {D F R : ℝ} (hD : 0 ≤ D) (hF : 0 ≤ F) (hR : 0 ≤ R)
    (hm : 0 < m) (hc : m ≤ cap n R) (h : common p W V d e n m D F) :
    (n:ℝ)*R ∈ Block.feasible n p W V d e D F := by
  obtain ⟨f,u,v,hu,hv⟩ := h
  obtain ⟨s,hs⟩ := Coordinates.exists_coordinates (q := (iidDist p n).pmf)
    ⟨(iidDist p n).nonneg,(iidDist p n).sum_one⟩ (signal f)
  rw [Block.rates_eq]
  exact Broadcast.common_only _ _ s.split
    ((rate_bound _ (Block.channel n W) (Block.total n d) f hs hm).trans (log_cap hR hm hc))
    ((rate_bound _ (Block.channel n V) (Block.total n e) f hs hm).trans (log_cap hR hm hc))
    ((loss_bound _ (Block.channel n W) (Block.total n d) f hs u).trans hu)
    ((loss_bound _ (Block.channel n V) (Block.total n e) f hs v).trans hv)
    (by positivity) (by positivity)

theorem code_converse {D F R : ℝ} (hD : 0 ≤ D) (hF : 0 ≤ F) (h : R ∈ rates p W V d e D F)
    {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n in atTop, (n:ℝ)*(R+a) ∈ Block.feasible n p W V d e (D+a) (F+a) := by
  filter_upwards [reduce p W V d e h ha] with n hn
  obtain ⟨m,hc,hm,hcode⟩ := hn
  exact code_point p W V d e (by positivity) (by positivity) (add_nonneg h.1 ha.le) hm hc hcode

end Operational

open Lean in
run_cmd do
  for n in #[``Operational.log_cap, ``Operational.code_point, ``Operational.code_converse] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
