import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunAbel
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunStart

/-! At the endpoint the changed cylinders for either symbol have total mass one half. In particular, there is no contribution from an infinite constant run. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal

variable {n : ℕ}

open Filter
open scoped Topology
variable {X : StationaryLaw} {p : RunLaw} {μ d : ℝ}

theorem Residual.changed_sum (h : Residual X p μ) (hd : 0 ≤ d) (hu : d < 1)
    (a : Bool) : HasSum (changed (X.thinned hd hu) a []) (1/2:ℝ) := by
  let r := changed (X.thinned hd hu) a []
  let g := observe X d (!a) [!a]
  let t := fun s => d+(1-d)*s
  have he (s : ℝ) (hs : 0 ≤ s) (hv : s < 1) :
      (1-p.pgf d*p.pgf (t s)) * transform s r =
        transform (t s) p.tail * ((1-p.pgf d^2)*g) := by
    unfold t r g
    rw [h.changed_transform hd hu hs hv,mul_left_comm,h.merge hd hu hs hv]
  obtain ⟨ht,hb⟩ := affine_limit hd hu
  have hh : Tendsto (fun s => p.pgf (t s)) (𝓝[<] (1:ℝ)) (𝓝 1) := by
    have hh' := ht.mul (at_one_limit p.mass_unit p.total ht hb)
    simpa only [RunLaw.mass_transform,one_mul] using hh'
  have hf := at_one_limit p.tail_unit (p.tail_sum h.mean) ht hb
  have hw : ∀ᶠ s in 𝓝[<] (1:ℝ), 0 ≤ s ∧ s ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with s hs hs'
    exact ⟨le_of_lt hs',le_of_lt hs⟩
  have hr : Summable r := changed_summable _ _
  have hz := at_one_limit (changed_unit _ _ _) hr.hasSum
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) hw
  have hy := ((hh.const_mul (p.pgf d)).const_sub 1).mul hz
  have hk : (1-p.pgf d*1) * (∑' n, r n) = μ * ((1-p.pgf d^2)*g) := by
    apply tendsto_nhds_unique_of_eventuallyEq hy (hf.mul_const _)
    filter_upwards [hw,self_mem_nhdsWithin] with s hs hv
    exact he s hs.1 hv
  have hv := (p.pgf_bound hd hu.le).2.trans_lt hu
  have hx : (1+p.pgf d)*g*(2*μ) = 1 :=
    (eq_div_iff (by have := h.pos; positivity)).mp (h.observe_first hd hu (!a))
  have hy' : (∑' n, r n) = 1/2 := by
    apply mul_left_cancel₀ (sub_pos.mpr hv).ne'
    linarith [congrArg (fun x => (1-p.pgf d)*x) hx]
  rw [← hy']
  exact hr.hasSum

open Lean in
run_cmd do
  for nm in #[``Residual.changed_sum] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal
end
