import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockWitness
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
variable [Nonempty I] [Nonempty J] [Nonempty L]

open Polynomial

theorem polynomial {p : ℝ[X]} (hd : 0 < d) (hp : p.natDegree ≤ d) (h1 : p.eval 1 = 0)
    {M : FaithfulChannelMap I J} {Q : FaithfulChannelMap I L}
    {N : FaithfulChannelMap (Slot d × I) (Slot d × J)}
    {P : FaithfulChannelMap (Slot d × I) (Slot d × L)}
    (hn : Respects M N) (hk : Respects Q P)
    {W D : Op I} (hw : IsState W) (hf : IsStrictlyPos W) (he : D.IsHermitian)
    (hi : 0 < ∫ s in (0:ℝ)..1, p.eval s ^ 2 * (metric M W D s - metric Q W D s)) :
    Advantage N P := by
  obtain ⟨a,c,ha,hc⟩ := rational hd hp h1
    ((metric_cont M hf D).sub (metric_cont Q hf D)) hi
  obtain ⟨r,hr,hu⟩ := active ha c hf he
  obtain ⟨t,ht,hg⟩ := gain ha (map_state M hw) (map_state Q hw)
    (M.map_strictlyPos hf) (Q.map_strictlyPos hf) (M.map_hermitian he)
    (Q.map_hermitian he) hr (map_active hn hu) (map_active hk hu) hc
  let z := (mass a)⁻¹
  have hz : 0 < z := inv_pos.mpr (mass_pos ha)
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
  have htr : ((z:ℂ) • curve a c W D (t*r)).trace = 1 := by
    rw [trace_smul,curve_trace hw,smul_eq_mul,← Complex.ofReal_mul]
    simp [z,(mass_pos ha).ne']
  apply witness (isStrictlyPos_smul (hu t ht') hz) htr hw z
  rw [P.map_smul,P.map_smul,N.map_smul,N.map_smul,map_curve hn,map_curve hk,
    shift,hk _ _,hn _ _,scale_metric (map_active hk hu t ht') _ hz,
    scale_metric (map_active hn hu t ht') _ hz]
  exact mul_lt_mul_of_pos_left hg hz

end Block
open Lean in
run_cmd do
  for n in #[``Block.polynomial] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
