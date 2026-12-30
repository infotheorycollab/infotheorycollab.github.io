import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Signs
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

def half : Weight := ⟨1/2,by constructor <;> norm_num⟩
def both (q : Weight) : Weight :=
  ⟨q.val^2,sq_nonneg _, by nlinarith [q.property.1,q.property.2]⟩
def single (q : Weight) : Weight :=
  ⟨2*q.val/(1+q.val),by
    have h := q.property.1
    exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith [q.property.2])⟩⟩

def spike (q : Weight) (P : GroupPMF G) := mix q (dirac 0) P

theorem origin_finite : (dirac (0:G)).HasFiniteEntropy := by
  refine summable_of_ne_finset_zero (s := {0}) ?_
  intro x hx
  simp only [Finset.mem_singleton] at hx
  simp [dirac,hx,entTerm_zero]

theorem origin_entropy : (dirac (0:G)).entropy = 0 := by
  rw [entropy_eq_finset_sum _ (s := {0})]
  · simp [dirac,entTerm_one]
  · intro x hx
    simp only [Finset.mem_singleton] at hx
    simp [dirac,hx]

theorem spike_entropy (q : Weight) {P : GroupPMF G} (hp : P.HasFiniteEntropy)
    (hz : P.pmf 0 = 0) :
    (spike q P).entropy = q.val * P.entropy + binEnt q.val := by
  unfold spike
  rw [entropy_disjoint q origin_finite hp, origin_entropy,mul_zero,zero_add]
  intro x
  by_cases h : x = 0
  · exact Or.inr (h ▸ hz)
  · left; simp [dirac,h]

theorem reflect_spike (q : Weight) (P : GroupPMF G) :
    reflect (spike q P) = spike q (reflect P) := by
  apply GroupPMF.ext
  intro x
  simp [reflect,spike,mix,dirac]

theorem tail_law (q : Weight) (P Q : GroupPMF G) :
    (spike q P).conv (spike q Q) =
      mix (both q) (spike (single q) (mix half P Q)) (P.conv Q) := by
  unfold spike
  rw [mix_conv,dirac_zero_conv,conv_mix,conv_dirac_zero]
  apply GroupPMF.ext
  intro x
  simp only [mix,both,single,half]
  have h : 0 < 1+q.val := by linarith [q.property.1]
  field_simp
  ring

open Lean in
run_cmd do
  for n in #[``both, ``single, ``spike, ``origin_finite, ``origin_entropy, ``spike_entropy, ``reflect_spike, ``tail_law] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
