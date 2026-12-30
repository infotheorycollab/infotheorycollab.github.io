import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Decomposition
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

def rho (P : GroupPMF G) := plus P / minus P

theorem minus_nonneg {P : GroupPMF G} (hp : P.HasFiniteEntropy) : 0 ≤ minus P :=
  sub_nonneg.mpr (entropy_conv_ge_left _ _ hp (reflect_finite hp))

theorem plus_le {P : GroupPMF G} (hp : P.HasFiniteEntropy) : plus P ≤ P.entropy := by
  unfold plus
  linarith [entropy_conv_le_add P P hp hp]

theorem plus_twice {P : GroupPMF G} (hp : P.HasFiniteEntropy) : plus P ≤ 2*minus P := by
  have h := entropy_conv_submodular (reflect P) P P (reflect_finite hp) hp hp
  rw [conv_assoc,conv_comm (reflect P) P,reflect_entropy] at h
  have hg := entropy_conv_ge_right (reflect P) (P.conv P) (reflect_finite hp)
    (hasFiniteEntropy_conv _ _ hp hp)
  unfold plus minus
  linarith only [h,hg]

/-- Include the baseline one, also giving the trivial group a well-defined value. -/
def ratios (G : Type) [AddCommGroup G] : Set ℝ :=
  insert 1 {r | ∃ P : GroupPMF G, P.HasFiniteEntropy ∧ 0 < minus P ∧ r = rho P}

def cmax (G : Type) [AddCommGroup G] := sSup (ratios G)
def K (G : Type) [AddCommGroup G] := 1 - 1 / cmax G

theorem ratio_bound : ∀ r ∈ ratios G, r ≤ 2 := by
  rintro r (rfl|⟨P,hp,h,rfl⟩)
  · norm_num
  exact (div_le_iff₀ h).mpr (plus_twice hp)

theorem cmax_one : 1 ≤ cmax G :=
  le_csSup (show BddAbove (ratios G) from ⟨2,fun r h => ratio_bound r h⟩)
    (Set.mem_insert 1 _)

theorem K_bounds : 0 ≤ K G ∧ K G < 1 := by
  have hc : 1 ≤ cmax G := cmax_one
  have h : 0 < cmax G := by linarith
  unfold K
  exact ⟨sub_nonneg.mpr ((div_le_iff₀ h).mpr (by linarith)),sub_lt_self _ (by positivity)⟩

theorem excess {P : GroupPMF G} (hp : P.HasFiniteEntropy) :
    plus P - minus P ≤ K G * plus P := by
  have hc : 0 < cmax G := lt_of_lt_of_le zero_lt_one cmax_one
  have h : plus P ≤ cmax G * minus P := by
    rcases (minus_nonneg hp).eq_or_lt with he|he
    · rw [← he,mul_zero]
      linarith only [he,plus_twice hp]
    apply (div_le_iff₀ he).mp
    exact le_csSup (show BddAbove (ratios G) from ⟨2,fun r h => ratio_bound r h⟩)
      (show rho P ∈ ratios G from Or.inr ⟨P,hp,he,rfl⟩)
  unfold K
  rw [sub_mul,one_mul,div_mul_eq_mul_div,one_mul]
  exact sub_le_sub_left ((div_le_iff₀ hc).mpr (by rwa [mul_comm])) _

open Lean in
run_cmd do
  for n in #[``rho, ``minus_nonneg, ``plus_le, ``plus_twice, ``ratios, ``cmax, ``K, ``ratio_bound, ``cmax_one, ``K_bounds, ``excess] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
