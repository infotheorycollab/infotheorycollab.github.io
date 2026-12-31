module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Many

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {J : Type} [Fintype J] [DecidableEq J] {a : J → ℂ}
variable {L : Bool → J → ℝ} {ρ : Bool → Op J} {D U : Op J}

def axialDifference (P : J → ℝ) (L : Bool → J → ℝ) :=
  average P (jointCost L true) - average P (jointCost L false)

theorem equalized_convergence (ha : star a ⬝ᵥ a = 1) (hρ : ∀ x, (ρ x).PosDef)
    (hle : ∀ x, ρ x ≤ 1) (hD : D.PosDef) (hd : D ≤ 1) (hf : D *ᵥ a = a)
    (hu : Uᴴ * U = 1) (he : U * Uᴴ = 1)
    (h : ∀ x, Uᴴ * sandwich D (ρ x) * U = diagR (L x)) (hl : ∀ x j, 0 < L x j)
    (h₁ : ∀ x j, L x j ≤ 1) (hz : axialDifference (weights (Uᴴ *ᵥ a)) L = 0)
    {w : ℝ} {p : Bool → ℝ} (hw : w ∈ Set.Ioc (0:ℝ) 1) (hp : ∀ x, p x ∈ Set.Ioc (0:ℝ) 1) :
    Tendsto (rate (optimal a ρ w p)) atTop (𝓝 (exponentInf (harmonic a ρ))) := by
  let P := weights (Uᴴ *ᵥ a)
  have hk : law P := weights_law (by
    rw [star_mulVec,conjTranspose_conjTranspose,← dotProduct_mulVec,mulVec_mulVec,he,one_mulVec,ha])
  refine congruence_exact ha hρ hle hD hd hf hu he h hl h₁ (fun x => ?_) hw hp
  rw [(congruence_formula ha hρ hle hD hf hu he h hl).1]
  have hm : masked P L = P := by
    funext j; simp [masked,fun x => hl x j]
  change jointValue P L ≤ average P (jointCost L x)
  rw [jointValue,hm]
  obtain ⟨y,hy⟩ := (saddle_iff hk.1 (hk.2.symm ▸ one_pos) (jointCost L) _).mp le_rfl
    P hk (fun _ h => h)
  rw [divergence_self,zero_add] at hy
  have hh : average P (jointCost L true) = average P (jointCost L false) := sub_eq_zero.mp hz
  cases x <;> cases y <;> first | exact hy | exact hy.trans_eq hh | exact hy.trans_eq hh.symm

def lowerPurity : ℝ := 0.8511855987
def upperPurity : ℝ := 0.8511855988
def purityWindow := Set.Icc lowerPurity upperPurity

/-- An IVT bridge from interval enclosures of the endpoint signs to
operational equality at an interior parameter. The data are the two
positive spectra in their common ordering and the corresponding weights. -/
theorem equalizing_root (ha : star a ⬝ᵥ a = 1) (family : ℝ → Bool → Op J)
    (spectra : ℝ → Bool → J → ℝ) (massAt : ℝ → J → ℝ)
    (hs : ∀ x j, ContinuousOn (fun t => spectra t x j) purityWindow)
    (hm : ∀ j, ContinuousOn (fun t => massAt t j) purityWindow)
    (hl : ∀ t ∈ purityWindow, ∀ x j, 0 < spectra t x j)
    (h₁ : ∀ t ∈ purityWindow, ∀ x j, spectra t x j ≤ 1)
    (hρ : ∀ t ∈ purityWindow, ∀ x, (family t x).PosDef)
    (hle : ∀ t ∈ purityWindow, ∀ x, family t x ≤ 1)
    (h : ∀ t ∈ purityWindow, ∃ D U : Op J, D.PosDef ∧ D ≤ 1 ∧ D *ᵥ a = a ∧ Uᴴ * U = 1 ∧
      U * Uᴴ = 1 ∧ weights (Uᴴ *ᵥ a) = massAt t ∧
      ∀ x, Uᴴ * sandwich D (family t x) * U = diagR (spectra t x))
    (hleft : 0 < axialDifference (massAt lowerPurity) (spectra lowerPurity))
    (hright : axialDifference (massAt upperPurity) (spectra upperPurity) < 0) :
    ∃ t ∈ Set.Ioo lowerPurity upperPurity, axialDifference (massAt t) (spectra t) = 0 ∧
      ∀ w ∈ Set.Ioc (0:ℝ) 1, ∀ p : Bool → ℝ, (∀ x, p x ∈ Set.Ioc (0:ℝ) 1) →
        Tendsto (rate (optimal a (family t) w p)) atTop (𝓝 (exponentInf (harmonic a (family t)))) := by
  have hc (x : Bool) : ContinuousOn (fun t => average (massAt t) (jointCost (spectra t) x)) purityWindow := by
    exact continuousOn_finsetSum _ fun j _ => (hm j).mul
      ((hs x j).log (fun t ht => (hl t ht x j).ne')).neg
  have he : ContinuousOn (fun t => axialDifference (massAt t) (spectra t)) purityWindow :=
    (hc true).sub (hc false)
  obtain ⟨t,ht,heq⟩ := intermediate_value_Icc' (by norm_num [lowerPurity,upperPurity] :
    lowerPurity ≤ upperPurity) he (show (0:ℝ) ∈ Set.Icc _ _ from ⟨hright.le,hleft.le⟩)
  obtain ⟨B,V,hB,hb,hf,hv,hu,hp,hx⟩ := h t ht
  refine ⟨t,⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩,heq,fun w hw p hp' => ?_⟩
  · intro h; subst t; exact hleft.ne' heq
  · intro h; subst t; exact hright.ne heq
  exact equalized_convergence ha (hρ t ht) (hle t ht) hB hb hf hv hu hx (hl t ht)
    (h₁ t ht) (by rwa [hp]) hw hp'

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
