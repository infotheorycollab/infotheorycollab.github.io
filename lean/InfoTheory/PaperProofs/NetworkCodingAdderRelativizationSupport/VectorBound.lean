import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.LinearWings
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Characterization
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
variable {V K M t : ℕ} {N : MultiSourceDAG V K}

variable {n b : ℕ}

theorem dimension_rate {c : ℝ} {k : ℕ} (ht : 0 < t)
    (h : ((k - K*(t-k) : ℕ) : ℝ) / t ≤ c) (hk : K*k ≤ K*t) :
    (k:ℝ)/t ≤ 1 - (1-c)/(K+1) := by
  rw [div_le_iff₀ (by positivity)] at h
  have hh : (k:ℝ) - ((K:ℝ)*t - K*k) ≤ c*t := by
    rw [Nat.mul_sub] at h
    apply le_trans _ h
    rw [← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_sub hk]
    rw [sub_le_iff_le_add,← Nat.cast_add,Nat.cast_le]
    omega
  rw [le_sub_comm,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < (t:ℝ) by positivity)
  field_simp
  linarith

theorem hub_linear_bound {c : ℝ} (hc : 0 ≤ c)
    (h : capacity (VectorRate (Feasible N)) ≤ ENNReal.ofReal c) :
    capacity (VectorRate (HubLinear N)) ≤ ENNReal.ofReal (1 - (1-c)/(K+1)) := by
  apply capacity_upper
  rintro _ ⟨F,f,hf,k,t,ht,hu,rfl⟩
  letI := f
  let d := k - K*(t-k)
  have ha : VectorRate (Feasible N) ((d:ℝ)/t) :=
    ⟨F,f,hf,d,t,ht,hub_restrict hu le_rfl,rfl⟩
  have he : ENNReal.ofReal ((d:ℝ)/t) ≤ capacity (VectorRate (Feasible N)) :=
    le_iSup_of_le _ (le_iSup_of_le ha le_rfl)
  apply dimension_rate ht ((ENNReal.ofReal_le_ofReal_iff hc).mp (he.trans h))
  obtain ⟨Y,_,hy,_⟩ := hu
  have hi : Function.Injective Y := fun _ _ e => funext fun i => hy _ _ i (congrFun e i)
  have hm := LinearMap.finrank_le_finrank_of_injective hi
  rwa [block_dim,block_dim] at hm

theorem strict_linear_bound {c : ℝ} (hc : c < 1) (K : ℕ) :
    ENNReal.ofReal (1-(1-c)/(K+1)) < 1 := by
  rw [ENNReal.ofReal_lt_one]
  exact sub_lt_self _ (div_pos (sub_pos.mpr hc) (by positivity))

open Lean in
run_cmd do
  for n in #[``dimension_rate, ``hub_linear_bound, ``strict_linear_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
