import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.HaarTest

/-! Uniform operational lower bound at growing rank. -/
noncomputable section
open Matrix Finset Real Function MeasureTheory InfoTheory
open scoped Matrix MatrixOrder ComplexOrder
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Hybrid
open Recovery (Op Hist power GroupE uniform)
open Lobatto Spectral Toss RareBlock Product
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d m : ℕ} {ε κ : ℝ}

def floorPrice (d : ℕ) (κ ε : ℝ) :=
  κ*((d:ℝ)+1)^2 / (10^11*ε*log ((d:ℝ)+1)^2)

lemma regime {a : ℝ} (hd : 20 ≤ d) (hk : 2 ≤ κ) (he : 0 < ε)
    (he' : ε ≤ (κ-1)/(30000000*log ((d:ℝ)+1)^2))
    (ha : 0 ≤ a) (ha' : a ≤ 10000*log (d:ℝ)^2) :
    (1+a)*(1000*ε/κ) ≤ 1/2 ∧
    ((d:ℝ)^2/128 < 12*m*(a*(1000*ε/κ)) → floorPrice d κ ε ≤ m) := by
  have hd' : 20 ≤ (d:ℝ) := by exact_mod_cast hd
  have hk' : 0 < κ := by linarith
  have hl := log_size hd'
  have ht := Real.log_le_log (by linarith : 0 < (d:ℝ)) (show (d:ℝ) ≤ d+1 by linarith)
  have hl' := hl.trans ht
  have hu : a ≤ 10000*log ((d:ℝ)+1)^2 :=
    ha'.trans (by gcongr)
  have hw : 1+a ≤ 10001*log ((d:ℝ)+1)^2 := by nlinarith
  constructor
  · rw [← mul_div_assoc,div_le_iff₀ hk']
    have hb := (le_div_iff₀ (by positivity : 0 < 30000000*log ((d:ℝ)+1)^2)).mp he'
    linarith [mul_le_mul_of_nonneg_right hw he.le]
  intro h
  rw [← mul_div_assoc,← mul_div_assoc,lt_div_iff₀ hk'] at h
  unfold floorPrice
  rw [div_le_iff₀ (by positivity)]
  have hv : ((d:ℝ)+1)^2 ≤ 4*d^2 := by nlinarith
  have hu' := mul_le_mul_of_nonneg_left hu (show 0 ≤ (m:ℝ)*ε by positivity)
  linarith [mul_le_mul_of_nonneg_right hv hk'.le,show 0 ≤ (d:ℝ)^2*κ by positivity]

theorem growing_rank (hd : 20 ≤ d) (hu : log (d:ℝ)^4 ≤ (d:ℝ)/10^18)
    (hk : 2 ≤ κ) (he : 0 < ε) (he₁ : ε ≤ 1/2000)
    (he₂ : ε ≤ (κ-1)/(30000000*log ((d:ℝ)+1)^2))
    (M : ι → Op (Hist m (Fin (d+1)))) (val : ι → ℝ)
    (hM : ∀ i, (M i).PosSemidef) (hs : ∑ i, M i=1)
    (hacc : accurate (1000*ε) κ ε M val) : floorPrice d κ ε ≤ m := by
  let B := d/4
  let P := d-B
  have hB : 0 < B := by unfold B;omega
  have hp : 0 < P := by unfold P B;omega
  have hr : d=B+P := by unfold P B;omega
  have hp' : 3*B ≤ P := by unfold P B;omega
  have hd' : 20 ≤ (d:ℝ) := by exact_mod_cast hd
  have hB' : 4*(B:ℝ) ≤ d := by exact_mod_cast (show 4*B ≤ d by unfold B;omega)
  have hB'' : (d:ℝ) ≤ 5*B := by exact_mod_cast (show d ≤ 5*B by unfold B;omega)
  obtain ⟨k,hk₁,hwidth,ha'⟩ := choose_order hd' (Nat.cast_nonneg _) hB'
  obtain ⟨μ,ν,h,h',hμ,hν,hm₁,hm₂,hmatch,hgap⟩ := finite_log_gap hk₁
  let a := 32*(k:ℝ)^2
  have ha : 0 ≤ a := by unfold a;positivity
  have hc := concentration_budget hd' (Nat.cast_nonneg _) hB' hu ha ha'
  have hsep : 1/100 < target B P a d μ-target B P a d ν := by
    have h1 : 1/18 < μ (phi a)-ν (phi a) := by
      apply lt_of_lt_of_le _ hgap
      rw [div_lt_div_iff₀ (by norm_num : (0:ℝ)<18) (by positivity)]
      linarith [Real.exp_one_lt_d9]
    unfold target
    rw [← sub_div,lt_div_iff₀ (by positivity)]
    nlinarith [mul_lt_mul_of_pos_left h1 (show 0 < (B:ℝ) by positivity)]
  have hdim : Fintype.card (Space B P)=d := by simp [Space,← hr]
  let e : Fin d ≃ Space B P := (Fintype.equivFinOfCardEq hdim).symm
  letI : Nonempty (Space B P) := ⟨Sum.inl ⟨0,hB⟩⟩
  obtain ⟨hq,hprice⟩ := regime (m:=m) hd hk he he₂ ha ha'
  exact hprice (active_floor e (by omega) hp hp' (by exact_mod_cast hr) ha he rfl (by linarith)
    hk hq h h' hμ hν hm₁ hm₂ hmatch hc hwidth hsep M val hM hs hacc)

end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Hybrid
