module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Advantage
public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Binary

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {p ε δ μ : ℝ}

def signal (p : ℝ) := polar (1-2*p) (-(π/2))
def perturb (p δ : ℝ) := polar (1-2*p) (π/2-δ)
def noisy (ε : ℝ) := diagR (pairValues (1-ε) ε)
def triple (p ε δ : ℝ) := ternary (noisy ε) (signal p) (perturb p δ)
def noiseLaw (p δ : ℝ) := pair (signal p) (perturb p δ)

theorem bloch_radius (hp : p ∈ Set.Ioo (0:ℝ) (1/2)) : 1-2*p ∈ Set.Ioo (0:ℝ) 1 :=
  ⟨by linarith [hp.2],by linarith [hp.1]⟩

def signalData (hp : p ∈ Set.Ioo (0:ℝ) (1/2)) : Spectral (signal p) :=
  polarData (bloch_radius hp) (-(π/2))

theorem signal_values (hp : p ∈ Set.Ioo (0:ℝ) (1/2)) :
    (signalData hp).s = pairValues (1-p) p := by
  funext i
  fin_cases i <;> simp [signalData,polarData,pairValues] <;> ring

theorem noisy_pos (hε : ε ∈ Set.Ioo (0:ℝ) 1) : (noisy ε).PosDef := by
  apply PosDef.diagonal
  intro i
  apply Complex.zero_lt_real.mpr
  fin_cases i <;> simp [pairValues,hε.1,hε.2]

theorem noisy_trace (ε : ℝ) : (noisy ε).trace = 1 := by
  simp [noisy,diagR,trace_diagonal,Fin.sum_univ_two,pairValues]

def noisyData (hε : ε ∈ Set.Ioo (0:ℝ) 1) : Spectral (noisy ε) where
  U := 1
  s := pairValues (1-ε) ε
  left := by simp
  right := by simp
  nonneg := by intro i; fin_cases i <;> simp [pairValues] <;> linarith [hε.1,hε.2]
  eq := by simp [noisy]

theorem signal_reverse (hp : p ∈ Set.Ioo (0:ℝ) (1/2)) :
    perturb p 0 = (signalData hp).functional (pairValues p (1-p)) := by
  have he := frame_formula (-(π/2)) (1/2) (-(1-2*p)/2)
  rw [show (1:ℝ)/2 + -(1-2*p)/2 = p by ring,
    show (1:ℝ)/2 - -(1-2*p)/2 = 1-p by ring] at he
  change perturb p 0 = rotate (frame (-(π/2))) _
  rw [he,perturb,polar,sub_zero,sin_neg,cos_neg,cos_pi_div_two,sin_pi_div_two]
  congr 1 <;> ring

theorem noise_sector (hp : p ∈ Set.Ioo (0:ℝ) (1/2))
    (hd : perturb p δ ≤ (μ:ℂ) • perturb p 0) :
    perturb p δ ≤ (signalData hp).functional (fun j => μ * pairValues p (1-p) j) := by
  apply hd.trans_eq
  rw [signal_reverse hp,Spectral.expand,Spectral.expand,Finset.smul_sum]
  simp only [smul_smul,Complex.ofReal_mul]

theorem noisy_factor (hε : ε ∈ Set.Ioo (0:ℝ) 1) {s : ℝ} (hs : 0 < s) :
    ∑ j, (noisyData hε).s j ^ s ≤ 1 + (ε*(1-ε))^s := by
  have hp := hε.1
  have hq := sub_pos.mpr hε.2
  have hh := rpow_le_one hp.le hε.2.le hs.le
  have hk := rpow_le_one hq.le (sub_le_self _ hp.le) hs.le
  rw [Fin.sum_univ_two,mul_rpow hp.le hq.le]
  change (1-ε)^s + ε^s ≤ _
  nlinarith only [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hk)]

theorem collective_witness (hp : p ∈ Set.Ioo (0:ℝ) (1/2)) (hε : ε ∈ Set.Ioo (0:ℝ) 1)
    (hμ : 0 < μ) (hd : perturb p δ ≤ (μ:ℂ) • perturb p 0)
    {s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1)
    {R : ℝ} (hR : R < pivotRate (μ*p*(1-p)) (1+(ε*(1-ε))^s) s) :
    R ∈ regularizedRates (triple p ε δ) := by
  have hq : 0 < 1-p := by linarith [hp.2]
  have hm := hp.1
  have hn := hε.1
  have hk := sub_pos.mpr hε.2
  apply pivot_achievable (signalData hp) (noisyData hε) ?_
    (polar_pd (bloch_radius hp) _).posSemidef (noise_sector hp hd)
    (by positivity) ?_ ⟨hs.1.le,hs.2.le⟩ (by positivity) (noisy_factor hε hs.1) hR
  · intro i; fin_cases i <;> simp [pairValues] <;> positivity
  · intro i; rw [signal_values]; fin_cases i <;> simp [pairValues] <;> ring

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
