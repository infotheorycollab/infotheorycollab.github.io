module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Perturb
public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Local

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {p ε δ μ : ℝ}

variable {J : Type} [Fintype J] [DecidableEq J] {A B : Op J} {a : J → ℂ}

theorem information_shift (ha : star a ⬝ᵥ a = 1) (hA : A.PosDef) (hB : B.PosDef)
    (hμ : 0 < μ) (h : (μ:ℂ) • A ≤ B)
    {Y : Type} [Fintype Y] {N : Y → Op J} (hN : N ∈ fullPOVM Y J) :
    information B a N ≤ information A a N - log μ := by
  have he := (measured_pure_law hN ha).2
  conv_rhs => rhs; rw [← one_mul (log μ),← he,Finset.sum_mul]
  rw [information,information,divergence,divergence,← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  rcases (Q_nonneg (hN.1 i) a).eq_or_lt with hi|hi
  · simp [← hi]
  have hp := likelihood_positive ha hA (hN.1 i) hi
  have hq := likelihood_positive ha hB (hN.1 i) hi
  have hh : μ * obs A (N i) ≤ obs B (N i) := by
    have ht := tr_mono (hN.1 i) h
    rw [Matrix.smul_mul,trace_smul,smul_eq_mul,Complex.re_ofReal_mul,trace_mul_comm A,
      trace_mul_comm B] at ht
    exact ht
  have hk := log_le_log (mul_pos hμ hp) hh
  rw [log_mul hμ.ne' hp.ne'] at hk
  simp only [Function.comp_apply]
  linarith only [mul_le_mul_of_nonneg_left hk hi.le]

theorem measured_shift (ha : star a ⬝ᵥ a = 1) (hA : A.PosDef) (hB : B.PosDef)
    (ht : B.trace = 1) (hμ : 0 < μ) (h : (μ:ℂ) • A ≤ B) :
    measured B a ≤ measured A a - log μ := by
  let := anchor_nonempty ha
  obtain ⟨ν,hν,hv⟩ := spectral_floor hA
  let D := spectral (adj_pd ha hν.le hA).posSemidef
  have hb : BddAbove (scores A a) := by
    refine ⟨Q D.hamiltonian a,?_⟩
    rintro s ⟨Z,k,F,hF,rfl⟩
    let := k
    exact measured_adjusted D ha hA hν hv (adj_pd ha hν.le hA).eigenvalues_pos hF
  refine csSup_le ⟨_,score_zero ha ht⟩ ?_
  rintro r ⟨Y,i,N,hN,rfl⟩
  let := i
  have hh : information A a N ≤ measured A a := le_csSup hb ⟨Y,i,N,hN,rfl⟩
  exact (information_shift ha hA hB hμ h hN).trans (sub_le_sub hh le_rfl)

theorem baseline_binary (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    baseline (1-2*p) = binaryD p := by
  have hh : 0 < p*(1-p) := mul_pos hp.1 (sub_pos.mpr hp.2)
  rw [baseline,binaryD,show 1-(1-2*p)^2 = 2^2*(p*(1-p)) by ring,
    log_mul (by norm_num) hh.ne',log_pow]
  push_cast
  ring

theorem north_commute (c x z : ℝ) (h : Commute (ket north) (meridian c x z)) :
    x = 0 := by
  have he := congrArg (fun A : Op (Fin 2) => A 0 1) h.eq
  simp only [Matrix.mul_apply,Fin.sum_univ_two,ket,vecMulVec_apply,Pi.star_apply] at he
  simpa [north,meridian] using he

theorem equator_measured (hp : p ∈ Set.Ioo (0:ℝ) (1/2)) (θ : ℝ) (hc : cos θ = 0)
    (hs : sin θ ≠ 0) :
    0 ≤ measured (polar (1-2*p) θ) north ∧
    measured (polar (1-2*p) θ) north < binaryD p := by
  have hη := bloch_radius hp
  obtain ⟨h₀,_,hh⟩ := measured_strict (polarData hη θ) north_unit (polar_pd hη θ)
    (polar_trace _ _) (polar_eigen hη θ)
  have hk : ¬ Commute (ket north) (polar (1-2*p) θ) := fun h =>
    mul_ne_zero (div_ne_zero hη.1.ne' two_ne_zero) hs (north_commute _ _ _ h)
  have ht := hh hk
  rw [Q,polar_log,meridian_quad,Complex.ofReal_re,hc,mul_zero,add_zero,
    baseline_binary ⟨hp.1,by linarith [hp.2]⟩] at ht
  exact ⟨h₀,ht⟩

def measurementMax (p δ : ℝ) :=
  max (measured (signal p) north) (measured (perturb p δ) north)

theorem measurement_gap (hp : p ∈ Set.Ioo (0:ℝ) (1/2)) :
    0 ≤ measurementMax p 0 ∧ measurementMax p 0 < binaryD p := by
  have h₁ := equator_measured hp (-(π/2)) (by simp) (by simp)
  have h₂ := equator_measured hp (π/2-0) (by simp) (by simp)
  exact ⟨h₁.1.trans (le_max_left _ _),max_lt h₁.2 h₂.2⟩

theorem measurement_gap_all (hp : p ∈ Set.Ioo (0:ℝ) 1) (hne : p ≠ 1/2) :
    0 ≤ measurementMax p 0 ∧ measurementMax p 0 < binaryD p := by
  rcases lt_or_gt_of_ne hne with h|h
  · exact measurement_gap ⟨hp.1,h⟩
  have he : signal (1-p) = perturb p 0 := by
    unfold signal perturb polar
    simp
    congr 1; ring
  have hf : perturb (1-p) 0 = signal p := by
    unfold signal perturb polar
    simp
    congr 1; ring
  have hk := measurement_gap (p := 1-p) ⟨by linarith [hp.2],by linarith⟩
  rw [measurementMax,he,hf,max_comm,show binaryD (1-p) = binaryD p by
    simp [binaryD,mul_comm]] at hk
  exact hk

theorem measured_near (hp : p ∈ Set.Ioo (0:ℝ) (1/2)) (hδ : δ ∈ Set.Ico (0:ℝ) p) :
    measurementMax p δ ≤ measurementMax p 0 - log (1-δ/p) := by
  have hη := bloch_radius hp
  have hμ := sub_pos.mpr ((div_lt_one hp.1).mpr hδ.2)
  have hd : log (1-δ/p) ≤ 0 := log_nonpos hμ.le (sub_le_self _ (div_nonneg hδ.1 hp.1.le))
  have hh := measured_shift north_unit (polar_pd hη (π/2-0)) (polar_pd hη (π/2-δ))
    (polar_trace _ _) hμ (perturb_order hp hδ.1).2
  unfold measurementMax
  exact max_le ((le_max_left _ (measured (perturb p 0) north)).trans (by linarith))
    (hh.trans (sub_le_sub (le_max_right _ _) le_rfl))

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
