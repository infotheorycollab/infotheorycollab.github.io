module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Coordinates
public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Dual

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {J X : Type} [Fintype J] [Fintype X] [DecidableEq J]
variable {a : J → ℂ} {ρ : Option X → Op J} {σ : X → Op J} {p : Option X → ℝ} {μ c E : ℝ}

def anchored (a : J → ℂ) (σ : X → Op J) : Option X → Op J
  | none => ket a
  | some x => σ x

omit [DecidableEq J] [Fintype J] in
theorem tensor_scaled (A : Op J) (t : ℝ) (n : ℕ) :
    tensor n ((t : ℂ) • A) = ((t^n : ℝ) : ℂ) • tensor n A := by
  ext i j
  simp [tensor,prod_mul_distrib]

theorem tensor_domination {A B : Op J} (hA : A.PosSemidef) (hμ : 0 < μ)
    (hle : (μ:ℂ) • A ≤ B) (n : ℕ) (N : Op (Fin n → J)) (hN : N.PosSemidef) :
    μ^n * (tensor n A * N).trace.re ≤ (tensor n B * N).trace.re := by
  have hh := tr_mono hN (tensor_mono (n := n)
    (hA.smul (Complex.zero_le_real.mpr hμ.le)) hle)
  rwa [tensor_scaled,Matrix.smul_mul,trace_smul,smul_eq_mul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hh

theorem full_anchor {M : Option X → Op J} (hm : M ∈ fullPOVM (Option X) J)
    (a : J → ℂ) (σ : X → Op J) :
    M ∘ some ∈ feasible X J ∧
    risk a σ 1 (fun _ => 1) (M ∘ some) = ∑ i, (anchored a σ i * M i).trace.re := by
  have he : M none + ∑ x, M (some x) = 1 := by simpa [Fintype.sum_option] using hm.2
  have hr : remainder (M ∘ some) = M none := by
    simp [remainder,sub_eq_iff_eq_add,he]
  constructor
  · rw [feasible_iff,hr]
    exact ⟨hm.1 _,fun _ => hm.1 _,he⟩
  · rw [risk,hr,Fintype.sum_option,anchored,trace_mul_comm,trace_ket,one_mul]
    congr 1
    exact sum_congr rfl fun x _ => by rw [one_mul,trace_mul_comm]; rfl

theorem dominated_error (a : J → ℂ) (hσ : ∀ x, (σ x).PosSemidef)
    (hμ : 0 < μ) (hle : ∀ i, (μ:ℂ) • anchored a σ i ≤ ρ i)
    (hc : 0 < c) (hp : ∀ i, c ≤ p i) (n : ℕ) :
    c * (μ^n * optimal a σ 1 (fun _ => 1) n) ≤ errorProb ρ p n := by
  classical
  refine le_csInf ⟨_,Set.mem_image_of_mem _ (full_simple none)⟩ ?_
  rintro _ ⟨M,hM,rfl⟩
  obtain ⟨hf,hh⟩ := full_anchor hM (copies n a) (tensor n ∘ σ)
  obtain ⟨_,_,_,hk⟩ := optimal_attained a σ 1 (fun _ => 1) n
  have ht (i : Option X) : anchored (copies n a) (tensor n ∘ σ) i = tensor n (anchored a σ i) := by
    cases i
    · exact (tensor_ket _).symm
    · rfl
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((hk _ hf).trans_eq hh)
    (pow_nonneg hμ.le n)) hc.le).trans
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [ht]
  have h₀ : (anchored a σ i).PosSemidef := by
    cases i
    · exact ket_pos _
    · exact hσ _
  have hρ : (ρ i).PosSemidef := ((h₀.smul (Complex.zero_le_real.mpr hμ.le)).nonneg.trans (hle i)).posSemidef
  exact (mul_le_mul_of_nonneg_left (tensor_domination h₀ hμ (hle i) n _ (hM.1 i)) hc.le).trans
    (mul_le_mul_of_nonneg_right (hp i) (trace_pos (tensor_psd hρ) (hM.1 i)))

theorem domination_converse (a : J → ℂ) (hσ : ∀ x, (σ x).PosSemidef)
    (hμ : 0 < μ) (hle : ∀ i, (μ:ℂ) • anchored a σ i ≤ ρ i)
    (hρ : ∀ i, (ρ i).PosSemidef) (ht : ∀ i, (ρ i).trace = 1)
    (hp : ∀ i, p i ∈ Set.Ioc (0:ℝ) 1)
    (hg : Tendsto (rate (optimal a σ 1 (fun _ => 1))) atTop (𝓝 E))
    (hz : ∀ᶠ n in atTop, 0 < optimal a σ 1 (fun _ => 1) n) :
    limsup (rate (errorProb ρ p)) atTop ≤ E + log μ⁻¹ := by
  obtain ⟨i,_,hi⟩ := exists_min_image univ p univ_nonempty
  have hc := (hp i).1
  have hb := dominated_error a hσ hμ hle hc (fun x => hi x (mem_univ _))
  have hv : Tendsto (fun n : ℕ => rate (optimal a σ 1 (fun _ => 1)) n +
      log μ⁻¹ - log (p i) / n) atTop (𝓝 (E + log μ⁻¹)) := by
    simpa using (hg.add_const (log μ⁻¹)).sub ((tendsto_const_nhds (x := log (p i))).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  have h₀ : ∀ᶠ n in atTop, 0 ≤ rate (errorProb ρ p) n := by
    filter_upwards [hz] with n hn
    exact div_nonneg (neg_nonneg.mpr (log_nonpos
      ((mul_pos hc (mul_pos (pow_pos hμ n) hn)).le.trans (hb n)) (errorProb_le hρ ht hp n)))
      (by positivity)
  refine (limsup_le_limsup ?_ (isCoboundedUnder_le_of_eventually_le atTop h₀)
    hv.isBoundedUnder_le).trans_eq hv.limsup_eq
  filter_upwards [hz,eventually_gt_atTop 0] with n hn h₀
  have hh := log_le_log (mul_pos hc (mul_pos (pow_pos hμ n) hn)) (hb n)
  rw [log_mul hc.ne' (by positivity),log_mul (by positivity) hn.ne',log_pow] at hh
  rw [rate,rate,log_inv]
  field_simp
  linarith

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
