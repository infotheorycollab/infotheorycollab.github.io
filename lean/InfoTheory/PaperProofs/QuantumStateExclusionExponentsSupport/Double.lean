module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Separation
public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Dicke

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {p ε δ μ : ℝ}

def equator (p : ℝ) := ternary (ket north) (signal p) (perturb p 0)

theorem equator_dicke (hp : p ∈ Set.Ioo (0:ℝ) (1/2)) {n : ℕ} (hn : 0 < n) :
    binaryD p - log (n+1:ℝ)/n ∈ blockRates (equator p) n := by
  let b (i : Fin n → Fin 2) := bins i 0
  have hp' := hp.1
  have hq : 0 < 1-p := by linarith [hp.2]
  have hf : ∀ j, 0 ≤ pairValues p (1-p) j := by
    intro j; fin_cases j <;> simp [pairValues,hp'.le,hq.le]
  have hk j : (signalData hp).s j * pairValues p (1-p) j = p*(1-p) := by
    rw [signal_values]; fin_cases j <;> simp [pairValues,mul_comm]
  obtain ⟨hM,hh⟩ := dicke_measurement_bound (signalData hp) north hf (signal_reverse hp)
    (mul_pos hp' hq) hk b (fun _ _ => equal_qubit _) (fun _ _ => equal_qubit _)
  refine ⟨_,inferInstance,_,hM,symmetricTilt 0,symmetricTilt_law ⟨le_rfl,zero_le_one⟩,
    hh.trans_eq ?_⟩
  rw [Fintype.card_fin,Nat.cast_add,Nat.cast_one,rpow_def_of_pos (pow_pos (mul_pos hp' hq) n),
    log_pow,binaryD,show -(n:ℝ)*(-(1/2)*log (p*(1-p)) - log (n+1:ℝ)/n) =
      log (n+1:ℝ) + (n*log (p*(1-p)))*((1:ℝ)/2) by field_simp; ring,
    exp_add,exp_log (by positivity)]

theorem two_copy (hp : p ∈ Set.Ioo (0:ℝ) (1/2)) :
    -(1/2)*log (3*p*(1-p)) ∈ blockRates (equator p) 2 := by
  have h := equator_dicke hp (n := 2) (by norm_num)
  have hq : 0 < 1-p := by linarith [hp.2]
  have hk := hp.1
  convert h using 1
  rw [binaryD,mul_assoc (3:ℝ),log_mul (by norm_num) (mul_pos hk hq).ne']
  norm_num
  ring

theorem equator_pos (hp : p ∈ Set.Ioo (0:ℝ) (1/2)) (i : Option Bool) :
    (equator p i).PosSemidef := by
  cases i
  · exact ket_pos _
  · rename_i i; cases i <;> exact (polar_pd (bloch_radius hp) _).posSemidef

theorem equator_trace (p : ℝ) (i : Option Bool) : (equator p i).trace = 1 := by
  cases i
  · change (ket north).trace = 1
    rw [← one_mul (ket _),trace_ket,quad,one_mulVec,north_unit]
  · rename_i i; cases i <;> exact polar_trace _ _

theorem equator_all (hp : p ∈ Set.Ioo (0:ℝ) (1/2)) :
    IsLUB (regularizedRates (equator p)) (binaryD p) := by
  have ht : Tendsto (rate (optimal north (noiseLaw p 0) 1 (fun _ => 1))) atTop (𝓝 (binaryD p)) := by
    have hw : (1:ℝ) ∈ Set.Ioc 0 1 := ⟨one_pos,le_rfl⟩
    have hh := polar_north (bloch_radius hp) (θ := -(π/2)) (by simp) hw (p := fun _ => 1)
      (fun _ => hw)
    simpa [polarFamily,noiseLaw,signal,perturb,baseline_binary (p := p) ⟨hp.1,by linarith [hp.2]⟩] using hh
  constructor
  · intro R hR
    by_contra! h
    obtain ⟨S,hS,hS'⟩ := exists_between h
    have hk := regularized_achieve (equator_pos hp) (equator_trace p)
      (p := fun _ => 1) (fun _ => ⟨one_pos,le_rfl⟩) hR hS'
    have hd (i : Option Bool) : ((1:ℝ):ℂ) • anchored north (noiseLaw p 0) i ≤ equator p i := by
      rw [Complex.ofReal_one,one_smul]; cases i
      · exact le_rfl
      rename_i i; cases i <;> exact le_rfl
    have hl := dominated_error north (σ := noiseLaw p 0) (fun i => (noise_pos hp 0 i).posSemidef)
      one_pos hd one_pos (p := fun _ => 1) (fun _ => le_rfl)
    obtain ⟨n,hn,he,h₀⟩ := (hk.and ((ht.eventually (gt_mem_nhds hS)).and
      (eventually_gt_atTop 0))).exists
    have hv := hl n
    rw [one_pow,one_mul,one_mul] at hv
    have hu := (harmonic_exponent (noise_pos hp 0)
      (fun x => state_contraction (noise_pos hp 0 x).posSemidef (noise_trace _ _ x))
      north_unit one_pos le_rfl (p := fun _ => 1) (fun _ => one_pos)).2.2.1 n
    have hh := log_lt_log hu (hv.trans_lt hn)
    rw [log_exp] at hh
    have h₁ := (div_lt_iff₀ (show 0 < (n:ℝ) by positivity)).mp he
    linarith
  intro R hR
  by_contra! h
  obtain ⟨S,hS,hS'⟩ := exists_between h
  obtain ⟨n,hn,hn'⟩ := ((poly_small (sub_pos.mpr hS') 1 1).and (eventually_gt_atTop 0)).exists
  rw [one_mul,pow_one] at hn
  have hh := log_le_log (by positivity) hn
  rw [log_exp] at hh
  apply hS.not_ge
  apply le_trans _ (hR ⟨n,hn',equator_dicke hp hn'⟩)
  rw [le_sub_comm,div_le_iff₀ (by positivity : 0 < (n:ℝ))]
  linarith

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
