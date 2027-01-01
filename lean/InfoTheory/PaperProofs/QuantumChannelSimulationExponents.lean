module

public import InfoTheory.PaperProofs.QuantumChannelSimulationExponentsSupport.Defs
public import InfoTheory.PaperProofs.QuantumChannelSimulationExponentsSupport.WeylFlagged
public import InfoTheory.PaperProofs.QuantumChannelSimulationExponentsSupport.Rank1QC
public import InfoTheory.PaperProofs.QuantumChannelSimulationExponentsSupport.EndpointConverse
public import InfoTheory.PaperProofs.QuantumChannelSimulationExponentsSupport.ErasureSR
public import InfoTheory.PaperProofs.QuantumChannelSimulationExponentsSupport.WernerHolevo
public import InfoTheory.PaperProofs.QuantumChannelSimulationExponentsSupport.MultiCopyWH
public import InfoTheory.PaperProofs.QuantumChannelSimulationExponentsSupport.AmplitudeDamping

/-!
# Quantum Channel Simulation: Exponents, Endpoints, and Port-Based Scaling

Checkpoint containing components of the manuscript's numbered results. The declarations
include finite identities, scalar bounds and implications conditional on operational
hypotheses. The paper's verification map records the scope of these components.
The guard checks for the standard axioms `propext`, `Classical.choice` and `Quot.sound`.
-/

public section

open Filter Topology Matrix BigOperators
open scoped ComplexOrder

namespace InfoTheory.PaperProofs.QuantumChannelSimulationExponents

open WeylFlagged Rank1QC EndpointConverse ErasureTree WernerHolevo MultiCopyWH AmplitudeDamping

/-! ### Operational Nonnegativity, Choi PSD, & `sInf` Upper-Bound Lemmas -/

lemma matPower_trace_re_nonneg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (s : ℝ) :
    0 ≤ (matPower A s).trace.re := by
  unfold matPower
  split_ifs with h
  · let U := h.isHermitian.eigenvectorUnitary
    have htr : ((U : Matrix (Fin d) (Fin d) ℂ) *
        Matrix.diagonal (fun i => ((h.isHermitian.eigenvalues i ^ s : ℝ) : ℂ)) *
        (U : Matrix (Fin d) (Fin d) ℂ)ᴴ).trace =
        (Matrix.diagonal (fun i => ((h.isHermitian.eigenvalues i ^ s : ℝ) : ℂ))).trace := by
      rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
      have hU : (U : Matrix (Fin d) (Fin d) ℂ)ᴴ * (U : Matrix (Fin d) (Fin d) ℂ) = 1 :=
        Unitary.coe_star_mul_self U
      rw [← Matrix.mul_assoc (U : Matrix (Fin d) (Fin d) ℂ)ᴴ, hU, Matrix.one_mul]
    rw [htr, Matrix.trace_diagonal]
    simp only [Complex.re_sum, Complex.ofReal_re]
    exact Finset.sum_nonneg fun i _ => Real.rpow_nonneg (h.eigenvalues_nonneg i) s
  · simp

lemma channelPurifiedDist_nonneg {d₁ d₂ : ℕ} (N M : QuantumChannel d₁ d₂) :
    0 ≤ channelPurifiedDist N M := by
  unfold channelPurifiedDist
  exact Real.sSup_nonneg fun r hr => by
    rcases hr with ⟨ψ, _, rfl⟩
    exact Real.sqrt_nonneg _

lemma halfDiamondDist_nonneg {d₁ d₂ : ℕ} (N M : QuantumChannel d₁ d₂) :
    0 ≤ halfDiamondDist N M := by
  unfold halfDiamondDist
  exact Real.sSup_nonneg fun r hr => by
    rcases hr with ⟨ψ, _, rfl⟩
    unfold halfTraceDist traceNorm matSqrt
    exact mul_nonneg (by norm_num) (matPower_trace_re_nonneg _ _)

lemma epsQuantumEA_le_of_sim {d₁ d₂ M : ℕ} (N : QuantumChannel d₁ d₂)
    (S : QuantumEASimulator d₁ d₂ M) :
    epsQuantumEA N M ≤ channelPurifiedDist N S.chan := by
  unfold epsQuantumEA
  refine csInf_le ⟨0, fun ε hε => ?_⟩ ⟨S, rfl⟩
  rcases hε with ⟨S', rfl⟩
  exact channelPurifiedDist_nonneg N S'.chan

lemma epsQuantumEADiamond_le_of_sim {d₁ d₂ M : ℕ} (N : QuantumChannel d₁ d₂)
    (S : QuantumEASimulator d₁ d₂ M) :
    epsQuantumEADiamond N M ≤ halfDiamondDist N S.chan := by
  unfold epsQuantumEADiamond
  refine csInf_le ⟨0, fun ε hε => ?_⟩ ⟨S, rfl⟩
  rcases hε with ⟨S', rfl⟩
  exact halfDiamondDist_nonneg N S'.chan

lemma epsQuantumEA_nonneg {d₁ d₂ M : ℕ} (N : QuantumChannel d₁ d₂) :
    0 ≤ epsQuantumEA N M := by
  unfold epsQuantumEA
  exact Real.sInf_nonneg fun ε hε => by
    rcases hε with ⟨S, rfl⟩
    exact channelPurifiedDist_nonneg N S.chan

lemma choiMat_posSemidef {d₁ d₂ : ℕ} (hd₂ : 0 < d₂) (N : QuantumChannel d₁ d₂) :
    (choiMat N).PosSemidef := by
  have hdiv : ∀ p : Fin (d₁ * d₂), p.1 / d₂ < d₁ := fun p =>
    Nat.div_lt_of_lt_mul (by rw [mul_comm d₂ d₁]; exact p.2)
  have heq : choiMat N = ∑ a : Fin N.numKraus,
      ketBra (fun p : Fin (d₁ * d₂) =>
        N.kraus a ⟨p.1 % d₂, Nat.mod_lt p.1 hd₂⟩ ⟨p.1 / d₂, hdiv p⟩) := by
    ext p q
    simp only [choiMat, QuantumChannel.applyMat, Matrix.of_apply, Matrix.sum_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, ketBra]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Matrix.single_apply, mul_ite, mul_one, mul_zero, Complex.star_def, Fin.ext_iff]
    rw [Finset.sum_eq_single (⟨q.1 / d₂, hdiv q⟩ : Fin d₁)]
    · rw [Finset.sum_eq_single (⟨p.1 / d₂, hdiv p⟩ : Fin d₁)]
      · simp
      · intro x₁ _ hx₁
        have hne : p.1 / d₂ ≠ x₁.1 := fun h => hx₁ (Fin.ext h.symm)
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro x _ hx
      have hne : q.1 / d₂ ≠ x.1 := fun h => hx (Fin.ext h.symm)
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [heq]
  exact Finset.sum_induction _ (fun M : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ => M.PosSemidef)
    (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero (fun a _ => ketBra_posSemidef _)

/-! ### Theorem 1: Quantum-Flagged Weyl--Replacer Family -/

/-- Weyl unitarity and consequences of a supplied exponent sandwich and rejection sampler. -/
theorem theorem1_weyl_flagged {d dOut dW : ℕ} (hd : 2 ≤ d)
    (N : QuantumChannel d dOut) (_W : CQChannel (Fin d × Fin d) dW)
    (Ival Imax : ℝ) (hImax0 : 0 ≤ Imax)
    (hsandwich : ∀ r, Ival < r → r < Imax →
      lowerExpQuantumEA N r ≤ upperExpQuantumEA N r ∧
      lowerExpQuantumNS N r ≤ upperExpQuantumNS N r ∧
      lowerExpQuantumEA N r ≤ lowerExpQuantumNS N r ∧
      upperExpQuantumEA N r ≤ upperExpQuantumNS N r ∧
      (expL N r : EReal) ≤ lowerExpQuantumEA N r ∧
      (expG N r : EReal) ≤ (expL N r : EReal) ∧
      upperExpQuantumNS N r ≤ (expG N r : EReal))
    (hrej : ∀ (n M_n : ℕ), 1 ≤ n → 1 ≤ M_n →
      ∃ S : QuantumEASimulator (d ^ n) (dOut ^ n) M_n,
        channelPurifiedDist (channelPower N n) S.chan ≤
          Real.sqrt (Real.exp (-(M_n : ℝ) / ((2 : ℝ) ^ ((n : ℝ) * Imax)))) ∧
        halfDiamondDist (channelPower N n) S.chan ≤
          Real.exp (-(M_n : ℝ) / ((2 : ℝ) ^ ((n : ℝ) * Imax)))) :
    (∀ a b : Fin d, (weylU d a b)ᴴ * weylU d a b = 1) ∧
    (∀ r, Ival < r → r < Imax →
      lowerExpQuantumEA N r = (expG N r : EReal) ∧
      upperExpQuantumEA N r = (expG N r : EReal) ∧
      lowerExpQuantumNS N r = (expG N r : EReal) ∧
      upperExpQuantumNS N r = (expG N r : EReal)) ∧
    (∀ (n M_n : ℕ), 1 ≤ n → 1 ≤ M_n →
      epsQuantumEA (channelPower N n) M_n ≤
        Real.exp (-(M_n : ℝ) / (2 * (2 : ℝ) ^ ((n : ℝ) * Imax))) ∧
      epsQuantumEADiamond (channelPower N n) M_n ≤
        Real.exp (-(M_n : ℝ) / ((2 : ℝ) ^ ((n : ℝ) * Imax)))) ∧
    (∀ (M : ℕ → ℕ), (∀ n, 1 ≤ n → 1 ≤ M n) →
      Tendsto (fun n : ℕ => (M n : ℝ) / ((n : ℝ) * ((2 : ℝ) ^ Imax) ^ n)) atTop atTop →
      lowerExp (fun n => epsQuantumEA (channelPower N n) (M n)) = ⊤) ∧
    (∀ r, Imax < r → lowerExpQuantumEA N r = ⊤) := by
  have hU : ∀ a b : Fin d, (weylU d a b)ᴴ * weylU d a b = 1 :=
    fun a b => weylU_unitary d (by omega : 0 < d) a b
  have hpart_b : ∀ r, Ival < r → r < Imax →
      lowerExpQuantumEA N r = (expG N r : EReal) ∧
      upperExpQuantumEA N r = (expG N r : EReal) ∧
      lowerExpQuantumNS N r = (expG N r : EReal) ∧
      upperExpQuantumNS N r = (expG N r : EReal) := by
    intro r h1 h2
    rcases hsandwich r h1 h2 with ⟨h1', h2', h3', h4', h5', h6', h7'⟩
    exact weyl_flagged_interior_collapse h1' h2' h3' h4' h5' h6' h7'
  have hpart_c_nonasymp : ∀ (n M_n : ℕ), 1 ≤ n → 1 ≤ M_n →
      epsQuantumEA (channelPower N n) M_n ≤
        Real.exp (-(M_n : ℝ) / (2 * (2 : ℝ) ^ ((n : ℝ) * Imax))) ∧
      epsQuantumEADiamond (channelPower N n) M_n ≤
        Real.exp (-(M_n : ℝ) / ((2 : ℝ) ^ ((n : ℝ) * Imax))) := by
    intro n M_n hn hM
    obtain ⟨S, hP, hD⟩ := hrej n M_n hn hM
    have hsqrt_eq : Real.sqrt (Real.exp (-(M_n : ℝ) / ((2 : ℝ) ^ ((n : ℝ) * Imax)))) =
        Real.exp (-(M_n : ℝ) / (2 * (2 : ℝ) ^ ((n : ℝ) * Imax))) := by
      rw [← Real.exp_half]
      congr 1; ring
    refine ⟨?_, ?_⟩
    · calc epsQuantumEA (channelPower N n) M_n
          ≤ channelPurifiedDist (channelPower N n) S.chan := epsQuantumEA_le_of_sim _ S
        _ ≤ Real.sqrt (Real.exp (-(M_n : ℝ) / ((2 : ℝ) ^ ((n : ℝ) * Imax)))) := hP
        _ = Real.exp (-(M_n : ℝ) / (2 * (2 : ℝ) ^ ((n : ℝ) * Imax))) := hsqrt_eq
    · calc epsQuantumEADiamond (channelPower N n) M_n
          ≤ halfDiamondDist (channelPower N n) S.chan := epsQuantumEADiamond_le_of_sim _ S
        _ ≤ Real.exp (-(M_n : ℝ) / ((2 : ℝ) ^ ((n : ℝ) * Imax))) := hD
  have hK1 : (1 : ℝ) ≤ (2 : ℝ) ^ Imax := Real.one_le_rpow (by norm_num) hImax0
  have hpow_eq : ∀ n : ℕ, ((2 : ℝ) ^ Imax) ^ n = (2 : ℝ) ^ ((n : ℝ) * Imax) := fun n => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
  have hpart_c_super : ∀ (M : ℕ → ℕ), (∀ n, 1 ≤ n → 1 ≤ M n) →
      Tendsto (fun n : ℕ => (M n : ℝ) / ((n : ℝ) * ((2 : ℝ) ^ Imax) ^ n)) atTop atTop →
      lowerExp (fun n => epsQuantumEA (channelPower N n) (M n)) = ⊤ := by
    intro M hM hdiv
    exact superexp_of_rejection_sampling hK1
      (fun n hn => by
        rw [hpow_eq n]
        exact (hpart_c_nonasymp n (M n) hn (hM n hn)).1)
      hdiv
  have hpart_c_inf : ∀ r, Imax < r → lowerExpQuantumEA N r = ⊤ := by
    intro r hr
    unfold lowerExpQuantumEA
    have hlogK : Real.logb 2 ((2 : ℝ) ^ Imax) = Imax :=
      Real.logb_rpow (by norm_num) (by norm_num)
    have hdiv := budget_slack_above_imax hK1 (by rwa [hlogK])
    have hM_ge : ∀ᶠ n in atTop, 1 ≤ msgBudget n r := by
      filter_upwards [hdiv.eventually_ge_atTop 1, Filter.eventually_ge_atTop (1 : ℕ)] with n hn h1
      have hpos : (0 : ℝ) < (n : ℝ) * ((2 : ℝ) ^ Imax) ^ n := by positivity
      have hMn_pos : (0 : ℝ) < (msgBudget n r : ℝ) := by
        have h1' := (le_div_iff₀ hpos).mp hn
        linarith
      exact Nat.one_le_iff_ne_zero.mpr (by intro h0; simp [h0] at hMn_pos)
    let M' : ℕ → ℕ := fun n => max 1 (msgBudget n r)
    have hdiv' : Tendsto (fun n : ℕ => (M' n : ℝ) / ((n : ℝ) * ((2 : ℝ) ^ Imax) ^ n))
        atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ hdiv
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
      have hpos : (0 : ℝ) < (n : ℝ) * ((2 : ℝ) ^ Imax) ^ n := by positivity
      exact div_le_div_of_nonneg_right (by exact_mod_cast le_max_right 1 (msgBudget n r)) hpos.le
    have htop' := hpart_c_super M' (fun n _ => le_max_left 1 _) hdiv'
    unfold lowerExp at htop' ⊢
    have hcongr : (fun n : ℕ => if n = 0 then (0 : EReal)
        else negLog2Error (epsQuantumEA (channelPower N n) (M' n)) / ((n : ℝ) : EReal)) =ᶠ[atTop]
      (fun n : ℕ => if n = 0 then (0 : EReal)
        else negLog2Error (epsQuantumEA (channelPower N n) (msgBudget n r)) / ((n : ℝ) : EReal)) := by
      filter_upwards [hM_ge] with n hn
      have hEq : M' n = msgBudget n r := max_eq_right hn
      simp only [hEq]
    rw [← Filter.liminf_congr hcongr]
    exact htop'
  exact ⟨hU, hpart_b, hpart_c_nonasymp, hpart_c_super, hpart_c_inf⟩

/-! ### Proposition 1: Exact Operational Equivalence for Erasure Channels -/

/-- Scalar erasure critical-rate properties and the purified-distance equalities from a
    supplied operational equivalence. -/
theorem proposition1_erasure_equiv {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hequiv : ∀ n M : ℕ, 1 ≤ n → 1 ≤ M →
      epsQuantumEA (channelPower (quantumErasureChannel d p hp0.le hp1.le) n) M =
        epsClassicalEA (classicalPower (classicalErasureChannel (d * d) p hp0.le hp1.le) n) M ∧
      epsQuantumEADiamond (channelPower (quantumErasureChannel d p hp0.le hp1.le) n) M =
        epsClassicalEATV (classicalPower (classicalErasureChannel (d * d) p hp0.le hp1.le) n) M ∧
      epsQuantumNS (channelPower (quantumErasureChannel d p hp0.le hp1.le) n) M =
        epsClassicalNS (classicalPower (classicalErasureChannel (d * d) p hp0.le hp1.le) n) M ∧
      epsQuantumNSDiamond (channelPower (quantumErasureChannel d p hp0.le hp1.le) n) M =
        epsClassicalNSTV (classicalPower (classicalErasureChannel (d * d) p hp0.le hp1.le) n) M) :
    (∀ n M : ℕ, 1 ≤ n → 1 ≤ M →
      epsQuantumEA (channelPower (quantumErasureChannel d p hp0.le hp1.le) n) M =
        epsClassicalEA (classicalPower (classicalErasureChannel (d * d) p hp0.le hp1.le) n) M ∧
      epsQuantumNS (channelPower (quantumErasureChannel d p hp0.le hp1.le) n) M =
        epsClassicalNS (classicalPower (classicalErasureChannel (d * d) p hp0.le hp1.le) n) M) ∧
    erasureRcrit d p < erasureImax d p ∧
    0 < erasureGAtImax d p := by
  have ⟨hrcrit, hGpos⟩ := erasure_rcrit_lt_imax_and_G_pos hd hp0 hp1
  exact ⟨fun n M hn hM => ⟨(hequiv n M hn hM).1, (hequiv n M hn hM).2.2.1⟩, hrcrit, hGpos⟩

/-! ### Theorem 2: Infinite EA-vs-NS Endpoint Separation -/

/-- Exact classical NS simulation for four-symbol erasure and `w5Channel`, with outward-rounded
    numerical evaluations of the corresponding EA exponent bounds in the manuscript. -/
theorem theorem2_endpoint_converse :
    Real.logb 2 (45 * Real.sqrt 6 / 4) ≤ 4.7844 ∧
    (∀ n : ℕ,
      epsClassicalNS (classicalPower (classicalErasureChannel 4 (2 / 3) (by norm_num) (by norm_num)) n)
        (2 ^ n) = 0) ∧
    lowerExpClassicalNS (classicalErasureChannel 4 (2 / 3) (by norm_num) (by norm_num))
      (Real.logb 2 2) = ⊤ ∧
    classicalK w5Channel = 2 ∧
    classicalImax w5Channel = 1 ∧
    (9 / 10 : ℝ) * Real.logb 2 (5 / 3) + (1 / 10 : ℝ) * Real.logb 2 5 < 1 ∧
    Real.logb 2 (3200 * Real.sqrt 5 / 9) ≤ 9.6349 ∧
    (∀ n : ℕ, epsClassicalNS (classicalPower w5Channel n) (2 ^ n) = 0) ∧
    lowerExpClassicalNS w5Channel 1 = ⊤ := by
  have hK_erasure : classicalK (classicalErasureChannel 4 (2 / 3) (by norm_num) (by norm_num)) = (2 : ℕ) := by
    unfold classicalK classicalErasureChannel
    simp only [Fintype.sum_option]
    have hnone : sSup {r : ℝ | ∃ _x : Fin 4, r = (2 / 3 : ℝ)} = 2 / 3 := by
      apply le_antisymm
      · exact Real.sSup_le (fun r hr => by rcases hr with ⟨_, rfl⟩; exact le_refl _) (by norm_num)
      · exact le_csSup ⟨2 / 3, fun r hr => by rcases hr with ⟨_, rfl⟩; exact le_refl _⟩ ⟨0, rfl⟩
    have hsome : ∀ a : Fin 4, sSup {r : ℝ | ∃ x : Fin 4, r = if a = x then 1 - (2 / 3 : ℝ) else 0} = 1 / 3 := by
      intro a
      apply le_antisymm
      · exact Real.sSup_le (fun r hr => by rcases hr with ⟨x, rfl⟩; split_ifs <;> norm_num) (by norm_num)
      · refine le_csSup ⟨1 / 3, fun r hr => by rcases hr with ⟨x, rfl⟩; split_ifs <;> norm_num⟩ ?_
        exact ⟨a, by simp; norm_num⟩
    rw [hnone]
    have hsum : ∑ a : Fin 4, sSup {r : ℝ | ∃ x : Fin 4, r = if a = x then 1 - (2 / 3 : ℝ) else 0} = 4 * (1 / 3 : ℝ) := by
      simp [hsome]
    rw [hsum]; norm_num
  have hNS := classical_ns_exact_at_imax
    (classicalErasureChannel 4 (2 / 3) (by norm_num) (by norm_num)) 2 (by norm_num) hK_erasure
  have ⟨hK5, hI5, hI5lt⟩ := w5_imax_and_mi
  have hNS5 := classical_ns_exact_at_imax w5Channel 2 (by norm_num) hK5
  exact ⟨erasure_two_thirds_ea_bound, hNS.1, by simpa using hNS.2, hK5, hI5, hI5lt,
    by convert w5_ea_bound using 2; ring, hNS5.1,
    by simpa only [Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using hNS5.2⟩

/-! ### Theorem 3: Exact SR Endpoint Exponent of Classical Erasure Channels -/

/-- Cylinder congruence, greedy expansion, and scalar comparisons for the erasure tree proof. -/
theorem theorem3_sr_exact_tree :
    (∀ N : ℕ, 2 ≤ N → ∀ L : ℕ, (hL : 1 ≤ L) → ∀ D : ℕ, D ≤ N ^ L - N → (N - 1) ∣ D →
      ∃ a : Fin L → ℕ, a ⟨0, by omega⟩ = 0 ∧
        (∑ t : Fin L, a t * (N ^ t.1 - 1)) = D ∧
        (∑ t : Fin L, a t * N ^ t.1) ≤ N ^ L) ∧
    (∀ K : ℕ, 2 ≤ K →
      (K : ℝ) / ((K : ℝ) ^ 3 + 1) < 1 / ((K : ℝ) ^ 2)) ∧
    (∀ N n : ℕ, 2 ≤ N → ∀ L : Finset (ErasureWord N n),
      (∀ x, ∃! l : L, IsCompatible x l.val) → L.card ≡ 1 [MOD (N - 1)]) ∧
    (Real.logb 2 ((4 : ℝ) / ((2 / 3 : ℝ) * 2) * Real.sqrt (2 * 4 + 2 - 4)) =
      (1 / 2 : ℝ) * Real.logb 2 54 ∧
     (1 / 6 : ℝ) < (1 / 2 : ℝ) * Real.logb 2 54 ∧
     (1 / 2 : ℝ) * Real.logb 2 54 < 4.7844) ∧
    (∀ N K : ℕ, 3 ≤ N → 2 ≤ K → K < N →
      let p : ℝ := ((N : ℝ) - (K : ℝ)) / ((N : ℝ) - 1)
      let q2 : ℝ := (1 - p) * (N : ℝ) / (K : ℝ)
      let q3 : ℝ := (1 - p) * (N : ℝ) ^ 2 / ((1 - p) * (N : ℝ) ^ 2 + p)
      (1 / 2) * (q2 * Real.logb 2 (N : ℝ) - Real.logb 2 (K : ℝ)) <
        binKL q3 q2 + (1 / 2) * Real.logb 2 (((K : ℝ) * (N : ℝ) + (K : ℝ) - (N : ℝ)) / ((K : ℝ) ^ 2))) := by
  exact ⟨fun N hN => greedy_base_expansion hN,
         fun K hK => k_sq_eq_n_positivity hK,
         fun N n hN L hcov => cylinder_partition_card_modEq hN L hcov,
         qubit_erasure_three_way_numbers,
         fun N K hN hK2 hKN => monotone_pairing_strict_jump_above_G hN hK2 hKN⟩

/-! ### Theorem 4: Rank-1 QC Measurement Channels -/

/-- Trine and SIC scalar bounds, SIC linear independence, and a finite matrix witness for
    the three-message qubit SIC protocol. -/
theorem theorem4_rank1_qc :
    ((1 + (2 - 1 : ℝ) * Real.sqrt (1 - (1 / 4 : ℝ))) / 2 = (2 + Real.sqrt 3) / 4 ∧
     (1 + (2 - 1 : ℝ) * Real.sqrt (1 - (1 / 3 : ℝ))) / 2 = 1 / 2 + 1 / Real.sqrt 6) ∧
    Real.logb 2 (2 * Real.sqrt 6) ≤ 2.2925 ∧
    Real.logb 2 (3 * Real.sqrt 2) ≤ 2.0850 ∧
    (∀ d : ℕ, 1 ≤ d →
      (∑ _k : Fin (d * d), Real.sqrt (1 / (d : ℝ))) / ((d : ℝ) * (1 / ((d : ℝ) + 1))) =
        ((d : ℝ) + 1) * Real.sqrt (d : ℝ)) ∧
    ((∑ k : Fin 4, ((1 / 2 : ℝ) : ℂ) • qubitSICProj k) = 1) ∧
    (∀ α : Fin 4 → ℂ, (∑ k : Fin 4, α k • qubitSICProj k) = 0 → ∀ k, α k = 0) ∧
    (∃ (Λ : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ) (F : Fin 3 → Fin 4 → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ m, (Λ m).IsHermitian ∧ Λ m * Λ m = Λ m) ∧
      (∑ m : Fin 3, Λ m = 1) ∧
      (∀ m k, (F m k).PosSemidef) ∧
      (∀ m, ∑ k : Fin 4, F m k = 1) ∧
      (∀ k : Fin 4,
        (∑ m : Fin 3,
          Matrix.of fun (a₁ a₂ : Fin 2) =>
            (1 / 2 : ℂ) * ∑ b₁ : Fin 2, ∑ b₂ : Fin 2,
              Λ m ⟨a₁.1 * 2 + b₁.1, by omega⟩ ⟨a₂.1 * 2 + b₂.1, by omega⟩ *
              (F m k) b₂ b₁)
        = ((1 / 2 : ℝ) : ℂ) • qubitSICProj k)) := by
  exact ⟨⟨trine_sr_attainment, qubit_sic_sr_attainment⟩,
         trine_exponent_bound,
         qubit_sic_exponent_bound,
         fun d hd => d_sic_ratio_formula d hd,
         qubit_sic_completeness,
         qubit_sic_proj_linear_indep,
         qubit_sic_exact_1ebit_m3⟩

/-! ### Theorem 5: Werner--Holevo Channels: M-Port Scaling -/

/-- Hamiltonian-cycle measurement completeness and the scalar edge, Casimir, and
    partition estimates used for Werner–Holevo channels. -/
theorem theorem5_werner_holevo {d : ℕ} (hd : 3 ≤ d) :
    (∀ v : Equiv.Perm (Fin d),
      (∑ r : Fin d, ∑ s : Fin 2, ketBra (hamCycleVec (by omega : 0 < d) v r s)) =
        ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin (d * 2)) (Fin (d * 2)) ℂ)) ∧
    ((d : ℝ) / ((Nat.choose d 2 : ℝ)) = 2 / ((d : ℝ) - 1)) ∧
    (∀ M : ℝ, M ≠ 0 →
      M * (1 / (d : ℝ) ^ 2) * (1 / 4) * ((d : ℝ) ^ 3 / (2 * ((d : ℝ) - 1) ^ 3 * M ^ 3)) *
        (((d : ℝ) ^ 2 - 1) * M) =
      (d : ℝ) * ((d : ℝ) + 1) / (8 * ((d : ℝ) - 1) ^ 2 * M)) ∧
    (∀ (M : ℕ) (μ : Fin d → ℕ),
      (∀ i j : Fin d, i ≤ j → μ j ≤ μ i) →
      (∑ i : Fin d, μ i = M + 1) →
      ((∀ i : Fin d, (i.1 = 0 ∨ μ i < μ ⟨i.1 - 1, by omega⟩) → 2 * (μ i - i.1) ≤ M + 1) ↔
        μ ⟨0, by omega⟩ ≤ (M + 1) / 2)) ∧
    (4 * ((d : ℝ) - 1) / ((d : ℝ) ^ 2) < 1) := by
  have _Wd := wernerHolevoChannel d (by omega)
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hd1 : (d : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  exact ⟨fun v => hamCycle_povm_complete (by omega : 0 < d) v,
         hamCycle_edge_coverage_prob d hd,
         fun M hM => pgm_casimir_leading_coeff hd0 hd1 hM,
         fun M μ hmono hsum => farkas_kerov_threshold_iff (by omega : 2 ≤ d) μ hmono hsum,
         fk_base_lt_one hd⟩

/-! ### Proposition 2: Multi-Copy Werner--Holevo Channels -/

/-- Calibration of the Chernoff parameter and the resulting scalar error bound. -/
theorem proposition2_multicopy_wd {d : ℕ} (hd : 3 ≤ d) {n : ℕ} (hn : 1 ≤ n)
    {M : ℝ} (hM : 0 < M)
    (hmu : 6 * (n : ℝ) * Real.log (d : ℝ) < M / ((2 * (d : ℝ) / ((d : ℝ) - 1)) ^ n)) :
    let _Wn := channelPower (wernerHolevoChannel d (by omega)) n
    let K : ℝ := 2 * (d : ℝ) / ((d : ℝ) - 1)
    let μ : ℝ := M / (K ^ n)
    let δ : ℝ := Real.sqrt (6 * (n : ℝ) * Real.log (d : ℝ) / μ)
    (0 < δ ∧ δ < 1 ∧
     ((d : ℝ) ^ (2 * n)) * Real.exp (-(δ ^ 2) * μ / 3) = 1 ∧
     Real.sqrt (δ / (1 + δ)) ≤
       (6 * (n : ℝ) * Real.log (d : ℝ)) ^ (1 / 4 : ℝ) * (K ^ n / M) ^ (1 / 4 : ℝ)) := by
  have hKpos : 0 < 2 * (d : ℝ) / ((d : ℝ) - 1) := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    exact div_pos (by linarith) (by linarith)
  exact matrix_chernoff_calibration hd hn hM hKpos hmu

/-! ### Theorem 6: Pure-Exponential M-Port Decay for Non-Covariant Amplitude Damping -/

/-- Amplitude-damping parameter bounds and consequences of supplied CP-order decay and
    a CP-order-to-distance comparison. -/
theorem theorem6_amp_damp {γ q : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hq0 : 0 < q) (hq1 : q < 1 / 2)
    {M0 : ℕ} {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (Msim : ℕ → QuantumChannel 2 2)
    (pM : ℕ → ℝ)
    (hpM_nonneg : ∀ M, 1 ≤ M → 0 ≤ pM M)
    (hcp : ∀ M, 1 ≤ M → cpGe (Msim M) (ampDampChannel γ hγ0.le hγ1.le) (pM M))
    (hasymp : ∀ M, M0 ≤ M → 1 - pM M ≤ C * Real.exp (-c * (M : ℝ)))
    (hcp_dist : ∀ (M : ℕ) (α : ℝ), 0 ≤ α → α ≤ 1 →
      cpGe (Msim M) (ampDampChannel γ hγ0.le hγ1.le) (1 - α) →
      channelPurifiedDist (ampDampChannel γ hγ0.le hγ1.le) (Msim M) ≤ Real.sqrt α ∧
      halfDiamondDist (ampDampChannel γ hγ0.le hγ1.le) (Msim M) ≤ α) :
    (0 < Real.sqrt (1 - γ) / (1 + Real.sqrt (1 - γ)) ∧
     Real.sqrt (1 - γ) / (1 + Real.sqrt (1 - γ)) < 1 / 2) ∧
    (q < q / (q + (1 - γ) * (1 - q))) ∧
    (∃ C' : ℝ, 0 < C' ∧ ∀ M : ℕ, 1 ≤ M →
      1 - pM M ≤ C' * Real.exp (-c * (M : ℝ)) ∧
      (C' * Real.exp (-c * (M : ℝ)) ≤ 1 →
        channelPurifiedDist (ampDampChannel γ hγ0.le hγ1.le) (Msim M) ≤
          Real.sqrt C' * Real.exp (-(1 / 2) * c * (M : ℝ)) ∧
        halfDiamondDist (ampDampChannel γ hγ0.le hγ1.le) (Msim M) ≤
          C' * Real.exp (-c * (M : ℝ)))) := by
  have hqstar := q_star_mem_Ioo hγ0 hγ1
  have hw := w_crit_gt_q hγ0 hγ1 hq0 hq1
  obtain ⟨hC'pos, hbound⟩ := ad_finite_M_absorption hc hC pM hpM_nonneg hasymp
  refine ⟨hqstar, hw, max C (Real.exp (c * (M0 : ℝ))), hC'pos, fun M hM => ⟨hbound M hM, fun hle1 => ?_⟩⟩
  let C' := max C (Real.exp (c * (M0 : ℝ)))
  let α := C' * Real.exp (-c * (M : ℝ))
  have hα0 : 0 ≤ α := mul_nonneg hC'pos.le (Real.exp_pos _).le
  have hcp' : cpGe (Msim M) (ampDampChannel γ hγ0.le hγ1.le) (1 - α) := by
    have h1 : 1 - α ≤ pM M := by linarith [hbound M hM]
    have hchoi_psd : (choiMat (ampDampChannel γ hγ0.le hγ1.le)).PosSemidef :=
      choiMat_posSemidef (by norm_num) _
    unfold cpGe at hcp ⊢
    have hdiff : choiMat (Msim M) - ((1 - α : ℝ) : ℂ) • choiMat (ampDampChannel γ hγ0.le hγ1.le) =
        (choiMat (Msim M) - ((pM M : ℝ) : ℂ) • choiMat (ampDampChannel γ hγ0.le hγ1.le)) +
        (((pM M - (1 - α) : ℝ) : ℂ) • choiMat (ampDampChannel γ hγ0.le hγ1.le)) := by
      ext i j; simp [Complex.ofReal_sub]; ring
    rw [hdiff]
    exact (hcp M hM).add (hchoi_psd.smul (Complex.zero_le_real.mpr (by linarith)))
  have ⟨hP, hD⟩ := hcp_dist M α hα0 hle1 hcp'
  refine ⟨?_, hD⟩
  have hsqrt : Real.sqrt α = Real.sqrt C' * Real.exp (-(1 / 2) * c * (M : ℝ)) := by
    dsimp only [α]
    rw [Real.sqrt_mul hC'pos.le, ← Real.exp_half]
    congr 2; ring
  rwa [hsqrt] at hP

end InfoTheory.PaperProofs.QuantumChannelSimulationExponents

/-! ### Mandatory Standard-Axiom Guard -/

run_cmd do
  for result in #[
      ``InfoTheory.PaperProofs.QuantumChannelSimulationExponents.theorem1_weyl_flagged,
      ``InfoTheory.PaperProofs.QuantumChannelSimulationExponents.proposition1_erasure_equiv,
      ``InfoTheory.PaperProofs.QuantumChannelSimulationExponents.theorem2_endpoint_converse,
      ``InfoTheory.PaperProofs.QuantumChannelSimulationExponents.theorem3_sr_exact_tree,
      ``InfoTheory.PaperProofs.QuantumChannelSimulationExponents.theorem4_rank1_qc,
      ``InfoTheory.PaperProofs.QuantumChannelSimulationExponents.theorem5_werner_holevo,
      ``InfoTheory.PaperProofs.QuantumChannelSimulationExponents.proposition2_multicopy_wd,
      ``InfoTheory.PaperProofs.QuantumChannelSimulationExponents.theorem6_amp_damp,
      ``InfoTheory.PaperProofs.QuantumChannelSimulationExponents.WeylFlagged.weyl_flagged_interior_collapse,
      ``InfoTheory.PaperProofs.QuantumChannelSimulationExponents.WeylFlagged.superexp_of_rejection_sampling,
      ``InfoTheory.PaperProofs.QuantumChannelSimulationExponents.WeylFlagged.erasure_rcrit_lt_imax_and_G_pos,
      ``InfoTheory.PaperProofs.QuantumChannelSimulationExponents.EndpointConverse.hitting_set_core_bound,
      ``InfoTheory.PaperProofs.QuantumChannelSimulationExponents.EndpointConverse.non_helly_clique_core_bound,
      ``InfoTheory.PaperProofs.QuantumChannelSimulationExponents.EndpointConverse.classical_ns_exact_at_imax,
      ``InfoTheory.PaperProofs.QuantumChannelSimulationExponents.ErasureTree.mod_N_sub_one_obstruction,
      ``InfoTheory.PaperProofs.QuantumChannelSimulationExponents.ErasureTree.cylinder_partition_card_modEq,
      ``InfoTheory.PaperProofs.QuantumChannelSimulationExponents.ErasureTree.sr_erasure_moment_deficit,
      ``InfoTheory.PaperProofs.QuantumChannelSimulationExponents.ErasureTree.sr_no_exact_erasure_at_budget,
      ``InfoTheory.PaperProofs.QuantumChannelSimulationExponents.ErasureTree.eps_sr_erasure_at_budget,
      ``InfoTheory.PaperProofs.QuantumChannelSimulationExponents.ErasureTree.sr_erasure_upper_exponent,
      ``InfoTheory.PaperProofs.QuantumChannelSimulationExponents.ErasureTree.sr_erasure_converse_step,
      ``InfoTheory.PaperProofs.QuantumChannelSimulationExponents.ErasureTree.greedy_base_expansion,
      ``InfoTheory.PaperProofs.QuantumChannelSimulationExponents.ErasureTree.monotone_pairing_strict_jump_above_G,
      ``InfoTheory.PaperProofs.QuantumChannelSimulationExponents.Rank1QC.hs_five_line_converse,
      ``InfoTheory.PaperProofs.QuantumChannelSimulationExponents.Rank1QC.qubit_sic_exact_1ebit_m3,
      ``InfoTheory.PaperProofs.QuantumChannelSimulationExponents.WernerHolevo.hamCycle_povm_complete,
      ``InfoTheory.PaperProofs.QuantumChannelSimulationExponents.WernerHolevo.pgm_casimir_leading_coeff,
      ``InfoTheory.PaperProofs.QuantumChannelSimulationExponents.WernerHolevo.farkas_kerov_threshold_iff,
      ``InfoTheory.PaperProofs.QuantumChannelSimulationExponents.MultiCopyWH.pairwise_antisym_trace,
      ``InfoTheory.PaperProofs.QuantumChannelSimulationExponents.MultiCopyWH.pi_sym_product_obstruction,
      ``InfoTheory.PaperProofs.QuantumChannelSimulationExponents.MultiCopyWH.matrix_chernoff_calibration,
      ``InfoTheory.PaperProofs.QuantumChannelSimulationExponents.AmplitudeDamping.eq_j10_conservation,
      ``InfoTheory.PaperProofs.QuantumChannelSimulationExponents.AmplitudeDamping.binomial_ratio_geometric_bound,
      ``InfoTheory.PaperProofs.QuantumChannelSimulationExponents.AmplitudeDamping.ad_finite_M_absorption] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
