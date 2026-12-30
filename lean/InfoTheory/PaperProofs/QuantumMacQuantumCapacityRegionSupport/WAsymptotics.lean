import InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegionSupport.WMarginals

/-! # Exact W-state asymptotics directly from the two output matrices -/
noncomputable section
open Matrix Finset Filter Topology Set
open scoped Matrix ComplexOrder MatrixOrder
namespace InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel.Spectral

def Growth (g : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, |g ε - a*ε^2*log2 (1/ε)| ≤ K * ε^2

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

lemma flat_growth (A : ℝ → Matrix I J ℂ) (D X N : Matrix I J ℂ)
    (d : ℕ) (_hd : 0 < d) (c : ℝ) (hc : 0 < c) (hcd : c*d = 1)
    (ht : Tangent c D X) (he : ∀ t, 0 < t → t < 1 → A t = amplitude D X N t)
    (htr : ∀ t, 0 < t → t < 1 → (A t * (A t)ᴴ).trace = 1) :
    Growth (fun ε => entropy (A (Real.sqrt ε) * (A (Real.sqrt ε))ᴴ) + log2 c)
      (2 * energy (leading c D X N)) := by
  let B := fun t : ℝ => if |t| ≤ 1 then amplitude D X N t else
      D + t • X + (t^2) • (N-D) + (t^3) • ((-(1+Real.sqrt (1-t^2))⁻¹) • X)
  have hab (t : ℝ) (h : 0 < t) (h' : t < 1) : B t = A t := by
    simp [B,abs_of_pos h,h'.le,he t h h']
  have hb : ∀ t, 0 < t → t < 1 → (B t * (B t)ᴴ).trace = 1 := by
    intro t h h'
    rw [hab t h h',htr t h h']
  obtain ⟨K,hK,hk⟩ := entropy_expansion c d hc hcd (amplitude_expansion D X N) ht hb
  refine ⟨K,hK,?_⟩
  filter_upwards [hk,Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with ε hh hε
  rw [← hab _ (Real.sqrt_pos.mpr hε.1) (sqrt_lt_one hε.2)]
  convert hh using 2
  unfold B
  ring

variable {n : ℕ}

theorem block_growth (hn : 0 < n) : Growth (f n) (2 + 2/(n:ℝ)) := by
  let c := ((2:ℝ)^n)⁻¹
  have hc : 0 < c := by unfold c; positivity
  have hcd : c*((2^n : ℕ):ℝ) = 1 := by unfold c; push_cast; field_simp
  have h := w_blocks n
  obtain ⟨K,hK,hb⟩ := flat_growth (Bamp n) _ _ _ (2^n) (by positivity) c hc hcd
    h.receiver_tangent (Bamp_form n) (Bamp_trace hn)
  obtain ⟨L,hL,he⟩ := flat_growth (Eamp n) _ _ _ (2^n) (by positivity) c hc hcd
    h.environment_tangent (Eamp_form n) (Eamp_trace hn)
  have hdiff := h.energy_difference
  rw [coefficient hn] at hdiff
  refine ⟨K+L,by positivity,?_⟩
  filter_upwards [hb,he] with ε h1 h2
  rw [f_eq,show 2+2/(n:ℝ) = 2*(1+1/(n:ℝ)) by ring,← hdiff]
  simp only [c] at h1 h2
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2]

def marginalSum (n : ℕ) (ε : ℝ) :=
  let ρ := reduced (wState n (Real.sqrt ε))
  ∑ t : Fin n, (matrixTriple letter (slot t ρ) (slot t ρ)).1

set_option maxHeartbeats 600000 in
theorem marginal_growth (hn : 0 < n) : Growth (marginalSum n) (4/(n:ℝ)) := by
  obtain ⟨K,hK,hk⟩ := block_growth (by decide : 0 < 1)
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have ht : Tendsto (fun ε : ℝ => ε / (n:ℝ)) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using
      (tendsto_nhdsWithin_of_tendsto_nhds
        (continuous_id.continuousAt.div_const (n:ℝ)) : Tendsto (fun ε : ℝ => ε / n)
          (𝓝[>] 0) (𝓝 (0 / (n:ℝ)))),by
      filter_upwards [self_mem_nhdsWithin] with ε hε using div_pos hε hn'⟩
  refine ⟨(K+4*|log2 n|)/n,by positivity,?_⟩
  filter_upwards [ht.eventually hk, Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1),
    ht.eventually (Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1))] with ε h1 h2 h3
  have he : marginalSum n ε = n * f 1 (ε/n) := by
    unfold marginalSum
    dsimp only
    simp_rw [fun t => w_marginal (n := n) t h2.1 h2.2]
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← oneCut_eq h3.1 h3.2]
    rfl
  have hh : log2 (1 / (ε/n)) = log2 (1/ε) + log2 n := by
    unfold log2
    rw [show (1:ℝ) / (ε/n) = (1/ε)*n by field_simp [h2.1.ne'],
      Real.log_mul (by exact div_ne_zero one_ne_zero h2.1.ne') hn'.ne']
    ring
  rw [hh,show (2+2/((1:ℕ):ℝ)) = 4 by norm_num] at h1
  rw [he]
  have hid : n*f 1 (ε/n) - (4/n)*ε^2*log2 (1/ε) =
      (n:ℝ)*(f 1 (ε/n) - 4*(ε/n)^2*(log2 (1/ε)+log2 n)) + 4/n*ε^2*log2 n := by
    field_simp; ring
  rw [hid]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_pos hn',abs_mul,abs_of_nonneg (by positivity : 0 ≤ 4/(n:ℝ)*ε^2)]
  refine (add_le_add_left (mul_le_mul_of_nonneg_left h1 hn'.le) _).trans ?_
  exact le_of_eq (by field_simp)

lemma Growth.limit {g : ℝ → ℝ} {a : ℝ} (h : Growth g a) :
    Tendsto (fun ε => g ε / (ε^2*log2 (1/ε))) (𝓝[>] 0) (𝓝 a) := by
  obtain ⟨K,_,hk⟩ := h
  have hlog : Tendsto (fun ε : ℝ => log2 (1/ε)) (𝓝[>] 0) atTop := by
    have hi : Tendsto (fun ε : ℝ => (1:ℝ)/ε) (𝓝[>] 0) atTop := by
      simpa [one_div] using tendsto_inv_nhdsGT_zero
    exact Filter.Tendsto.atTop_div_const (Real.log_pos (by norm_num : (1:ℝ)<2))
      (Real.tendsto_log_atTop.comp hi)
  have hz : Tendsto (fun ε : ℝ => K / log2 (1/ε)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  filter_upwards [self_mem_nhdsWithin,hk,hlog.eventually (eventually_gt_atTop 0),
    hz.eventually (Iio_mem_nhds hδ)] with ε hε hh hl hd
  change 0 < ε at hε
  rw [Real.dist_eq,show g ε / (ε^2 * log2 (1/ε)) - a =
    (g ε - a*ε^2*log2 (1/ε)) / (ε^2*log2 (1/ε)) by field_simp,abs_div,
    abs_of_pos (by positivity : 0 < ε^2*log2 (1/ε))]
  refine (div_le_div_of_nonneg_right hh (by positivity : 0 ≤ ε^2 * log2 (1/ε))).trans_lt ?_
  field_simp
  simpa [mul_comm] using (div_lt_iff₀ hl).mp hd

theorem violation (hn : 2 ≤ n) :
    Growth (marginalSum n) (4/n) ∧ Growth (f n) (2+2/n) ∧
    (∀ᶠ ε : ℝ in 𝓝[>] 0, marginalSum n ε < f n ε) ∧
    Tendsto (fun ε => f n ε / marginalSum n ε) (𝓝[>] 0) (𝓝 (((n:ℝ)+1)/2)) := by
  have hn' : 0 < n := by omega
  have hnR : (0:ℝ) < n := Nat.cast_pos.mpr hn'
  have h1 := marginal_growth hn'
  have h2 := block_growth hn'
  have hp : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε^2*log2 (1/ε) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with ε h
    exact mul_pos (sq_pos_of_pos h.1) (div_pos
      (Real.log_pos ((one_lt_div h.1).mpr h.2)) (Real.log_pos (by norm_num)))
  refine ⟨h1,h2,?_,?_⟩
  · have hl : (4:ℝ)/n < 2+2/n := by
      have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
      field_simp; linarith
    obtain ⟨u,hu,hv⟩ := exists_between hl
    filter_upwards [hp,h1.limit.eventually (gt_mem_nhds hu),h2.limit.eventually (lt_mem_nhds hv)] with ε hε ha hb
    have hh := lt_trans ha hb
    exact (div_lt_div_iff_of_pos_right hε).mp hh
  · have hh := h2.limit.div h1.limit (by positivity)
    rw [show (2 + 2/(n:ℝ))/(4/n) = (n+1)/2 by field_simp; ring] at hh
    refine hh.congr' ?_
    filter_upwards [hp] with ε hε
    simp only [Pi.div_apply,div_div_div_cancel_right₀ hε.ne']

end InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel.Spectral
