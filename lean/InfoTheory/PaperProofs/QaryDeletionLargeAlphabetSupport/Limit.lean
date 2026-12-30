import InfoTheory.PaperProofs.QaryDeletionLargeAlphabetSupport.Kept

/-! Monotonicity of `C(p)/p` and the high-deletion limit. -/
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
open MeasureTheory Real ProbabilityTheory Filter
open scoped ENNReal Topology unitInterval
namespace InfoTheory.PaperProofs.QaryDeletion

/-- Remove a logarithmic error term by letting the block length grow. -/
theorem le_of_blocks {a b c : ℝ} (hc : 0 ≤ c)
    (h : ∀ n : ℕ, 0 < n → n * a ≤ n * b + log (exp 1 * (n * c + 1))) : a ≤ b := by
  have t1 : Tendsto (fun n : ℕ => (1 + log (c + 1)) / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have t2 : Tendsto (fun n : ℕ => log (n:ℝ) / (n:ℝ)) atTop (𝓝 0) := by
    have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using this
  have t3 := (tendsto_const_nhds (x := b)).add (t1.add t2)
  simp only [add_zero] at t3
  refine ge_of_tendsto t3 ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have h1 := h n hn
  have h2 : log (exp 1 * (n * c + 1)) ≤ 1 + (log n + log (c + 1)) := by
    have hp : 0 < (n:ℝ) * c + 1 := by positivity
    rw [log_mul (exp_pos _).ne' hp.ne', log_exp, ← log_mul hn0.ne' (by positivity)]
    have := log_le_log hp (show (n:ℝ) * c + 1 ≤ n * (c + 1) by nlinarith)
    linarith
  have h3 : a = n * a / n := by field_simp
  rw [h3, ← add_div, div_le_iff₀ hn0] 
  have h4 : (b + (1 + log (c + 1) + log n) / n) * n = n * b + (1 + log (c+1) + log n) := by
    field_simp
  linarith

variable {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
  {ν : Measure ℕ} [IsProbabilityMeasure ν]

theorem HK_le (hν : Integrable (fun k : ℕ => (k : ℝ)) ν) (n : ℕ) {m : ℝ} (hm : 0 < m)
    (h : n * mean ν ≤ m) : HK ν n ≤ log (exp 1 * (m + 1)) :=
  ent_nat_le (total_integrable hν n) hm ((total_mean hν n).trans_le h)

theorem J_le_cap (hν : Integrable (fun k : ℕ => (k : ℝ)) ν) (k : ℕ) :
    J α ν k ≤ k * cap α ν + HK ν k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h1 := J_le (α := α) hν 0
    have h2 := HK_nonneg (ν := ν) hν 0
    simp only [Nat.cast_zero, zero_mul] at h1 ⊢
    linarith
  · linarith [(block_sandwich (α := α) hν hk).1]

/-- Compare capacities through block bounds with logarithmic slack. -/
theorem cap_le_of_J (hν : Integrable (fun k : ℕ => (k : ℝ)) ν) {b c : ℝ} (hc : 0 ≤ c)
    (h : ∀ n : ℕ, 0 < n → J α ν n ≤ n * b + log (exp 1 * (n * c + 1))) : cap α ν ≤ b :=
  le_of_blocks hc fun n hn => (block_sandwich (α := α) hν hn).2.trans (h n hn)

theorem bern_cap_mul (a p : I) :
    cap α (bern (a * p)) ≤ a * cap α (bern p) := by
  have hν := bern_integrable p (fun k => (k:ℝ))
  have hκ := bern_integrable a (fun k => (k:ℝ))
  refine cap_le_of_J (bern_integrable _ _) (c := 1) zero_le_one fun n hn => ?_
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  refine (J_cascade a p n).trans ?_
  have hi := (total_integrable hκ n).mul_const (cap α (bern p))
  have h1 : ∀ᵐ v ∂(iid (bern a) n), J α (bern p) (∑ i, v i) ≤
      ((∑ i, v i : ℕ) : ℝ) * cap α (bern p) + log (exp 1 * (n * 1 + 1)) := by
    filter_upwards [iid_ae (n := n) (bern_ae a)] with v hv
    have hs : ∑ i, v i ≤ n := by
      have : ∑ i, v i ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ => by
        rcases hv i with h | h <;> simp [h]
      simpa using this
    have hs' : ((∑ i, v i : ℕ) : ℝ) ≤ n := by exact_mod_cast hs
    refine (J_le_cap hν _).trans (add_le_add_right (HK_le hν _ (by linarith) ?_) _)
    rw [bern_mean, mul_one]
    calc ((∑ i, v i : ℕ) : ℝ) * p ≤ ((∑ i, v i : ℕ) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left p.2.2 (Nat.cast_nonneg _)
      _ ≤ n := by linarith
  refine (integral_mono_ae (J_random_integrable (α := α) a p n)
    (hi.add (integrable_const _)) h1).trans (le_of_eq ?_)
  have h2 : Integrable (fun v : Fin n → ℕ => ((∑ i, v i : ℕ) : ℝ) * cap α (bern p)) (iid (bern a) n) := hi
  simp only [Pi.add_apply]
  rw [integral_add h2 (integrable_const _), integral_mul_const, total_mean hκ, bern_mean]
  simp [mul_assoc]

/-- Capacity in nats of the deletion channel with retention probability `p`. -/
def C (α : Type*) [Fintype α] [MeasurableSpace α] (p : I) : ℝ := cap α (bern p)

theorem C_nonneg (p : I) : 0 ≤ C α p := cap_nonneg (bern_integrable p _)

/-- `C(p)/p` is nondecreasing. -/
theorem C_ratio_mono {p r : I} (hp : 0 < (p:ℝ)) (h : p ≤ r) : C α p / p ≤ C α r / r := by
  have hr : 0 < (r:ℝ) := hp.trans_le h
  let a : I := ⟨p / r, div_nonneg hp.le hr.le, (div_le_one hr).mpr h⟩
  have e : a * r = p := Subtype.ext (by simp [a]; field_simp)
  have h1 := bern_cap_mul (α := α) a r
  rw [e] at h1
  have h2 : C α p ≤ p / r * C α r := h1
  rw [div_le_div_iff₀ hp hr]
  calc C α p * r ≤ p / r * C α r * r := mul_le_mul_of_nonneg_right h2 hr.le
    _ = C α r * p := by field_simp

/-- The high-deletion limit in nats. -/
def ell (α : Type*) [Fintype α] [MeasurableSpace α] : ℝ :=
  sInf ((fun p : I => C α p / p) '' {p | 0 < (p:ℝ) ∧ (p:ℝ) < 1})

theorem ell_bdd : BddBelow ((fun p : I => C α p / p) '' {p | 0 < (p:ℝ) ∧ (p:ℝ) < 1}) :=
  ⟨0, by rintro _ ⟨p, hp, rfl⟩; exact div_nonneg (C_nonneg p) hp.1.le⟩

theorem ell_nonneg : 0 ≤ ell α := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨p, hp, rfl⟩; exact div_nonneg (C_nonneg p) hp.1.le

theorem ell_le {p : I} (hp : 0 < (p:ℝ)) : ell α ≤ C α p / p := by
  let r : I := ⟨p / 2, by have := p.2.1; linarith, by have := p.2.2; linarith⟩
  have hr : (r:ℝ) = p / 2 := rfl
  have h1 : ell α ≤ C α r / r := by
    refine csInf_le ell_bdd (Set.mem_image_of_mem _ ⟨?_, ?_⟩)
    · rw [hr]; linarith
    · rw [hr]; have := p.2.2; linarith
  exact h1.trans (C_ratio_mono (by rw [hr]; linarith) (show (r:ℝ) ≤ p by rw [hr]; linarith))

/-- `C(p)/p → ℓ` as the retention probability tends to zero. -/
theorem tendsto_ell {ι : Type*} {l : Filter ι} {p : ι → I} (hp : ∀ᶠ i in l, 0 < (p i : ℝ))
    (h0 : Tendsto (fun i => (p i : ℝ)) l (𝓝 0)) :
    Tendsto (fun i => C α (p i) / p i) l (𝓝 (ell α)) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [hp] with i hi using ha.trans_le (ell_le hi)
  · have hne : ((fun p : I => C α p / p) '' {p | 0 < (p:ℝ) ∧ (p:ℝ) < 1}).Nonempty :=
      Set.Nonempty.image _ ⟨⟨1/2, by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
    obtain ⟨_, ⟨r, hr, rfl⟩, h⟩ := exists_lt_of_csInf_lt hne hb
    filter_upwards [hp, h0.eventually (gt_mem_nhds hr.1)] with i hi hi2
    exact (C_ratio_mono hi (le_of_lt hi2 : (p i : ℝ) ≤ r)).trans_lt h

end InfoTheory.PaperProofs.QaryDeletion
end
