import InfoTheory.PaperProofs.QaryDeletionLargeAlphabetSupport.Limit

/-! The Poisson-copy channel and the high-deletion limit. -/
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
open MeasureTheory Real ProbabilityTheory Filter
open scoped ENNReal Topology unitInterval NNReal Nat
namespace InfoTheory.PaperProofs.QaryDeletion

/-- `k f(k-1)` under a Poisson law. -/
theorem pois_shift (r : ℝ≥0) {f : ℕ → ℝ} (hf : Integrable f (poissonMeasure r)) :
    Integrable (fun k : ℕ => (k:ℝ) * f (k - 1)) (poissonMeasure r) ∧
    ∫ k : ℕ, (k:ℝ) * f (k - 1) ∂(poissonMeasure r) = r * ∫ k, f k ∂(poissonMeasure r) := by
  have e (g : ℕ → ℝ) (k : ℕ) : exp (-r) * r ^ (k+1) / (k+1)! * (((k+1:ℕ):ℝ) * g k) =
      r * (exp (-r) * r ^ k / k ! * g k) := by
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring
  have h1 : Integrable (fun k : ℕ => (k:ℝ) * f (k - 1)) (poissonMeasure r) := by
    rw [integrable_poissonMeasure_iff] at hf ⊢
    rw [← summable_nat_add_iff 1]
    refine (hf.mul_left (r:ℝ)).congr fun k => ?_
    rw [← e (fun k => ‖f k‖) k]
    simp only [Nat.add_sub_cancel, norm_mul, Real.norm_natCast]
  refine ⟨h1, ?_⟩
  have h2 := hasSum_integral_poissonMeasure h1
  have h3 := (hasSum_nat_add_iff' 1).mpr h2
  have h4 := (hasSum_integral_poissonMeasure hf).mul_left (r:ℝ)
  simp only [smul_eq_mul] at h3 h4
  have h5 := h3.unique (h4.congr_fun fun k => (e f k).symm ▸ by simp)
  simpa using h5

theorem pois_integrable (r : ℝ≥0) : Integrable (fun k : ℕ => (k:ℝ)) (poissonMeasure r) := by
  simpa using (pois_shift r (integrable_const (1:ℝ))).1

theorem pois_mean (r : ℝ≥0) : mean (poissonMeasure r) = r := by
  simpa [mean] using (pois_shift r (integrable_const (1:ℝ))).2

theorem pois_occ (r : ℝ≥0) : (occ (poissonMeasure r) : ℝ) = 1 - exp (-r) := by
  rw [occ_eq, poissonMeasure_real_singleton]; simp

/-- Two consecutive cells with the same letter form one cell. -/
theorem copies_double {α : Type*} {n : ℕ} (x : Fin n → α) (m : Fin (n * 2) → ℕ) :
    copies (fun k => x (finProdFinEquiv.symm k).1) m =
      copies x (fun i => m (finProdFinEquiv (i, 0)) + m (finProdFinEquiv (i, 1))) := by
  unfold copies
  rw [List.ofFn_mul, List.flatten_flatten, List.map_ofFn]
  congr 2
  ext1 i
  have h0 : (⟨i * 2 + (0:Fin 2), by omega⟩ : Fin (n*2)) = finProdFinEquiv (i, 0) := by
    ext; simp [finProdFinEquiv]; ring
  have h1 : (⟨i * 2 + (1:Fin 2), by omega⟩ : Fin (n*2)) = finProdFinEquiv (i, 1) := by
    ext; simp [finProdFinEquiv]; ring
  simp only [Function.comp, List.ofFn_succ, List.ofFn_zero, Fin.succ_zero_eq_one, h0, h1,
    Equiv.symm_apply_apply, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.replicate_append_replicate]

theorem pois_add (r : ℝ≥0) : ((poissonMeasure r).prod (poissonMeasure r)).map
    (fun p => p.1 + p.2) = poissonMeasure (r + r) :=
  poissonMeasure_conv_poissonMeasure r r

theorem iid_double (r : ℝ≥0) (n : ℕ) : (iid (poissonMeasure r) (n * 2)).map
    (fun m i => m (finProdFinEquiv (i, 0)) + m (finProdFinEquiv (i, 1))) =
      iid (poissonMeasure (r + r)) n := by
  have h1 : (iid (poissonMeasure r) (n * 2)).map (fun m => m ∘ finProdFinEquiv) =
      Measure.pi fun _ : Fin n × Fin 2 => poissonMeasure r := by
    have h := (measurePreserving_piCongrLeft (α := fun _ : Fin n × Fin 2 => ℕ)
      (fun _ => poissonMeasure r) finProdFinEquiv.symm).map_eq
    unfold iid
    rw [← h]
    congr 1
    ext m p
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  have h2 := Measure.infinitePi_map_curry (fun (_ : Fin n) (_ : Fin 2) => poissonMeasure r)
  simp only [Measure.infinitePi_eq_pi] at h2
  haveI hsf : ∀ i : Fin n, SigmaFinite ((Measure.pi fun _ : Fin 2 => poissonMeasure r).map
      (fun g => g 0 + g 1)) := fun _ => by
    haveI := map_prob (Measure.pi fun _ : Fin 2 => poissonMeasure r) (fun g => g 0 + g 1)
    infer_instance
  have h3 := Measure.pi_map_pi (μ := fun _ : Fin n => Measure.pi fun _ : Fin 2 => poissonMeasure r)
    (f := fun _ g => g 0 + g 1) (fun _ => (Measurable.of_discrete).aemeasurable)
  have h4 : (Measure.pi fun _ : Fin 2 => poissonMeasure r).map (fun g => g 0 + g 1) =
      poissonMeasure (r + r) := by
    rw [← pois_add, ← (measurePreserving_finTwoArrow (poissonMeasure r)).map_eq,
      Measure.map_map .of_discrete .of_discrete]
    rfl
  rw [h4, ← h2, ← h1, Measure.map_map .of_discrete .of_discrete,
    Measure.map_map .of_discrete .of_discrete] at h3
  exact h3

variable {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [DiscreteMeasurableSpace α]

theorem J_double (r : ℝ≥0) (n : ℕ) :
    J α (poissonMeasure (r + r)) n ≤ J α (poissonMeasure r) (n * 2) := by
  refine csSup_le (J_nonempty _) ?_
  rintro _ ⟨P, hP, rfl⟩
  have hl : ∀ (x : Fin n → α) c, pr (iid (poissonMeasure (r + r)) n) (copies x) c =
      pr (iid (poissonMeasure r) (n * 2)) (copies fun k => x (finProdFinEquiv.symm k).1) c := by
    intro x c
    rw [← iid_double, pr_map]
    congr 1
    ext1 m
    exact (copies_double x m).symm
  have h1 := info_law (P := P) (f := copies) (μ := iid (poissonMeasure (r + r)) n)
    (g := fun x => copies fun k => x (finProdFinEquiv.symm k).1)
    (μ₂ := iid (poissonMeasure r) (n * 2)) hl
  have h2 := info_input (P := P) (μ := iid (poissonMeasure r) (n * 2))
    (fun (x : Fin n → α) (k : Fin (n * 2)) => x (finProdFinEquiv.symm k).1) copies
  rw [h1, h2]
  exact info_le_J (pois_integrable r) _

theorem cap_double (r : ℝ≥0) : cap α (poissonMeasure (r + r)) ≤ 2 * cap α (poissonMeasure r) := by
  refine cap_le_of_J (pois_integrable _) (c := 2 * r + 1) (by positivity) fun n hn => ?_
  have h := (J_double (α := α) r n).trans (J_le_cap (pois_integrable r) (n * 2))
  have h2 := HK_le (pois_integrable r) (n * 2) (m := n * (2 * r + 1)) (by positivity) (by
    rw [pois_mean]; push_cast; nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
  push_cast at h
  linarith

theorem cap_occ {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hν : Integrable (fun k : ℕ => (k : ℝ)) ν) (h0 : 0 < (occ ν : ℝ)) :
    cap α ν ≤ C α (occ ν) := by
  refine le_of_tendsto_of_tendsto' (tendsto_cap hν) (tendsto_cap (bern_integrable (occ ν) _))
    fun n => div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  refine csSup_le (J_nonempty _) ?_
  rintro _ ⟨P, hP, rfl⟩
  exact (info_le_occ hν h0 P).trans (info_le_J (bern_integrable _ _) P)

theorem pois_occ_pos {r : ℝ≥0} (hr : 0 < r) : 0 < (occ (poissonMeasure r) : ℝ) := by
  rw [pois_occ, sub_pos, exp_lt_one_iff]
  simpa using hr

theorem pois_occ_lt {r : ℝ≥0} (hr : 0 < r) : (occ (poissonMeasure r) : ℝ) < r := by
  rw [pois_occ]
  have := add_one_lt_exp (x := -(r:ℝ)) (by simpa using hr.ne')
  linarith

theorem cap_pow (r : ℝ≥0) (k : ℕ) :
    cap α (poissonMeasure r) ≤ 2 ^ k * cap α (poissonMeasure (r / 2 ^ k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine ih.trans ?_
    have h := cap_double (α := α) (r / 2 ^ (k + 1))
    have e : r / 2 ^ (k + 1) + r / 2 ^ (k + 1) = r / 2 ^ k := by
      rw [pow_succ]; field_simp; ring
    rw [e] at h
    calc 2 ^ k * cap α (poissonMeasure (r / 2 ^ k)) ≤
        2 ^ k * (2 * cap α (poissonMeasure (r / 2 ^ (k + 1)))) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring

/-- A Poisson-copy channel of mean `r` has capacity at most `r ℓ`. -/
theorem pois_cap_le {r : ℝ≥0} (hr : 0 < r) : cap α (poissonMeasure r) ≤ r * ell α := by
  have hpos : ∀ k : ℕ, 0 < r / 2 ^ k := fun k => by positivity
  have ht : Tendsto (fun k : ℕ => ((r / 2 ^ k : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num)
      (by norm_num)).const_mul (r:ℝ)
    simp only [mul_zero] at this
    refine this.congr fun k => ?_
    push_cast
    rw [one_div, inv_pow]; rfl
  have h0 : Tendsto (fun k : ℕ => (occ (poissonMeasure (r / 2 ^ k)) : ℝ)) atTop (𝓝 0) :=
    squeeze_zero (fun k => (pois_occ_pos (hpos k)).le) (fun k => (pois_occ_lt (hpos k)).le) ht
  have h1 := (tendsto_ell (α := α) (.of_forall fun k : ℕ => pois_occ_pos (hpos k)) h0).const_mul
    (r:ℝ)
  refine ge_of_tendsto' h1 fun k => ?_
  have hu := pois_occ_pos (hpos k)
  have h2 := cap_occ (α := α) (pois_integrable (r / 2 ^ k)) hu
  have hq := div_nonneg (C_nonneg (α := α) (occ (poissonMeasure (r / 2 ^ k)))) hu.le
  calc cap α (poissonMeasure r) ≤ 2 ^ k * cap α (poissonMeasure (r / 2 ^ k)) := cap_pow r k
    _ ≤ 2 ^ k * C α (occ (poissonMeasure (r / 2 ^ k))) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (2 ^ k * (occ (poissonMeasure (r / 2 ^ k)) : ℝ)) *
        (C α (occ (poissonMeasure (r / 2 ^ k))) / occ (poissonMeasure (r / 2 ^ k))) := by
      field_simp
    _ ≤ r * _ := by
      refine mul_le_mul_of_nonneg_right ?_ hq
      have := (pois_occ_lt (hpos k)).le
      calc 2 ^ k * (occ (poissonMeasure (r / 2 ^ k)) : ℝ) ≤ 2 ^ k * ((r / 2 ^ k : ℝ≥0) : ℝ) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = r := by push_cast; field_simp

/-- `I(X;Y) - H(K) ≤ n λ ℓ` for the Poisson-copy channel. -/
theorem pois_upper {r : ℝ≥0} (hr : 0 < r) (n : ℕ) (P : Measure (Fin n → α))
    [IsProbabilityMeasure P] :
    info P (iid (poissonMeasure r) n) copies - HK (poissonMeasure r) n ≤ n * r * ell α := by
  have h1 := info_le_J (pois_integrable r) P
  have h2 := J_le_cap (α := α) (pois_integrable r) n
  have h3 := mul_le_mul_of_nonneg_left (pois_cap_le (α := α) hr) (Nat.cast_nonneg n)
  nlinarith

/-- Repetition deficit. -/
def rdef (x : ℝ) : ℝ := 1 - (1 - exp (-x)) / x

theorem pois_lower {r : ℝ≥0} (hr : 0 < r) (n : ℕ) (P : Measure (Fin n → α))
    [IsProbabilityMeasure P] :
    info P (iid (bern (occ (poissonMeasure r))) n) copies - n * r * hb (rdef r) ≤
      info P (iid (poissonMeasure r) n) copies := by
  have h := info_kept_le (pois_integrable r) (pois_occ_pos hr)
    (by rw [pois_mean]; exact pois_occ_lt hr) P
  rw [pois_mean, pois_occ] at h
  unfold rdef
  linarith

theorem pois_kept {r : ℝ≥0} (hr : 0 < r) (n : ℕ) (P : Measure (Fin n → α))
    [IsProbabilityMeasure P] :
    info P (iid (poissonMeasure r) n) copies ≤
      info P (iid (bern (occ (poissonMeasure r))) n) copies :=
  info_le_occ (pois_integrable r) (pois_occ_pos hr) P

end InfoTheory.PaperProofs.QaryDeletion
end
