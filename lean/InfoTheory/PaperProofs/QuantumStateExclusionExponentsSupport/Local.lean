module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Separable

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {J K X : Type} {A Z : Op J} {B W : Op K}

variable [Fintype J] [DecidableEq J] [Fintype X] {a : J → ℂ} {M : X → Op J} {μ : ℝ}
variable {n : ℕ}
variable {t : ℝ}
variable {σ : X → Op J} {R S T : ℝ}
variable {ρ : Option X → Op J} {p : Option X → ℝ}

def sepSet (X J : Type) [Fintype X] [DecidableEq J] (n : ℕ) :=
  {M : X → Op (Fin n → J) | M ∈ fullPOVM X (Fin n → J) ∧ ∀ x, sepEffect (M x)}

def sepError (ρ : X → Op J) (p : X → ℝ) (n : ℕ) :=
  sInf (exclusionCost (fun x => tensor n (ρ x)) p '' sepSet X J n)

theorem sep_simple [DecidableEq X] (x : X) :
    (fun i => if i = x then (1:Op (Fin n → J)) else 0) ∈ sepSet X J n := by
  refine ⟨full_simple x,fun i => ?_⟩
  dsimp only
  split
  · refine ⟨Unit,inferInstance,fun _ _ => 1,fun _ _ => PosSemidef.one,?_⟩
    rw [Fintype.sum_unique]
    exact tensor_one
  · refine ⟨Empty,inferInstance,fun _ _ => 0,?_⟩
    exact ⟨(fun x => nomatch x),by simp⟩

theorem sep_le_one (hρ : ∀ i, (ρ i).PosSemidef) (ht : ∀ i, (ρ i).trace = 1)
    (hp : ∀ i, p i ∈ Set.Ioc (0:ℝ) 1) (n : ℕ) :
    sepError ρ p n ≤ 1 := by
  classical
  have hl : BddBelow (exclusionCost (fun x => tensor n (ρ x)) p '' sepSet (Option X) J n) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨M,hM,rfl⟩
    exact sum_nonneg fun i _ => mul_nonneg (hp i).1.le (trace_pos (tensor_psd (hρ i)) (hM.1.1 i))
  refine (csInf_le hl (Set.mem_image_of_mem _ (sep_simple none))).trans ?_
  simpa [exclusionCost,apply_ite,mul_ite,trace_tensor,ht] using (hp none).2

theorem sep_floor (ha : star a ⬝ᵥ a = 1) (hσ : ∀ x, (σ x).PosDef)
    (hT : ∀ x, (σ x).trace = 1)
    (hμ : 0 < μ) (hle : ∀ i, (μ:ℂ) • anchored a σ i ≤ ρ i)
    (hp : ∀ i, 0 < p i) (hR : 0 < R) (hd : ∀ x, measured (σ x) a < R) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * (μ^n * exp (-n*R)) ≤ sepError ρ p n := by
  classical
  obtain ⟨j,_,hj⟩ := exists_min_image univ p univ_nonempty
  refine ⟨p j,hp j,?_⟩
  filter_upwards [sep_weak ha hσ hT hR hd] with n hn
  refine le_csInf ⟨_,Set.mem_image_of_mem _ (sep_simple none)⟩ ?_
  rintro _ ⟨M,hM,rfl⟩
  obtain ⟨hf,hh⟩ := full_anchor hM.1 (copies n a) (tensor n ∘ σ)
  have ht (i : Option X) : anchored (copies n a) (tensor n ∘ σ) i = tensor n (anchored a σ i) := by
    cases i
    · exact (tensor_ket _).symm
    · rfl
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((hn _ hf (fun x => hM.2 (some x))).trans_eq hh) (pow_nonneg hμ.le n)) (hp j).le).trans
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [ht]
  have h₀ : (anchored a σ i).PosSemidef := by
    cases i
    · exact ket_pos _
    · exact (hσ _).posSemidef
  have hρ : (ρ i).PosSemidef := ((h₀.smul (Complex.zero_le_real.mpr hμ.le)).nonneg.trans (hle i)).posSemidef
  exact (mul_le_mul_of_nonneg_left (tensor_domination h₀ hμ (hle i) n _ (hM.1.1 i)) (hp j).le).trans
    (mul_le_mul_of_nonneg_right (hj i (mem_univ _)) (trace_pos (tensor_psd hρ) (hM.1.1 i)))

theorem floor_ceiling {e : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hμ : 0 < μ)
    (h : ∀ᶠ n : ℕ in atTop, c * (μ^n * exp (-n*R)) ≤ e n) (hu : ∀ n, e n ≤ 1) :
    (∀ᶠ n in atTop, 0 < e n) ∧ IsBoundedUnder (· ≤ ·) atTop (rate e) ∧
    limsup (rate e) atTop ≤ R + log μ⁻¹ := by
  have hv : Tendsto (fun n : ℕ => R + log μ⁻¹ - log c / n) atTop (𝓝 (R + log μ⁻¹)) := by
    simpa using (tendsto_const_nhds (x := R + log μ⁻¹)).sub ((tendsto_const_nhds (x := log c)).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hb : ∀ᶠ n : ℕ in atTop, rate e n ≤ R + log μ⁻¹ - log c / n := by
    filter_upwards [h,eventually_gt_atTop 0] with n hn h₀
    have hh := log_le_log (by positivity) hn
    rw [log_mul hc.ne' (by positivity),log_mul (by positivity) (exp_pos _).ne',log_pow,log_exp] at hh
    rw [rate,log_inv]
    field_simp
    linarith
  have hz : ∀ᶠ n in atTop, 0 < e n := h.mono fun n hn => lt_of_lt_of_le (by positivity) hn
  have h₀ : ∀ᶠ n in atTop, 0 ≤ rate e n := hz.mono fun n hn =>
    div_nonneg (neg_nonneg.mpr (log_nonpos hn.le (hu n))) (by positivity)
  exact ⟨hz,hv.isBoundedUnder_le.mono_le hb,
    (limsup_le_limsup hb (isCoboundedUnder_le_of_eventually_le atTop h₀)
      hv.isBoundedUnder_le).trans_eq hv.limsup_eq⟩

/-- Every restriction of separable measurements, in particular any class
of adaptive local protocols with error e, obeys the same ceiling. -/
theorem separable_converse (ha : star a ⬝ᵥ a = 1) (hσ : ∀ x, (σ x).PosDef)
    (hT : ∀ x, (σ x).trace = 1)
    (hμ : 0 < μ) (hle : ∀ i, (μ:ℂ) • anchored a σ i ≤ ρ i)
    (hρ : ∀ i, (ρ i).PosSemidef) (ht : ∀ i, (ρ i).trace = 1)
    (hp : ∀ i, p i ∈ Set.Ioc (0:ℝ) 1)
    (hS : 0 ≤ S) (hd : ∀ x, measured (σ x) a ≤ S)
    {e : ℕ → ℝ} (h : ∀ n, sepError ρ p n ≤ e n) (hu : ∀ n, e n ≤ 1) :
    limsup (rate e) atTop ≤ limsup (rate (sepError ρ p)) atTop ∧
    limsup (rate (sepError ρ p)) atTop ≤ S + log μ⁻¹ := by
  have hh R (hr : S < R) : (∀ᶠ n in atTop, 0 < sepError ρ p n) ∧
      IsBoundedUnder (· ≤ ·) atTop (rate (sepError ρ p)) ∧
      limsup (rate (sepError ρ p)) atTop ≤ R + log μ⁻¹ := by
    obtain ⟨c,hc,hf⟩ := sep_floor ha hσ hT hμ hle (fun i => (hp i).1)
      (hS.trans_lt hr) (fun x => (hd x).trans_lt hr)
    exact floor_ceiling hc hμ hf (sep_le_one hρ ht hp)
  obtain ⟨hz,hb,_⟩ := hh _ (lt_add_one S)
  constructor
  · have h₀ : ∀ᶠ n in atTop, 0 ≤ rate e n := hz.mono fun n hn =>
      div_nonneg (neg_nonneg.mpr (log_nonpos (hn.le.trans (h n)) (hu n))) (by positivity)
    refine limsup_le_limsup ?_ (isCoboundedUnder_le_of_eventually_le atTop h₀) hb
    exact hz.mono fun n hn => div_le_div_of_nonneg_right
      (neg_le_neg (log_le_log hn (h n))) (Nat.cast_nonneg _)
  by_contra! he
  obtain ⟨b,hb,hh'⟩ := exists_between he
  have hu' := (hh (b-log μ⁻¹) (by linarith)).2.2
  linarith

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
