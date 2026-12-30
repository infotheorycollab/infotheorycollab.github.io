import InfoTheory.PaperProofs.QaryDeletionLargeAlphabetSupport.Asymptotic

/-! The objects of the paper over the alphabet `Fin q`, and the links between their printed
definitions and the ones used in the proofs. -/
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
open MeasureTheory Real ProbabilityTheory Filter Asymptotics
open scoped ENNReal Topology unitInterval NNReal Nat
namespace InfoTheory.PaperProofs.QaryDeletion

/-! ### The channel -/

/-- The subsequence of `x` at the positions in `S`. -/
def keepAt {α : Type*} {n : ℕ} (x : Fin n → α) (S : Finset (Fin n)) : List α :=
  ((List.finRange n).filter (· ∈ S)).map x

/-- The number `p`, clamped to the unit interval. -/
def ret (p : ℝ) : I := Set.projIcc 0 1 zero_le_one p

theorem ret_val {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : (ret p : ℝ) = p := by
  unfold ret; rw [Set.projIcc_of_mem zero_le_one ⟨h0, h1⟩]

theorem copies_indicator {α : Type*} {n : ℕ} (x : Fin n → α) (S : Finset (Fin n)) :
    copies x (fun i => if i ∈ S then 1 else 0) = keepAt x S := by
  rw [copies_eq, keepAt]
  induction List.finRange n with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons, ih, List.filter_cons]
    by_cases h : i ∈ S <;> simp [h]

/-- The channel with Bernoulli counts is the deletion channel: each position survives independently
with probability `p`, and the output is the surviving subsequence. -/
theorem deletion_law {α : Type*} [DecidableEq α] {n : ℕ} (p : I) (x : Fin n → α) (y : List α) :
    pr (iid (bern p) n) (copies x) y = ∑ S : Finset (Fin n),
      if keepAt x S = y then (p:ℝ) ^ S.card * (1 - p) ^ (n - S.card) else 0 := by
  set μ := iid (bern p) n
  let g : Finset (Fin n) → Fin n → ℕ := fun S i => if i ∈ S then 1 else 0
  have hg : Function.Injective g := fun S T h => by
    ext i
    have := congrFun h i
    by_cases h1 : i ∈ S <;> by_cases h2 : i ∈ T <;> simp_all [g]
  have hm (S : Finset (Fin n)) : μ.real {g S} = (p:ℝ) ^ S.card * (1 - p) ^ (n - S.card) := by
    have : μ.real {g S} = ∏ i, (bern p).real {g S i} := by
      simp only [μ, iid, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
    rw [this]
    have e (i : Fin n) : (bern p).real {g S i} = if i ∈ S then (p:ℝ) else 1 - p := by
      rw [bern_real]; by_cases h : i ∈ S <;> simp [g, h]
    simp_rw [e]
    rw [Finset.prod_ite]
    simp only [Finset.prod_const, Finset.filter_mem_eq_inter, Finset.univ_inter]
    congr 2
    rw [Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hae : ∀ᵐ m ∂μ, m ∈ (Finset.univ.image g : Finset (Fin n → ℕ)) := by
    filter_upwards [iid_ae (n := n) (bern_ae p)] with m hm
    refine Finset.mem_image.mpr ⟨Finset.univ.filter fun i => m i = 1, Finset.mem_univ _, ?_⟩
    funext i
    rcases hm i with h | h <;> simp [g, h]
  have h1 : pr μ (copies x) y = μ.real (((Finset.univ.image g).filter fun m => copies x m = y :
      Finset (Fin n → ℕ)) : Set (Fin n → ℕ)) := by
    unfold pr
    refine measureReal_congr ?_
    filter_upwards [hae] with m hm
    show copies x m = y ↔ _
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨fun h => ⟨hm, h⟩, fun h => h.2⟩
  rw [h1, ← sum_measureReal_singleton, Finset.sum_filter, Finset.sum_image fun S _ T _ h => hg h]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [hm, show copies x (g S) = keepAt x S from copies_indicator x S]

/-- Capacity `C_q(d)` in bits per input letter, with deletion probability `d`. -/
def Cbits (q : ℕ) (d : ℝ) : ℝ := C (Fin q) (ret (1 - d)) / log 2

/-- The high-deletion limit `L(q) = lim_{d → 1⁻} C_q(d)/(1-d)` in bits. -/
def L (q : ℕ) : ℝ := limUnder (𝓝[<] (1:ℝ)) fun d => Cbits q d / (1 - d)

variable {q : ℕ}

theorem Cbits_tendsto (hq : 2 ≤ q) (d : ℝ) :
    Tendsto (fun n : ℕ => J (Fin q) (bern (ret (1 - d))) n / log 2 / n) atTop (𝓝 (Cbits q d)) := by
  haveI : NeZero q := ⟨by omega⟩
  refine ((tendsto_cap (α := Fin q) (bern_integrable (ret (1 - d)) _)).div_const (log 2)).congr
    fun n => ?_
  ring

theorem L_tendsto (hq : 2 ≤ q) :
    Tendsto (fun d => Cbits q d / (1 - d)) (𝓝[<] (1:ℝ)) (𝓝 (ell (Fin q) / log 2)) := by
  haveI : NeZero q := ⟨by omega⟩
  have hd : ∀ᶠ d : ℝ in 𝓝[<] 1, 0 < d ∧ d < 1 := by
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with d hd using hd
  have hv : ∀ᶠ d : ℝ in 𝓝[<] 1, (ret (1 - d) : ℝ) = 1 - d := by
    filter_upwards [hd] with d h using ret_val (by linarith [h.2]) (by linarith [h.1])
  have h0 : Tendsto (fun d : ℝ => 1 - d) (𝓝[<] 1) (𝓝 0) := by
    have : Tendsto (fun d : ℝ => 1 - d) (𝓝 1) (𝓝 (1 - 1)) := tendsto_const_nhds.sub tendsto_id
    rw [sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h := tendsto_ell (α := Fin q) (l := 𝓝[<] (1:ℝ)) (p := fun d => ret (1 - d))
    (by filter_upwards [hd, hv] with d h1 h2; rw [h2]; linarith [h1.2])
    (h0.congr' (by filter_upwards [hv] with d h2 using h2.symm))
  refine (h.div_const (log 2)).congr' ?_
  filter_upwards [hv] with d h2
  rw [h2, Cbits]; ring

theorem L_eq (hq : 2 ≤ q) : L q = ell (Fin q) / log 2 := (L_tendsto hq).limUnder_eq

theorem ell_eq (hq : 2 ≤ q) : ell (Fin q) = log 2 * L q := by
  rw [L_eq hq, mul_div_cancel₀ _ (log_pos one_lt_two).ne']

/-! ### Conditional entropy, letter masses, run sequences -/

/-- Conditional entropy `H(Y | N) = H(Y, N) - H(N)`. -/
def condEnt {Ω A B : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → A) (N : Ω → B) : ℝ :=
  ent μ (fun ω => (Y ω, N ω)) - ent μ N

theorem condEnt_counts [NeZero q] {n : ℕ} (r : ℝ≥0) (x : Fin n → Fin q) :
    condEnt (iid (poissonMeasure r) n) (copies x) (cnt x) =
      ent (iid (poissonMeasure r) n) (copies x) - ent (iid (poissonMeasure r) n) (cnt x) := by
  unfold condEnt
  congr 1
  have h := finEnt_copies (pois_integrable r) x
  have e : (fun m => (copies x m, cnt x m)) =
      fun m => (fun y : List (Fin q) => (y, fun a => y.count a)) (copies x m) := by
    funext m
    refine Prod.ext rfl ?_
    funext a
    exact cnt_copies x m a
  rw [e]
  exact ent_equiv h (fun y : List (Fin q) => (y, fun a => y.count a)) Prod.fst fun _ => rfl

/-- Length of a Poisson-copy output. -/
theorem HK_pois (r : ℝ≥0) (n : ℕ) :
    HK (poissonMeasure r) n = ent (poissonMeasure (n * r)) (fun k => k) := by
  have hlaw : (iid (poissonMeasure r) n).map (fun m => ∑ i, m i) = poissonMeasure (n * r) :=
    pois_total ..
  rw [← hlaw]
  exact ent_congr fun k => (pr_map (μ := iid (poissonMeasure r) n)
    (fun m : Fin n → ℕ => ∑ i, m i) (fun k => k) k).symm

/-- Letter weight of a sequence of further run letters after a run of `a`, the letters seen so far
being `S`: zero if two consecutive letters agree, otherwise a factor `w` for each returning letter
and `1/q` for each new one. -/
def seqWeight {α : Type*} [Fintype α] [DecidableEq α] (w : ℝ) : Finset α → α → List α → ℝ
  | _, _, [] => 1
  | S, a, b :: l => if b = a then 0 else lw w S b * seqWeight w (insert b S) b l

theorem seqWeight_sum {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] (w : ℝ) (k : ℕ)
    (S : Finset α) (a : α) (ha : a ∈ S) :
    ∑ y : Fin k → α, seqWeight w S a (List.ofFn y) = fwd (Fintype.card α) w k S.card := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := by positivity
  induction k generalizing S a with
  | zero => simp [seqWeight, fwd]
  | succ k ih =>
    rw [sum_cons]
    have e (b : α) : ∑ y : Fin k → α, seqWeight w S a (b :: List.ofFn y) =
        (if b = a then - (w * fwd (Fintype.card α) w k S.card) else 0) +
        ((if b ∈ S then w * fwd (Fintype.card α) w k S.card -
          (Fintype.card α : ℝ)⁻¹ * fwd (Fintype.card α) w k (S.card + 1) else 0) +
          (Fintype.card α : ℝ)⁻¹ * fwd (Fintype.card α) w k (S.card + 1)) := by
      simp only [seqWeight]
      by_cases h : b = a
      · subst h; simp [ha]
      · simp only [h, ite_false, ← Finset.mul_sum, ih (insert b S) b (Finset.mem_insert_self _ _), lw]
        by_cases hS : b ∈ S
        · simp [hS]
        · simp [hS, Finset.card_insert_of_notMem]
    simp_rw [e]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_mem]
    simp only [Finset.mem_univ, ite_true, Finset.univ_inter, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, fwd]
    field_simp
    ring

/-- `W_m` is the total letter weight of the sequences of `m` run letters without equal neighbours. -/
theorem Wm_sequences (hq : 2 ≤ q) (w : ℝ) (m : ℕ) :
    Wm q w (m + 1) = ∑ a : Fin q, ∑ y : Fin m → Fin q,
      (q:ℝ)⁻¹ * seqWeight w {a} a (List.ofFn y) := by
  haveI : NeZero q := ⟨by omega⟩
  have hc : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  simp only [← Finset.mul_sum, seqWeight_sum w m {_} _ (Finset.mem_singleton_self _),
    Finset.card_singleton, Fintype.card_fin]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Wm_eq q (by omega)]
  field_simp

/-! ### The large-alphabet limit -/

theorem log_nat_tendsto : Tendsto (fun q : ℕ => log (q:ℝ)) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- Loss below `ln q` in nats. -/
theorem loss_isBigO :
    (fun q : ℕ => log q - log 2 * L q - (log (log q) + 2 - log 2 +
      (-log (log q) + log 2 - 5 / 3) / log q)) =O[atTop]
      fun q : ℕ => log (log q) ^ 2 / log q ^ 2 := by
  refine IsBigO.of_bound 20000 ?_
  filter_upwards [log_nat_tendsto.eventually_ge_atTop 1024, eventually_ge_atTop 2] with q h1 h2
  haveI : NeZero q := ⟨by omega⟩
  have h := loss_expansion (α := Fin q) (by rwa [Fintype.card_fin])
  rw [Fintype.card_fin, ell_eq h2] at h
  rw [norm_eq_abs, norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ log (log (q:ℝ)) ^ 2 / log q ^ 2)]
  exact h

theorem loss_bits : Tendsto (fun q : ℕ => L q - (logb 2 q - logb 2 (log q) -
    (2 * logb 2 (exp 1) - 1))) atTop (𝓝 0) := by
  have hl2 := (log_pos one_lt_two).ne'
  have h1 : Tendsto (fun q : ℕ => log (log (q:ℝ)) / log q) atTop (𝓝 0) :=
    (isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp log_nat_tendsto
  have h2 : Tendsto (fun q : ℕ => (log 2 - 5 / 3) / log (q:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop log_nat_tendsto
  have h3 : Tendsto (fun q : ℕ => log (log (q:ℝ)) ^ 2 / log q ^ 2) atTop (𝓝 0) := by
    simpa [div_pow] using h1.pow 2
  have h4 := loss_isBigO.trans_tendsto h3
  have h5 := (((h4.sub h1).add h2).const_mul (-(log 2)⁻¹))
  simp only [sub_zero, add_zero, mul_zero] at h5
  refine h5.congr fun q => ?_
  simp only [logb, log_exp]
  field_simp
  ring

theorem stationary_slope {s : ℝ} (hs : s ≠ 0) : s * deriv rdef s = slope s := by
  rw [(rdef_deriv hs).deriv]; field_simp

end InfoTheory.PaperProofs.QaryDeletion
end
