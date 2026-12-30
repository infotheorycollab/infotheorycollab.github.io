import InfoTheory.PaperProofs.RandomInsertionIidSuboptimalitySupport.Ident

/-! # Lemma 2(iv): fair averages, the limit `a`, and the fair-input rate. -/

noncomputable section
open scoped Classical
open Finset Real Filter Topology

namespace InfoTheory.PaperProofs.RandomInsertionIidSuboptimality

variable {p : ℝ}

/-- `a_m = E_U g_m` (nats). -/
def aa (p : ℝ) (m : ℕ) : ℝ := (∑ x : Fin m → Bool, gg p x) / 2 ^ m

/-- `b_m = E_U f_m` (nats). -/
def bb (p : ℝ) (m : ℕ) : ℝ := (∑ x : Fin m → Bool, ff p x) / 2 ^ m

/-- `E_U H_n` (nats). -/
def EH (p : ℝ) (n : ℕ) : ℝ := (∑ x : Fin n → Bool, HH p x) / 2 ^ n

theorem A1_zero (h : Fin 0 → Option Bool) : A1 h = false := by simp [A1]

theorem aa_zero (p : ℝ) : aa p 0 = 0 := by
  have : ∀ x : Fin 0 → Bool, gg p x = 0 := fun x => by
    unfold gg
    rw [show (A1 : (Fin 0 → Option Bool) → Bool) = fun _ => false from funext A1_zero]
    exact cent_const _ _
  simp [aa, this]

theorem aa_nonneg (hp : 0 < p) (hp1 : p < 1) (m : ℕ) : 0 ≤ aa p m :=
  div_nonneg (sum_nonneg fun x _ => gg_nonneg hp hp1 x) (by positivity)

theorem bb_nonneg (hp : 0 < p) (hp1 : p < 1) (m : ℕ) : 0 ≤ bb p m :=
  div_nonneg (sum_nonneg fun x _ => ff_nonneg hp hp1 x) (by positivity)

theorem EH_zero (p : ℝ) : EH p 0 = 0 := by
  have : ∀ x : Fin 0 → Bool, HH p x = 0 := fun x => by
    unfold HH
    rw [show (mask : (Fin 0 → Option Bool) → (Fin 0 → Bool)) = fun _ => Fin.elim0 from
      funext fun _ => funext fun i => i.elim0]
    exact cent_const _ _
  simp [EH, this]

theorem EH_succ (hp : 0 < p) (hp1 : p < 1) (n : ℕ) : EH p (n + 1) = aa p (n + 1) + EH p n := by
  unfold EH aa
  rw [sum_cons]
  simp_rw [HH_cons hp hp1, sum_add_distrib]
  rw [← sum_cons (F := gg p)]
  simp only [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul]
  rw [add_div, pow_succ]
  congr 1
  field_simp
  ring

/-- Lemma 2(iv): `E_U H_n = Σ_{m ≤ n} a_m`. -/
theorem EH_eq_sum (hp : 0 < p) (hp1 : p < 1) (n : ℕ) :
    EH p n = ∑ m ∈ Finset.range (n + 1), aa p m := by
  induction n with
  | zero => simp [EH_zero, aa_zero]
  | succ n ih => rw [EH_succ hp hp1, ih, sum_range_succ _ (n + 1)]; ring

/-- Lemma 2(iv): `a_m ≤ a_{m+r} ≤ b_m`. -/
theorem aa_le_aa_add (hp : 0 < p) (hp1 : p < 1) {m : ℕ} (hm : 0 < m) (r : ℕ) :
    aa p m ≤ aa p (m + r) := by
  unfold aa
  rw [sum_append, pow_add, div_le_div_iff₀ (by positivity) (by positivity)]
  have : ∑ x : Fin m → Bool, ∑ z : Fin r → Bool, gg p x ≤
      ∑ x : Fin m → Bool, ∑ z : Fin r → Bool, gg p (Fin.append x z) :=
    sum_le_sum fun x _ => sum_le_sum fun z _ => gg_le_append hp hp1 hm x z
  simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum] at this
  push_cast at this
  have h2 := mul_le_mul_of_nonneg_right this (le_of_lt (by positivity : (0 : ℝ) < 2 ^ m))
  linarith

theorem aa_add_le_bb (hp : 0 < p) (hp1 : p < 1) {m : ℕ} (hm : 0 < m) (r : ℕ) :
    aa p (m + r) ≤ bb p m := by
  unfold aa bb
  rw [sum_append, pow_add, div_le_div_iff₀ (by positivity) (by positivity)]
  have : ∑ x : Fin m → Bool, ∑ z : Fin r → Bool, gg p (Fin.append x z) ≤
      ∑ x : Fin m → Bool, ∑ z : Fin r → Bool, ff p x :=
    sum_le_sum fun x _ => sum_le_sum fun z _ => gg_append_le_ff hp hp1 hm x z
  simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum] at this
  push_cast at this
  have h2 := mul_le_mul_of_nonneg_right this (le_of_lt (by positivity : (0 : ℝ) < 2 ^ m))
  linarith

theorem aa_mono (hp : 0 < p) (hp1 : p < 1) : Monotone (aa p) := by
  refine monotone_nat_of_le_succ fun m => ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [aa_zero]; exact aa_nonneg hp hp1 1
  · exact aa_le_aa_add hp hp1 hm 1

theorem aa_le_bb_of_pos (hp : 0 < p) (hp1 : p < 1) {m : ℕ} (hm : 0 < m) (m' : ℕ) :
    aa p m' ≤ bb p m := by
  rcases le_total m m' with h | h
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h; exact aa_add_le_bb hp hp1 hm r
  · exact (aa_mono hp hp1 h).trans (by simpa using aa_add_le_bb hp hp1 hm 0)

/-- The limit `a = lim a_m` (nats). -/
def aLim (p : ℝ) : ℝ := ⨆ m, aa p m

theorem bdd_aa (hp : 0 < p) (hp1 : p < 1) : BddAbove (Set.range (aa p)) :=
  ⟨bb p 1, by rintro _ ⟨m, rfl⟩; exact aa_le_bb_of_pos hp hp1 one_pos m⟩

theorem tendsto_aa (hp : 0 < p) (hp1 : p < 1) : Tendsto (aa p) atTop (𝓝 (aLim p)) :=
  tendsto_atTop_ciSup (aa_mono hp hp1) (bdd_aa hp hp1)

theorem aa_le_aLim (hp : 0 < p) (hp1 : p < 1) (m : ℕ) : aa p m ≤ aLim p :=
  le_ciSup (bdd_aa hp hp1) m

theorem aLim_le_bb (hp : 0 < p) (hp1 : p < 1) {m : ℕ} (hm : 0 < m) : aLim p ≤ bb p m :=
  ciSup_le fun m' => aa_le_bb_of_pos hp hp1 hm m'

theorem aLim_nonneg (hp : 0 < p) (hp1 : p < 1) : 0 ≤ aLim p :=
  (aa_nonneg hp hp1 0).trans (aa_le_aLim hp hp1 0)

/-- `b_1 = h(p)` (nats): the first output bit carries no information about `A₁`. -/
theorem bb_one (hp : 0 < p) (hp1 : p < 1) : bb p 1 = Real.binEntropy p := by
  have key : ∀ x : Fin 1 → Bool, ff p x = Real.binEntropy p := by
    intro x
    unfold ff
    have hc : (fun h : Fin 1 → Option Bool => (out x h).take 1) = fun _ => [x 0] := by
      funext h
      rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail h, out_cons]
      simp
    rw [hc, cent_bool (hw_nonneg hp hp1)]
    have hpost : ∀ h : Fin 1 → Option Bool,
        post (hw p) A1 (fun _ => [x 0]) h = 1 - p := by
      intro h
      unfold post mass
      simp only [and_true, if_true]
      rw [sum_hw, div_one, sum_cons]
      simp only [A1_cons, Fintype.sum_option, Option.isNone_none, Option.isNone_some,
        Bool.false_eq_true, if_false, if_true, hw_cons]
      simp [sum_hw, sw, hw]
    simp_rw [hpost, ← sum_mul, sum_hw, one_mul, Real.binEntropy_one_sub]
  simp [bb, key]

theorem aLim_le_binEntropy (hp : 0 < p) (hp1 : p < 1) : aLim p ≤ Real.binEntropy p :=
  (aLim_le_bb hp hp1 one_pos).trans (bb_one hp hp1).le

/-- The fair-input mutual information `I_U^{(n)}` in bits. -/
def IUn (p : ℝ) (n : ℕ) : ℝ := MI p (unif n)

/-- The fair-input rate `I_U(p) = 1 - h(p) + a(p)` in bits. -/
def IU (p : ℝ) : ℝ := 1 - Real.binEntropy p / Real.log 2 + aLim p / Real.log 2

theorem EHP_unif (p : ℝ) (n : ℕ) : EHP p (unif n) = EH p n := by
  unfold EHP EH unif
  rw [← mul_sum, inv_pow, div_eq_inv_mul]

/-- The fair-input mutual information (nats). -/
theorem IUn_mul_log (hp : 0 < p) (hp1 : p < 1) (n : ℕ) :
    IUn p n * Real.log 2 =
      n * (Real.log 2 - Real.binEntropy p) + ent (jw p (unif n)) Sv + EH p n := by
  unfold IUn
  rw [info_identity hp hp1 (unif n) (fun _ => by unfold unif; positivity) (sum_unif n), DY_unif hp hp1,
    EHP_unif]
  ring

theorem ent_Sv_le (hp : 0 < p) (hp1 : p < 1) (n : ℕ) :
    ent (jw p (unif n)) Sv ≤ Real.log (n + 1) := by
  have := ent_le_log_card (jw_nonneg hp hp1 (unif n) (fun _ => by unfold unif; positivity))
    (by unfold jw; rw [Fintype.sum_prod_type]; simp_rw [← mul_sum, sum_hw, mul_one];
        exact sum_unif n) Sv (Finset.Icc n (2 * n))
    (fun ω => Finset.mem_Icc.2 ⟨le_length_out _ _, length_out_le _ _⟩)
  rw [Nat.card_Icc, show 2 * n + 1 - n = n + 1 by omega] at this
  simpa using this

theorem ent_Sv_nonneg (hp : 0 < p) (hp1 : p < 1) (n : ℕ) : 0 ≤ ent (jw p (unif n)) Sv := by
  unfold ent
  rw [neg_nonneg]
  refine sum_nonpos fun ω _ => ?_
  have h0 := jw_nonneg hp hp1 (unif n) (fun _ => by unfold unif; positivity) ω
  have hm := mass_nonneg (jw_nonneg hp hp1 (unif n) (fun _ => by unfold unif; positivity)) Sv ω
  have hle : mass (jw p (unif n)) Sv ω ≤ 1 := by
    have : mass (jw p (unif n)) Sv ω ≤ ∑ ω, jw p (unif n) ω := by
      unfold mass
      exact sum_le_sum fun ω' _ => by
        split_ifs; exact le_rfl; exact jw_nonneg hp hp1 (unif n) (fun _ => by unfold unif; positivity) ω'
    refine this.trans (le_of_eq ?_)
    unfold jw; rw [Fintype.sum_prod_type]; simp_rw [← mul_sum, sum_hw, mul_one]; exact sum_unif n
  exact mul_nonpos_of_nonneg_of_nonpos h0 (Real.log_nonpos hm hle)

/-- Lemma 2(iv): `I_U(p) = lim I_U^{(n)} / n = 1 - h(p) + a(p)`. -/
theorem tendsto_IUn (hp : 0 < p) (hp1 : p < 1) :
    Tendsto (fun n : ℕ => IUn p n / n) atTop (𝓝 (IU p)) := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- I_U^{(n)}/n = (1 - h) + (ent S)/(n log 2) + (EH n)/(n log 2)
  have e : ∀ n : ℕ, 0 < n → IUn p n / n = (1 - Real.binEntropy p / Real.log 2) +
      ent (jw p (unif n)) Sv / Real.log 2 / n + EH p n / n / Real.log 2 := by
    intro n hn
    have := IUn_mul_log hp hp1 n
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    field_simp
    rw [← this]
  -- Cesàro for EH
  have hces : Tendsto (fun n : ℕ => EH p n / n) atTop (𝓝 (aLim p)) := by
    have h1 := (tendsto_aa hp hp1).cesaro
    have h2 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ range n, aa p i + aa p n / n) atTop
        (𝓝 (aLim p + 0)) := by
      refine h1.add ?_
      have hb : ∀ n, |aa p n| ≤ bb p 1 := fun n => by
        rw [abs_of_nonneg (aa_nonneg hp hp1 n)]; exact aa_le_bb_of_pos hp hp1 one_pos n
      refine squeeze_zero_norm (fun n => ?_) ((tendsto_const_div_atTop_nhds_zero_nat (bb p 1)))
      rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
      exact div_le_div_of_nonneg_right (hb n) (Nat.cast_nonneg n)
    rw [add_zero] at h2
    refine h2.congr' (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
    dsimp only
    rw [EH_eq_sum hp hp1, sum_range_succ, add_div, div_eq_inv_mul (∑ i ∈ range n, aa p i)]
  have hS : Tendsto (fun n : ℕ => ent (jw p (unif n)) Sv / Real.log 2 / n) atTop (𝓝 0) := by
    have hlog : Tendsto (fun n : ℕ => Real.log (n + 1) / n) atTop (𝓝 0) := by
      have := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      refine this.congr' (Eventually.of_forall fun n => ?_)
      simp [Function.comp]
    have h3 := hlog.div_const (Real.log 2)
    rw [zero_div] at h3
    refine squeeze_zero (fun n => ?_) (fun n => ?_) h3
    · exact div_nonneg (div_nonneg (ent_Sv_nonneg hp hp1 n) hl.le) (Nat.cast_nonneg n)
    · rw [div_div, div_div, mul_comm (Real.log 2)]
      exact div_le_div_of_nonneg_right (ent_Sv_le hp hp1 n) (by positivity)
  have hsum := ((tendsto_const_nhds (x := 1 - Real.binEntropy p / Real.log 2)).add hS).add
    (hces.div_const (Real.log 2))
  rw [add_zero] at hsum
  refine hsum.congr' (eventually_atTop.2 ⟨1, fun n hn => (e n hn).symm⟩)

end InfoTheory.PaperProofs.RandomInsertionIidSuboptimality
