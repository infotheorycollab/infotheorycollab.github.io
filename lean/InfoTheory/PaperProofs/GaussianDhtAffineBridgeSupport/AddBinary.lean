import Mathlib.Logic.Equiv.Bool
import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.AddReceiver
import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.AddReduce

/-! # Every product of full-support binary sources -/

open MeasureTheory ProbabilityTheory InformationTheory Real Finset

noncomputable section

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.GaussianDhtAffineBridge

/-! ### The class with a weaker alternative -/

section Weaker

variable {X Y : Type} [Fintype X] [Fintype Y] {p : X → ℝ} {W K : X → Y → ℝ}

/-- An alternative with independent observations. -/
theorem classW_indep (hW : IsChan W) (hp1 : ∑ x, p x = 1) (h : ∀ x y, K x y = out W p y) :
    ClassW p W K := by
  have h1 (z : Unit) : degLaw p W (fun (_ : Y) (_ : Unit) => (1 : ℝ)) z = 1 := by
    have := mass_out hW.sum p
    simpa [degLaw, out, mass, hp1] using this
  exact ⟨Unit, inferInstance, fun _ _ => 1, fun _ _ => zero_le_one, fun _ => by simp,
    fun z => by rw [h1]; exact one_pos, fun x y => by simp [h1, h, hW.sum]⟩

open Classical in
/-- A strict mixture of the null channel and the independent one: erase the observation. -/
theorem classW_mix (hp : ∀ x, 0 < p x) (hp1 : ∑ x, p x = 1) (hW : IsChan W) {t : ℝ} (h0 : 0 < t)
    (h1 : t < 1) (h : ∀ x y, K x y = t * W x y + (1 - t) * out W p y) : ClassW p W K := by
  have : Nonempty X := by
    by_contra h; rw [not_nonempty_iff] at h; simp at hp1
  have hν (y) : 0 < out W p y := sum_pos (fun x _ => mul_pos (hp x) (hW.pos x y)) univ_nonempty
  have hν1 : ∑ y, out W p y = 1 := by simpa [mass, hp1] using mass_out hW.sum p
  let S (y : Y) : Option Y → ℝ
    | none => 1 - t
    | some y' => if y = y' then t else 0
  have d1 : degLaw p W S none = 1 - t := by
    simp only [degLaw]; unfold out at hν1 ⊢; simp only [S, ← sum_mul, hν1, one_mul]
  have d2 (y : Y) : degLaw p W S (some y) = out W p y * t := by
    simp only [degLaw]; rw [out]; simp [S]
  refine ⟨Option Y, inferInstance, S, fun y z => ?_, fun y => ?_, fun z => ?_, fun x y => ?_⟩
  · rcases z with _ | y' <;> simp only [S]
    · linarith
    · split_ifs <;> linarith
  · simp [Fintype.sum_option, S]
  · rcases z with _ | y'
    · rw [d1]; linarith
    · rw [d2]; exact mul_pos (hν y') h0
  · rw [Fintype.sum_option, d1, h]
    simp_rw [d2]
    simp only [S, ← sum_mul, hW.sum, mul_ite, mul_zero, sum_ite_eq', sum_ite_eq, mem_univ, if_true,
      ite_div, zero_div]
    have := hν y
    have h2 : (1 : ℝ) - t ≠ 0 := by linarith
    field_simp
    ring

end Weaker

/-! ### Classification of one binary source with equal marginals -/

/-- Every binary source with equal marginals is in one of the three classes. -/
theorem classify {p : Bool → ℝ} {W K : Bool → Bool → ℝ} (hp : ∀ x, 0 < p x) (hp1 : ∑ x, p x = 1)
    (hW : IsChan W) (hK : IsChan K) (hm : ∀ y, out W p y = out K p y) (hHan : HanFinite)
    (hSha : ShaLowerBound) :
    ClassW p W K ∨ ClassO W K ∨ ClassS p W K := by
  have a1 := hW.sum true; have a0 := hW.sum false
  have b1 := hK.sum true; have b0 := hK.sum false
  have m1 := hm true
  have m2 : out W p true = p true * W true true + p false * W false true := by simp [out]
  have m3 : out K p true = p true * K true true + p false * K false true := by simp [out]
  have p1 := hp true; have p0 := hp false
  rw [Fintype.sum_bool] at a1 a0 b1 b0 hp1
  set ν := out W p true with hν
  obtain ⟨c, hcd⟩ : ∃ c, c = W true true - W false true := ⟨_, rfl⟩
  obtain ⟨d, hdd⟩ : ∃ d, d = K true true - K false true := ⟨_, rfl⟩
  have wt : W true true = ν + p false * c := by
    rw [hcd, m2]; linear_combination (-W true true) * hp1
  have wf : W false true = ν - p true * c := by
    rw [hcd, m2]; linear_combination (-W false true) * hp1
  have kt : K true true = ν + p false * d := by
    rw [hdd, m1, m3]; linear_combination (-K true true) * hp1
  have kf : K false true = ν - p true * d := by
    rw [hdd, m1, m3]; linear_combination (-K false true) * hp1
  have hνf : out W p false = 1 - ν := by
    have : out W p false = p true * W true false + p false * W false false := by simp [out]
    rw [this, m2]; linear_combination hp1 + p true * a1 + p false * a0
  have hsum : ∑ x, p x = 1 := by rw [Fintype.sum_bool]; exact hp1
  have hmix {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (hd : d = t * c) : ClassW p W K := by
    refine classW_mix hp hsum hW h0 h1 fun x y => ?_
    cases x <;> cases y
    · rw [hνf]; have : K false false = 1 - K false true := by linarith
      have h' : W false false = 1 - W false true := by linarith
      rw [this, h', kf, wf, hd]; ring
    · rw [← hν, kf, wf, hd]; ring
    · rw [hνf]; have : K true false = 1 - K true true := by linarith
      have h' : W true false = 1 - W true true := by linarith
      rw [this, h', kt, wt, hd]; ring
    · rw [← hν, kt, wt, hd]; ring
  have hS {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (hd : c = t * d) : ClassS p W K := by
    refine fun e r R hr hR hrR => binaryStronger hHan hSha hp hsum hW hK hm h0 h1 (fun x y => ?_)
      hr hR hrR
    cases x <;> cases y
    · rw [hνf]; have : K false false = 1 - K false true := by linarith
      have h' : W false false = 1 - W false true := by linarith
      rw [this, h', kf, wf, hd]; ring
    · rw [← hν, kf, wf, hd]; ring
    · rw [hνf]; have : K true false = 1 - K true true := by linarith
      have h' : W true false = 1 - W true true := by linarith
      rw [this, h', kt, wt, hd]; ring
    · rw [← hν, kt, wt, hd]; ring
  have w1 (x) : W x true < 1 := by
    cases x
    · have := hW.pos false false; linarith
    · have := hW.pos true false; linarith
  have k1 (x) : K x true < 1 := by
    cases x
    · have := hK.pos false false; linarith
    · have := hK.pos true false; linarith
  have hmm : ∑ x, p x * W x true = ∑ x, p x * K x true := by
    rw [Fintype.sum_bool, Fintype.sum_bool, ← m2, ← m3, m1]
  rcases lt_trichotomy d 0 with hd | hd | hd
  · rcases lt_trichotomy c 0 with hc | hc | hc
    · rcases lt_or_ge c d with h | h
      · exact Or.inl (hmix (t := d / c) (div_pos_of_neg_of_neg hd hc)
          ((div_lt_one_of_neg hc).mpr h) (div_mul_cancel₀ _ hc.ne).symm)
      · exact Or.inr (Or.inr (hS (t := c / d) (div_nonneg_of_nonpos hc.le hd.le)
          ((div_le_one_of_neg hd).mpr h) (div_mul_cancel₀ _ hd.ne).symm))
    · exact Or.inr (Or.inr (hS le_rfl zero_le_one (by rw [hc, zero_mul])))
    · refine Or.inr (Or.inl (ClassO.relabel Equiv.boolNot ?_))
      have r1 : (fun x y => W x (Equiv.boolNot y)) = bch fun x => W x false := by
        funext x y
        have := hW.sum x; rw [Fintype.sum_bool] at this
        cases y
        · change W x true = bch (fun x => W x false) x false
          simp only [bch, Bool.false_eq_true, if_false]; linarith
        · change W x false = bch (fun x => W x false) x true
          simp only [bch, if_true]
      have r2 : (fun x y => K x (Equiv.boolNot y)) = bch fun x => K x false := by
        funext x y
        have := hK.sum x; rw [Fintype.sum_bool] at this
        cases y
        · change K x true = bch (fun x => K x false) x false
          simp only [bch, Bool.false_eq_true, if_false]; linarith
        · change K x false = bch (fun x => K x false) x true
          simp only [bch, if_true]
      rw [r1, r2]
      refine classO_binary hp hsum (fun x => hW.pos x _) (fun x => ?_) (fun x => hK.pos x _)
        (fun x => ?_) (hm false) ?_ ?_
      · have := hW.sum x; rw [Fintype.sum_bool] at this; have := hW.pos x true; linarith
      · have := hK.sum x; rw [Fintype.sum_bool] at this; have := hK.pos x true; linarith
      · linarith
      · linarith
  · refine Or.inl (classW_indep hW hsum fun x y => ?_)
    cases y
    · rw [hνf]
      cases x
      · have : K false false = 1 - K false true := by linarith
        rw [this, kf, hd]; ring
      · have : K true false = 1 - K true true := by linarith
        rw [this, kt, hd]; ring
    · rw [← hν]; cases x
      · rw [kf, hd]; ring
      · rw [kt, hd]; ring
  · rcases lt_trichotomy c 0 with hc | hc | hc
    · refine Or.inr (Or.inl ?_)
      rw [eq_bch hW, eq_bch hK]
      exact classO_binary hp hsum (fun x => hW.pos x _) w1 (fun x => hK.pos x _) k1 hmm
        (by linarith) (by linarith)
    · exact Or.inr (Or.inr (hS le_rfl zero_le_one (by rw [hc, zero_mul])))
    · rcases lt_or_ge d c with h | h
      · exact Or.inl (hmix (t := d / c) (div_pos hd hc) ((div_lt_one hc).mpr h)
          (div_mul_cancel₀ _ hc.ne').symm)
      · exact Or.inr (Or.inr (hS (t := c / d) (div_nonneg hc.le hd.le) ((div_le_one hd).mpr h)
          (div_mul_cancel₀ _ hd.ne').symm))

/-! ### The projection to equal marginals -/

/-- A positive binary law can be rescaled to any positive binary marginals. -/
theorem exists_rescale {P Q : Bool × Bool → ℝ} (hP : ∀ z, 0 < P z) (hQ : ∀ z, 0 < Q z)
    (hP1 : ∑ z, P z = 1) : ∃ (Q' : Bool × Bool → ℝ) (A B : Bool → ℝ), (∀ z, 0 < Q' z) ∧
      (∀ x, 0 < A x) ∧ (∀ y, 0 < B y) ∧ (∀ x y, Q' (x, y) = A x * B y * Q (x, y)) ∧
      (∀ x, ∑ y, Q' (x, y) = ∑ y, P (x, y)) ∧ (∀ y, ∑ x, Q' (x, y) = ∑ x, P (x, y)) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool] at hP1
  let a := P (true, true) + P (true, false)
  let b := P (true, true) + P (false, true)
  have p11 := hP (true, true); have p10 := hP (true, false)
  have p01 := hP (false, true); have p00 := hP (false, false)
  have q11 := hQ (true, true); have q10 := hQ (true, false)
  have q01 := hQ (false, true); have q00 := hQ (false, false)
  let u := Q (true, true) * Q (false, false)
  let v := Q (true, false) * Q (false, true)
  have hu : 0 < u := mul_pos q11 q00
  have hv : 0 < v := mul_pos q10 q01
  let F (c : ℝ) : ℝ := v * (c * (1 - a - b + c)) - u * ((a - c) * (b - c))
  have hFc : Continuous F := by simp only [F]; fun_prop
  obtain ⟨c, hc, hF⟩ : ∃ c, (0 < c ∧ 0 < 1 - a - b + c ∧ 0 < a - c ∧ 0 < b - c) ∧ F c = 0 := by
    let l := max 0 (a + b - 1)
    let h := min a b
    have ha0 : 0 < a := add_pos p11 p10
    have hb0 : 0 < b := add_pos p11 p01
    have ha1 : a < 1 := by simp only [a]; linarith
    have hb1 : b < 1 := by simp only [b]; linarith
    have hlh : l < h := max_lt (lt_min ha0 hb0) (lt_min (by linarith) (by linarith))
    have hFl : F l < 0 := by
      have h1 : l * (1 - a - b + l) = 0 := by
        rcases max_cases 0 (a + b - 1) with ⟨h, _⟩ | ⟨h, _⟩ <;> simp only [l, h] <;> ring
      have h2 : 0 < (a - l) * (b - l) := mul_pos (by have := min_le_left a b; linarith)
        (by have := min_le_right a b; linarith)
      simp only [F]; rw [h1]; nlinarith
    have hFh : 0 < F h := by
      have h1 : (a - h) * (b - h) = 0 := by
        rcases min_cases a b with ⟨h', _⟩ | ⟨h', _⟩ <;> simp only [h, h'] <;> ring
      have h2 : 0 < h * (1 - a - b + h) := mul_pos (lt_min ha0 hb0)
        (by have := le_max_right 0 (a + b - 1); linarith)
      simp only [F]; rw [h1]; nlinarith
    obtain ⟨c, hc, hFc'⟩ := intermediate_value_Ioo hlh.le hFc.continuousOn ⟨hFl, hFh⟩
    have h1 := (le_max_left 0 (a + b - 1)).trans_lt hc.1
    have h2 := (le_max_right 0 (a + b - 1)).trans_lt hc.1
    have h3 := hc.2.trans_le (min_le_left a b)
    have h4 := hc.2.trans_le (min_le_right a b)
    exact ⟨c, ⟨h1, by linarith, by linarith, by linarith⟩, hFc'⟩
  obtain ⟨c1, c2, c3, c4⟩ := hc
  let Q' : Bool × Bool → ℝ := fun z =>
    if z.1 then (if z.2 then c else a - c) else (if z.2 then b - c else 1 - a - b + c)
  have hQ' (z) : 0 < Q' z := by
    obtain ⟨x, y⟩ := z
    cases x <;> cases y <;> simp only [Q', if_true, Bool.false_eq_true, if_false] <;> assumption
  have hF' : v * (c * (1 - a - b + c)) = u * ((a - c) * (b - c)) := by
    simp only [F] at hF; linarith
  refine ⟨Q', fun x => Q' (x, false) / Q (x, false), fun y => Q' (false, y) / Q (false, y) /
    (Q' (false, false) / Q (false, false)), hQ', fun x => div_pos (hQ' _) (hQ _), fun y =>
    div_pos (div_pos (hQ' _) (hQ _)) (div_pos (hQ' _) (hQ _)), fun x y => ?_, fun x => ?_,
    fun y => ?_⟩
  · have z00 := hQ' (false, false)
    cases x <;> cases y
    · field_simp
    · field_simp
    · field_simp
    · simp only [Q', if_true] at z00 ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at z00 ⊢
      field_simp
      simp only [u, v] at hF'
      linarith
  · cases x <;> simp [Q', a, b]; linarith
  · cases y <;> simp [Q', a, b]; linarith

/-! ### Products -/

section Shift

theorem sSup_shift {S T : Set ℝ} (hne : S.Nonempty) (hb : BddAbove S) {c : ℝ}
    (h : ∀ x, x ∈ S ↔ x + c ∈ T) : BddAbove T ∧ sSup T = sSup S + c := by
  have h' (y : ℝ) (hy : y ∈ T) : y - c ∈ S := (h _).mpr (by simpa using hy)
  have hT : BddAbove T := ⟨sSup S + c, fun y hy => by have := le_csSup hb (h' y hy); linarith⟩
  obtain ⟨s, hs⟩ := hne
  refine ⟨hT, le_antisymm (csSup_le ⟨_, (h s).mp hs⟩ fun y hy => by
    have := le_csSup hb (h' y hy); linarith) ?_⟩
  rw [← le_sub_iff_add_le]
  exact csSup_le ⟨s, hs⟩ fun x hx => by have := le_csSup hT ((h x).mp hx); linarith

end Shift

theorem sum_rl_prod {Z : Type} [Fintype Z] {d : ℕ} {f g : Fin d → Z → ℝ}
    (hf : ∀ k z, 0 < f k z) (hg : ∀ k z, 0 < g k z) (hf1 : ∀ k, ∑ z, f k z = 1) :
    ∑ z : Fin d → Z, rl (∏ k, f k (z k)) (∏ k, g k (z k)) = ∑ k, ∑ z, rl (f k z) (g k z) := by
  classical
  have h1 (z : Fin d → Z) : rl (∏ k, f k (z k)) (∏ k, g k (z k)) =
      ∑ i, ∏ k, f k (z k) * if k = i then log (f k (z k) / g k (z k)) else 1 := by
    rw [rl, ← prod_div_distrib, log_prod fun k _ => (div_pos (hf _ _) (hg _ _)).ne', mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [prod_mul_distrib, prod_ite_eq' univ i, if_pos (mem_univ i)]
  simp_rw [h1]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← Fintype.prod_sum fun k z => f k z * if k = i then log (f k z / g k z) else 1,
    Fintype.prod_eq_single i fun k hk => by simp [hk, hf1]]
  simp [rl]

/-- The product of finite sources is a finite source. -/
theorem prodSource_pmfLaw {d : ℕ} {P : Fin d → Bool × Bool → ℝ} (hP : ∀ k z, 0 < P k z)
    (hP1 : ∀ k, ∑ z, P k z = 1) : prodSource (fun k => pmfLaw (P k)) =
      pmfLaw fun z : (Fin d → Bool) × (Fin d → Bool) => ∏ k, P k (z.1 k, z.2 k) := by
  have (k : Fin d) := isProbabilityMeasure_pmfLaw (fun z => (hP k z).le) (hP1 k)
  refine Measure.ext_of_singleton fun z => ?_
  obtain ⟨x, y⟩ := z
  rw [prodSource_singleton, pmfLaw_singleton]
  simp_rw [pmfLaw_singleton]
  rw [ENNReal.ofReal_prod_of_nonneg fun k _ => (hP k _).le]

theorem sum_pairs {d : ℕ} (F : (Fin d → Bool × Bool) → ℝ) :
    ∑ z : (Fin d → Bool) × (Fin d → Bool), F (fun k => (z.1 k, z.2 k)) = ∑ w, F w :=
  (Equiv.arrowProdEquivProdArrow (Fin d) (fun _ => Bool) (fun _ => Bool)).symm.sum_comp F

/-- **Additivity for binary sources.** The exponent of any product of full-support binary sources
at a positive rate is the largest sum of component exponents over all splits of the rate. -/
theorem expo_prod_binary {d : ℕ} (hd : 0 < d) {P Q : Fin d → Bool × Bool → ℝ}
    (hP : ∀ k z, 0 < P k z) (hQ : ∀ k z, 0 < Q k z) (hP1 : ∀ k, ∑ z, P k z = 1)
    (hQ1 : ∀ k, ∑ z, Q k z = 1) (hHan : HanFinite) (hSha : ShaLowerBound)
    {R : ℝ} (hR : 0 < R) :
    BddAbove {E | DetAchievable (prodSource fun k => pmfLaw (P k))
        (prodSource fun k => pmfLaw (Q k)) R E} ∧
      expo (prodSource fun k => pmfLaw (P k)) (prodSource fun k => pmfLaw (Q k)) R =
        sSup (splitValues (fun k => pmfLaw (P k)) (fun k => pmfLaw (Q k)) R) := by
  choose Q' A B q0 hA hB hf m1 m2 using fun k => exists_rescale (hP k) (hQ k) (hP1 k)
  have q1 (k) : ∑ z, Q' k z = 1 := by
    rw [Fintype.sum_prod_type, ← hP1 k, Fintype.sum_prod_type]
    exact sum_congr rfl fun x _ => m1 k x
  -- channels
  let p (k : Fin d) (x : Bool) : ℝ := ∑ y, P k (x, y)
  let W (k : Fin d) (x y : Bool) : ℝ := P k (x, y) / p k x
  let K (k : Fin d) (x y : Bool) : ℝ := Q' k (x, y) / p k x
  have p0 (k x) : 0 < p k x := sum_pos (fun y _ => hP k _) univ_nonempty
  have p1 (k) : ∑ x, p k x = 1 := by rw [← hP1 k, Fintype.sum_prod_type]
  have cW (k) : IsChan (W k) := ⟨fun x y => div_pos (hP k _) (p0 k x), fun x => by
    simp only [W]; rw [← sum_div]; exact div_self (p0 k x).ne'⟩
  have cK (k) : IsChan (K k) := ⟨fun x y => div_pos (q0 k _) (p0 k x), fun x => by
    simp only [K]; rw [← sum_div, m1 k x]; exact div_self (p0 k x).ne'⟩
  have sW (k) : srcLaw (p k) (W k) = pmfLaw (P k) :=
    congrArg pmfLaw (funext fun z => mul_div_cancel₀ _ (p0 k z.1).ne')
  have sK (k) : srcLaw (p k) (K k) = pmfLaw (Q' k) :=
    congrArg pmfLaw (funext fun z => mul_div_cancel₀ _ (p0 k z.1).ne')
  have hcl (k) : ClassW (p k) (W k) (K k) ∨ ClassO (W k) (K k) ∨ ClassS (p k) (W k) (K k) := by
    refine classify (p0 k) (p1 k) (cW k) (cK k) (fun y => ?_) hHan hSha
    simp only [out, W, K, mul_div_cancel₀ _ (p0 k _).ne']
    exact (m2 k y).symm
  obtain ⟨b1, h1⟩ := expo_prod hd p0 p1 cW cK hcl hHan hSha hR
  have b2 (k : Fin d) {x : ℝ} (hx : 0 < x) :
      BddAbove {E | DetAchievable (pmfLaw (P k)) (pmfLaw (Q' k)) x E} := by
    refine ⟨_, fun E hE => comp_le_div p0 p1 cW cK hx.le k ?_⟩
    rw [sW, sK]; exact hE
  simp_rw [sW, sK] at b1 h1
  have iP (k) := isProbabilityMeasure_pmfLaw (fun z => (hP k z).le) (hP1 k)
  have iQ' (k) := isProbabilityMeasure_pmfLaw (fun z => (q0 k z).le) (q1 k)
  let D (k : Fin d) : ℝ := ∑ z, rl (Q' k z) (Q k z)
  -- shift of one component
  have c1 (k : Fin d) {x : ℝ} (hx : 0 < x) :
      expo (pmfLaw (P k)) (pmfLaw (Q k)) x = expo (pmfLaw (P k)) (pmfLaw (Q' k)) x + D k :=
    (sSup_shift ⟨0, detAchievable_zero _ _ hx.le⟩ (b2 k hx) fun E =>
      marginalReduction (hP k) (hQ k) (hP1 k) (hQ1 k) (hA k) (hB k) (hf k) (m1 k) (m2 k) hx).2
  -- shift of the product
  have ps (F : Fin d → Bool × Bool → ℝ) (hF1 : ∀ k, ∑ z, F k z = 1) :
      ∑ z : (Fin d → Bool) × (Fin d → Bool), ∏ k, F k (z.1 k, z.2 k) = 1 := by
    rw [sum_pairs fun w => ∏ k, F k (w k), ← Fintype.prod_sum]
    simp [hF1]
  have c2 := sSup_shift (T := {E | DetAchievable (prodSource fun k => pmfLaw (P k))
      (prodSource fun k => pmfLaw (Q k)) R E}) (c := ∑ k, D k)
    ⟨0, detAchievable_zero (prodSource fun k => pmfLaw (P k)) (prodSource fun k => pmfLaw (Q' k))
      hR.le⟩ b1 fun E => by
    have h := marginalReduction (P := fun z : (Fin d → Bool) × (Fin d → Bool) =>
        ∏ k, P k (z.1 k, z.2 k)) (Q := fun z => ∏ k, Q k (z.1 k, z.2 k))
      (Q' := fun z => ∏ k, Q' k (z.1 k, z.2 k)) (A := fun x => ∏ k, A k (x k))
      (B := fun y => ∏ k, B k (y k)) (R := R) (E := E) (fun z => prod_pos fun k _ => hP k _)
      (fun z => prod_pos fun k _ => hQ k _) (ps P hP1) (ps Q hQ1)
      (fun x => prod_pos fun k _ => hA k _) (fun y => prod_pos fun k _ => hB k _)
      (fun x y => by simp only [hf, prod_mul_distrib])
      (fun x => by
        rw [← Fintype.prod_sum fun k y => Q' k (x k, y), ← Fintype.prod_sum fun k y => P k (x k, y)]
        exact prod_congr rfl fun k _ => m1 k _)
      (fun y => by
        rw [← Fintype.prod_sum fun k x => Q' k (x, y k), ← Fintype.prod_sum fun k x => P k (x, y k)]
        exact prod_congr rfl fun k _ => m2 k _) hR
    have hs : ∑ z : (Fin d → Bool) × (Fin d → Bool), rl (∏ k, Q' k (z.1 k, z.2 k))
        (∏ k, Q k (z.1 k, z.2 k)) = ∑ k, D k := by
      rw [sum_pairs fun w => rl (∏ k, Q' k (w k)) (∏ k, Q k (w k))]
      exact sum_rl_prod q0 hQ q1
    rw [hs, ← prodSource_pmfLaw hP hP1, ← prodSource_pmfLaw q0 q1, ← prodSource_pmfLaw hQ hQ1] at h
    exact h
  refine ⟨c2.1, ?_⟩
  rw [show expo (prodSource fun k => pmfLaw (P k)) (prodSource fun k => pmfLaw (Q k)) R =
    expo (prodSource fun k => pmfLaw (P k)) (prodSource fun k => pmfLaw (Q' k)) R + ∑ k, D k from
    c2.2, h1]
  -- shift of the split values
  have hle {s : ℝ} (hs : s ∈ splitValues (fun k => pmfLaw (P k)) (fun k => pmfLaw (Q' k)) R) :
      s ≤ ∑ _k : Fin d, ∑ k', ∑ x, p k' x * ∑ y, rl (W k' x y) (K k' x y) := by
    obtain ⟨x, hx, -, rfl⟩ := hs
    refine sum_le_sum fun k _ => csSup_le ⟨0, detAchievable_zero _ _ (hx k).le⟩ fun E hE =>
      comp_le_div p0 p1 cW cK (hx k).le k ?_
    rw [sW, sK]; exact hE
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hne : (splitValues (fun k => pmfLaw (P k)) (fun k => pmfLaw (Q' k)) R).Nonempty :=
    ⟨_, fun _ => R / d, fun _ => div_pos hR hd', by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hd'.ne'], rfl⟩
  refine (sSup_shift hne ⟨_, fun s hs => hle hs⟩ fun s => ⟨?_, ?_⟩).2.symm
  · rintro ⟨x, hx, hxR, rfl⟩
    refine ⟨x, hx, hxR, ?_⟩
    rw [← sum_add_distrib]
    exact sum_congr rfl fun k _ => (c1 k (hx k)).symm
  · rintro ⟨x, hx, hxR, h⟩
    refine ⟨x, hx, hxR, ?_⟩
    rw [sum_congr rfl fun k _ => c1 k (hx k), sum_add_distrib] at h
    linarith

end InfoTheory.PaperProofs.GaussianDhtAffineBridge
