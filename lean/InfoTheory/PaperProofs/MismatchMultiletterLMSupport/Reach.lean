import InfoTheory.PaperProofs.MismatchMultiletterLMSupport.Padding

/-! What drift certificates can reach: blocking and resampling that depends on the received
symbol give nothing new, so Example 1 stays outside both conditions at every block length. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.MismatchMultiletterLM

variable {X Y : Type*} [Fintype X] [Fintype Y]

section Blocking

variable {k : ℕ}

/-- The word with letter `x` at position `i₀` and `x₀` elsewhere. -/
def frozen (x₀ : X) (i₀ : Fin k) (x : X) : Fin k → X := Function.update (fun _ => x₀) i₀ x

theorem scoreDiff_word (s : X → Y → ℝ) (x z : Fin k → X) (y : Fin k → Y) :
    scoreDiff (wordScore s) x z y = ∑ i, scoreDiff s (x i) (z i) (y i) := by
  simp [scoreDiff, wordScore, Finset.sum_sub_distrib]

theorem scoreDiff_frozen (s : X → Y → ℝ) (x₀ : X) (i₀ : Fin k) (x z : X) (y : Fin k → Y) :
    scoreDiff (wordScore s) (frozen x₀ i₀ x) (frozen x₀ i₀ z) y = scoreDiff s x z (y i₀) := by
  rw [scoreDiff_word, Finset.sum_eq_single i₀]
  · simp [frozen]
  · intro i _ hi
    simp [frozen, Function.update_of_ne hi, scoreDiff]
  · simp

theorem classDisagreement_frozen (s : X → Y → ℝ) (x₀ : X) (i₀ : Fin k) (x z : X) :
    classDisagreement (wordScore s) (frozen x₀ i₀ x) (frozen x₀ i₀ z) =
      classDisagreement s x z := by
  have h : MetricEquivalent (wordScore s) (frozen x₀ i₀ x) (frozen x₀ i₀ z) ↔
      MetricEquivalent s x z := by
    refine ⟨fun h y v => ?_, fun h y v => ?_⟩
    · simpa only [scoreDiff_frozen] using h (fun _ => y) fun _ => v
    · simpa only [scoreDiff_frozen] using h (y i₀) (v i₀)
  unfold classDisagreement
  by_cases h' : MetricEquivalent s x z
  · rw [if_pos h', if_pos (h.2 h')]
  · rw [if_neg h', if_neg fun h'' => h' (h.1 h'')]

theorem classDisagreement_word_le (s : X → Y → ℝ) (x z : Fin k → X) :
    classDisagreement (wordScore s) x z ≤ ∑ i, classDisagreement s (x i) (z i) := by
  have h0 (i : Fin k) : 0 ≤ classDisagreement s (x i) (z i) := by
    unfold classDisagreement; split_ifs <;> norm_num
  by_cases h : ∀ i, MetricEquivalent s (x i) (z i)
  · have hw : MetricEquivalent (wordScore s) x z := fun y v => by
      rw [scoreDiff_word, scoreDiff_word]
      exact Finset.sum_congr rfl fun i _ => h i _ _
    have : classDisagreement (wordScore s) x z = 0 := if_pos hw
    rw [this]
    exact Finset.sum_nonneg fun i _ => h0 i
  · push_neg at h
    obtain ⟨i, hi⟩ := h
    have h1 : classDisagreement s (x i) (z i) = 1 := if_neg hi
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => h0 i) (Finset.mem_univ i))
    rw [h1]
    unfold classDisagreement
    split_ifs <;> norm_num

/-- The mean of a function of one output coordinate. -/
theorem power_coordinate_mean (V : DMC X Y) (x : Fin k → X) (i : Fin k) (f : Y → ℝ) :
    ∑ y, (V.power k).trans x y * f (y i) = ∑ v, V.trans (x i) v * f v := by
  classical
  have h := product_marginal (fun i => V.trans (x i)) (fun i => V.sum_one _)
    (fun _ : Unit => i) (fun _ _ _ => rfl) (fun z => f (z ()))
  refine h.trans ?_
  rw [← (Equiv.funUnique Unit Y).symm.sum_comp]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp

/-- Proposition 5(a), certificates. -/
theorem blockCertificate_iff [Nonempty X] (W : DMC X Y) (s : X → Y → ℝ) (hk : 1 ≤ k) :
    Nonempty (DriftCertificate (W.power k) (wordScore s)) ↔ Nonempty (DriftCertificate W s) := by
  classical
  let i₀ : Fin k := ⟨0, hk⟩
  let x₀ : X := Classical.arbitrary X
  constructor
  · rintro ⟨cert⟩
    let V : DMC X Y :=
      { trans := fun x v => ∑ y, if y i₀ = v then cert.redrawChannel.trans (frozen x₀ i₀ x) y else 0
        nonneg := fun x v => Finset.sum_nonneg fun y _ => by
          split_ifs
          exacts [cert.redrawChannel.nonneg _ _, le_rfl]
        sum_one := fun x => by
          rw [Finset.sum_comm]
          simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
          exact cert.redrawChannel.sum_one _ }
    have hV (x : X) (f : Y → ℝ) : ∑ v, V.trans x v * f v =
        ∑ y, cert.redrawChannel.trans (frozen x₀ i₀ x) y * f (y i₀) := by
      simp only [V, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp [ite_mul]
    refine ⟨⟨V, fun x v hv => ?_, fun x => cert.potential (frozen x₀ i₀ x), cert.margin,
      cert.margin_pos, fun x z => ?_⟩⟩
    · refine Finset.sum_eq_zero fun y _ => ?_
      split_ifs with h
      · refine cert.supported _ _ (Finset.prod_eq_zero (Finset.mem_univ i₀) ?_)
        simp [frozen, h, hv]
      · rfl
    · have h := cert.drift (frozen x₀ i₀ x) (frozen x₀ i₀ z)
      simp_rw [scoreDiff_frozen, classDisagreement_frozen] at h
      rw [hV]
      exact h
  · rintro ⟨cert⟩
    refine ⟨⟨cert.redrawChannel.power k, fun x y h => ?_, fun x => ∑ i, cert.potential (x i),
      cert.margin, cert.margin_pos, fun x z => ?_⟩⟩
    · change ∏ i, W.trans (x i) (y i) = 0 at h
      change ∏ i, cert.redrawChannel.trans (x i) (y i) = 0
      obtain ⟨i, hi, h0⟩ := Finset.prod_eq_zero_iff.1 h
      exact Finset.prod_eq_zero hi (cert.supported _ _ h0)
    · simp_rw [scoreDiff_word, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [power_coordinate_mean cert.redrawChannel x _ (scoreDiff s (x _) (z _))]
      refine le_trans ?_ (Finset.sum_le_sum fun i _ => cert.drift (x i) (z i))
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (classDisagreement_word_le s x z) cert.margin_pos.le)

/-- Proposition 5(a), domination. -/
theorem blockDomination_iff [Nonempty X] (W : DMC X Y) (s : X → Y → ℝ) (hk : 1 ≤ k) :
    Domination (W.power k) (wordScore s) ↔ Domination W s := by
  classical
  let i₀ : Fin k := ⟨0, hk⟩
  let x₀ : X := Classical.arbitrary X
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨y₀, hy₀⟩ := rowSupport_nonempty W x₀
    refine ⟨fun x => a (frozen x₀ i₀ x), fun x z y hy => ?_⟩
    have h := ha (frozen x₀ i₀ x) (frozen x₀ i₀ z) (Function.update (fun _ => y₀) i₀ y) (by
      change 0 < ∏ i, W.trans (frozen x₀ i₀ x i) (Function.update (fun _ => y₀) i₀ y i)
      refine Finset.prod_pos fun i _ => ?_
      by_cases hi : i = i₀
      · subst hi
        simpa [frozen] using hy
      · simpa [frozen, Function.update_of_ne hi] using (mem_rowSupport W x₀ y₀).1 hy₀)
    rw [scoreDiff_frozen] at h
    simpa using h
  · rintro ⟨a, ha⟩
    refine ⟨fun x => ∑ i, a (x i), fun x z y hy => ?_⟩
    rw [scoreDiff_word, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ha _ _ _ ((W.nonneg _ _).lt_of_ne' fun h => ?_)
    exact hy.ne' (Finset.prod_eq_zero (Finset.mem_univ i) h)

end Blocking

section Adaptive

/-- Resampling from a kernel that may depend on the received symbol, plus `μ` times the score
constraint, with disagreement measured against a class (named by one of its letters) that may
depend on the received symbol. -/
structure GeneralizedCertificate (W : DMC X Y) (s : X → Y → ℝ) where
  kernel : X → DMC Y Y
  supported (x : X) (y v : Y) : 0 < W.trans x y → W.trans x v = 0 → (kernel x).trans y v = 0
  potential : X → ℝ
  weight : ℝ
  margin : ℝ
  margin_pos : 0 < margin
  guess : X → Y → X
  drift (x : X) (y : Y) (z : X) : 0 < W.trans x y →
    potential z - potential x + margin * classDisagreement s (guess x y) z ≤
      (∑ v, (kernel x).trans y v * scoreDiff s x z v) + weight * scoreDiff s x z y

/-- Domination with a strict gap between distinct classes. -/
def StrictDomination (W : DMC X Y) (s : X → Y → ℝ) : Prop :=
  ∃ a : X → ℝ, ∃ c > 0, ∀ x z y, 0 < W.trans x y →
    scoreDiff s x z y ≤ a z - a x - c * classDisagreement s x z

/-- A kernel that keeps a finite set has a law on that set that is stationary up to `η` for all
functions bounded by `b`. -/
theorem exists_almost_stationary (K : DMC Y Y) (S : Finset Y) (hS : S.Nonempty)
    (hK : ∀ y ∈ S, ∀ v ∉ S, K.trans y v = 0) (b : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ w : Y → ℝ, (∀ y, 0 ≤ w y) ∧ ∑ y, w y = 1 ∧ (∀ y ∉ S, w y = 0) ∧
      ∀ f : Y → ℝ, (∀ y, |f y| ≤ b) →
        ∑ y, w y * ∑ v, K.trans y v * f v ≤ (∑ y, w y * f y) + η := by
  classical
  obtain ⟨y₀, hy₀⟩ := hS
  let ν : ℕ → Y → ℝ := fun j => Nat.rec (fun y => if y = y₀ then 1 else 0)
    (fun _ g v => ∑ y, g y * K.trans y v) j
  have hsucc (j : ℕ) (v : Y) : ν (j + 1) v = ∑ y, ν j y * K.trans y v := rfl
  have hν0 (j : ℕ) : ∀ y, 0 ≤ ν j y := by
    induction j with
    | zero => intro y; change 0 ≤ if y = y₀ then (1 : ℝ) else 0; split_ifs <;> norm_num
    | succ j ih => exact fun v => Finset.sum_nonneg fun y _ => mul_nonneg (ih y) (K.nonneg y v)
  have hpush (j : ℕ) (f : Y → ℝ) :
      ∑ y, ν j y * ∑ v, K.trans y v * f v = ∑ v, ν (j + 1) v * f v := by
    simp_rw [hsucc, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc]
  have hν1 (j : ℕ) : ∑ y, ν j y = 1 := by
    induction j with
    | zero => change ∑ y, (if y = y₀ then (1 : ℝ) else 0) = 1; simp
    | succ j ih =>
      have h := hpush j fun _ => 1
      simp only [mul_one, K.sum_one] at h
      rw [← h, ih]
  have hνS (j : ℕ) : ∀ y ∉ S, ν j y = 0 := by
    induction j with
    | zero =>
      intro y hy
      change (if y = y₀ then (1 : ℝ) else 0) = 0
      refine if_neg ?_
      rintro rfl
      exact hy hy₀
    | succ j ih =>
      refine fun v hv => Finset.sum_eq_zero fun y _ => ?_
      by_cases hy : y ∈ S
      · rw [hK y hy v hv, mul_zero]
      · have h0 : ν j y = 0 := ih y hy
        change ν j y * _ = 0
        rw [h0, zero_mul]
  have hbd (j : ℕ) (f : Y → ℝ) (hf : ∀ y, |f y| ≤ b) : |∑ y, ν j y * f y| ≤ b := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ y, ν j y * b := Finset.sum_le_sum fun y _ => by
          rw [abs_mul, abs_of_nonneg (hν0 j y)]
          exact mul_le_mul_of_nonneg_left (hf y) (hν0 j y)
      _ = b := by rw [← Finset.sum_mul, hν1, one_mul]
  obtain ⟨N, hN⟩ := exists_nat_gt (max (2 * b / η) 0)
  have hNpos : (0 : ℝ) < N := (le_max_right _ _).trans_lt hN
  have hNη : 2 * b ≤ N * η := by
    have := (le_max_left (2 * b / η) 0).trans_lt hN
    rw [div_lt_iff₀ hη] at this
    exact this.le
  let w : Y → ℝ := fun y => 1 / (N : ℝ) * ∑ j ∈ Finset.range N, ν j y
  have hwmean (g : Y → ℝ) :
      ∑ y, w y * g y = 1 / (N : ℝ) * ∑ j ∈ Finset.range N, ∑ y, ν j y * g y := by
    simp only [w, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
  refine ⟨w, fun y => mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => hν0 j y), ?_,
    fun y hy => ?_, fun f hf => ?_⟩
  · have h := hwmean fun _ => 1
    simp only [mul_one, hν1, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    rw [h]
    field_simp
  · simp only [w]
    rw [Finset.sum_eq_zero fun j _ => hνS j y hy, mul_zero]
  · rw [hwmean, hwmean]
    simp_rw [hpush]
    have htel := Finset.sum_range_sub (fun j => ∑ y, ν j y * f y) N
    rw [Finset.sum_sub_distrib] at htel
    have h1 := (abs_le.1 (hbd N f hf)).2
    have h2 := (abs_le.1 (hbd 0 f hf)).1
    have h3 : (∑ j ∈ Finset.range N, ∑ y, ν (j + 1) y * f y) ≤
        (∑ j ∈ Finset.range N, ∑ y, ν j y * f y) + N * η := by linarith
    calc _ ≤ 1 / (N : ℝ) * ((∑ j ∈ Finset.range N, ∑ y, ν j y * f y) + N * η) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by field_simp

theorem classDisagreement_congr (s : X → Y → ℝ) {g x : X} (h : MetricEquivalent s g x) (z : X) :
    classDisagreement s g z = classDisagreement s x z := by
  have h' (hz : MetricEquivalent s g z) : MetricEquivalent s x z :=
    (metricSetoid s).iseqv.trans ((metricSetoid s).iseqv.symm h) hz
  have h'' (hz : MetricEquivalent s x z) : MetricEquivalent s g z :=
    (metricSetoid s).iseqv.trans h hz
  unfold classDisagreement
  by_cases hz : MetricEquivalent s x z
  · rw [if_pos hz, if_pos (h'' hz)]
  · rw [if_neg hz, if_neg fun h3 => hz (h' h3)]

/-- Proposition 5(b). -/
theorem generalizedCertificate_collapse (W : DMC X Y) (s : X → Y → ℝ)
    (G : GeneralizedCertificate W s) :
    Nonempty (DriftCertificate W s) ∨ StrictDomination W s ∨ ∀ x z, MetricEquivalent s x z := by
  classical
  have hself (x : X) (y : Y) : scoreDiff s x x y = 0 := sub_self _
  have hguess (x : X) (y : Y) (hy : 0 < W.trans x y) : MetricEquivalent s (G.guess x y) x := by
    by_contra h
    have h1 := G.drift x y x hy
    have h2 : classDisagreement s (G.guess x y) x = 1 := if_neg h
    simp only [hself, mul_zero, Finset.sum_const_zero, sub_self, h2] at h1
    linarith [G.margin_pos]
  have hdrift (x : X) (y : Y) (z : X) (hy : 0 < W.trans x y) :
      G.potential z - G.potential x + G.margin * classDisagreement s x z ≤
        (∑ v, (G.kernel x).trans y v * scoreDiff s x z v) + G.weight * scoreDiff s x z y := by
    rw [← classDisagreement_congr s (hguess x y hy)]
    exact G.drift x y z hy
  -- averaging over an almost stationary law
  let b : ℝ := ∑ x, ∑ z, ∑ y, |scoreDiff s x z y|
  have hb (x z : X) (y : Y) : |scoreDiff s x z y| ≤ b := by
    refine le_trans ?_ (Finset.single_le_sum (fun x _ => Finset.sum_nonneg fun z _ =>
      Finset.sum_nonneg fun y _ => abs_nonneg _) (Finset.mem_univ x))
    refine le_trans ?_ (Finset.single_le_sum (fun z _ => Finset.sum_nonneg fun y _ =>
      abs_nonneg _) (Finset.mem_univ z))
    exact Finset.single_le_sum (f := fun y => |scoreDiff s x z y|) (fun y _ => abs_nonneg _)
      (Finset.mem_univ y)
  choose w hw0 hw1 hwS hw using fun x => exists_almost_stationary (G.kernel x) (rowSupport W x)
    (rowSupport_nonempty W x) (fun y hy v hv => G.supported x y v ((mem_rowSupport W x y).1 hy)
      (le_antisymm (le_of_not_gt fun h => hv ((mem_rowSupport W x v).2 h)) (W.nonneg x v)))
    b (half_pos G.margin_pos)
  have havg (x z : X) : G.potential z - G.potential x +
      G.margin / 2 * classDisagreement s x z ≤ (1 + G.weight) * ∑ y, w x y * scoreDiff s x z y := by
    have h1 : G.potential z - G.potential x + G.margin * classDisagreement s x z ≤
        (∑ y, w x y * ∑ v, (G.kernel x).trans y v * scoreDiff s x z v) +
          G.weight * ∑ y, w x y * scoreDiff s x z y := by
      calc _ = ∑ y, w x y * (G.potential z - G.potential x +
            G.margin * classDisagreement s x z) := by rw [← Finset.sum_mul, hw1, one_mul]
        _ ≤ ∑ y, w x y * ((∑ v, (G.kernel x).trans y v * scoreDiff s x z v) +
            G.weight * scoreDiff s x z y) := by
          refine Finset.sum_le_sum fun y _ => ?_
          by_cases hy : y ∈ rowSupport W x
          · exact mul_le_mul_of_nonneg_left (hdrift x y z ((mem_rowSupport W x y).1 hy)) (hw0 x y)
          · simp [hwS x y hy]
        _ = _ := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by ring
    by_cases h : MetricEquivalent s x z
    · have hd : classDisagreement s x z = 0 := if_pos h
      have hc : ∑ y, w x y * ∑ v, (G.kernel x).trans y v * scoreDiff s x z v =
          ∑ y, w x y * scoreDiff s x z y := by
        refine Finset.sum_congr rfl fun y _ => ?_
        congr 1
        calc _ = ∑ v, (G.kernel x).trans y v * scoreDiff s x z y :=
              Finset.sum_congr rfl fun v _ => by rw [h v y]
          _ = _ := by rw [← Finset.sum_mul, (G.kernel x).sum_one, one_mul]
      rw [hd, hc] at h1
      rw [hd]
      linarith
    · have hd : classDisagreement s x z = 1 := if_neg h
      have h2 := hw x (scoreDiff s x z) (hb x z)
      rw [hd] at h1 ⊢
      linarith
  have hdis0 (x z : X) : 0 ≤ classDisagreement s x z := by
    unfold classDisagreement; split_ifs <;> norm_num
  rcases lt_trichotomy (1 + G.weight) 0 with hμ | hμ | hμ
  · -- negative total weight: strict domination
    right; left
    refine ⟨fun x => G.potential x / (1 + G.weight), G.margin / -(1 + G.weight),
      div_pos G.margin_pos (neg_pos.2 hμ), fun x z y hy => ?_⟩
    obtain ⟨y', hy', hmax⟩ := (rowSupport W x).exists_max_image (scoreDiff s x z)
      (rowSupport_nonempty W x)
    have h1 := hdrift x y' z ((mem_rowSupport W x y').1 hy')
    have h2 : ∑ v, (G.kernel x).trans y' v * scoreDiff s x z v ≤ scoreDiff s x z y' := by
      calc _ ≤ ∑ v, (G.kernel x).trans y' v * scoreDiff s x z y' := by
            refine Finset.sum_le_sum fun v _ => ?_
            by_cases hv : v ∈ rowSupport W x
            · exact mul_le_mul_of_nonneg_left (hmax v hv) ((G.kernel x).nonneg _ _)
            · rw [G.supported x y' v ((mem_rowSupport W x y').1 hy') (le_antisymm
                (le_of_not_gt fun h => hv ((mem_rowSupport W x v).2 h)) (W.nonneg x v))]
              simp
        _ = _ := by rw [← Finset.sum_mul, (G.kernel x).sum_one, one_mul]
    have h3 := hmax y ((mem_rowSupport W x y).2 hy)
    refine h3.trans ?_
    have h4 : G.potential z / (1 + G.weight) - G.potential x / (1 + G.weight) -
        G.margin / -(1 + G.weight) * classDisagreement s x z =
        (G.potential z - G.potential x + G.margin * classDisagreement s x z) /
          (1 + G.weight) := by
      rw [div_neg]
      ring
    rw [h4, le_div_iff_of_neg hμ]
    linarith
  · right; right
    intro x z
    by_contra h
    have h1 := havg x z
    have h2 := havg z x
    have hd1 : classDisagreement s x z = 1 := if_neg h
    have hd2 : classDisagreement s z x = 1 := if_neg fun h' => h ((metricEquivalent_symm s z x).1 h')
    rw [hμ, zero_mul, hd1] at h1
    rw [hμ, zero_mul, hd2] at h2
    linarith [G.margin_pos]
  · left
    let V : DMC X Y := ⟨w, hw0, hw1⟩
    refine ⟨⟨V, fun x y h => hwS x y fun hy => ((mem_rowSupport W x y).1 hy).ne' h,
      fun x => G.potential x / (1 + G.weight), G.margin / 2 / (1 + G.weight),
      div_pos (half_pos G.margin_pos) hμ, fun x z => ?_⟩⟩
    have h := havg x z
    have h4 : G.potential z / (1 + G.weight) - G.potential x / (1 + G.weight) +
        G.margin / 2 / (1 + G.weight) * classDisagreement s x z =
        (G.potential z - G.potential x + G.margin / 2 * classDisagreement s x z) /
          (1 + G.weight) := by ring
    rw [h4, div_le_iff₀ hμ]
    exact h.trans_eq (mul_comm _ _)

theorem StrictDomination.domination {W : DMC X Y} {s : X → Y → ℝ} (h : StrictDomination W s) :
    Domination W s := by
  obtain ⟨a, c, hc, ha⟩ := h
  refine ⟨a, fun x z y hy => (ha x z y hy).trans ?_⟩
  have : 0 ≤ classDisagreement s x z := by unfold classDisagreement; split_ifs <;> norm_num
  nlinarith

end Adaptive

/-- Example 1: no certificate, no domination and no generalized certificate at any block
length. -/
theorem sparseExample_all_blocks (W : DMC (Fin 3) (Fin 3))
    (h₀ : ∀ y, 0 < W.trans 0 y ↔ y ≠ 2) (h₁ : ∀ y, 0 < W.trans 1 y ↔ y ≠ 2)
    (h₂ : ∀ y, 0 < W.trans 2 y ↔ y = 2) {k : ℕ} (hk : 1 ≤ k) :
    IsEmpty (DriftCertificate (W.power k) (wordScore sparseExampleScore)) ∧
      ¬ Domination (W.power k) (wordScore sparseExampleScore) ∧
      IsEmpty (GeneralizedCertificate (W.power k) (wordScore sparseExampleScore)) := by
  obtain ⟨hclass, hcert, hdom⟩ := sparseExample_obstructions W h₀ h₁ h₂
  have hc : ¬ Nonempty (DriftCertificate (W.power k) (wordScore sparseExampleScore)) :=
    fun h => hcert ((blockCertificate_iff W _ hk).1 h)
  have hd : ¬ Domination (W.power k) (wordScore sparseExampleScore) :=
    fun h => hdom ((blockDomination_iff W _ hk).1 h)
  refine ⟨not_nonempty_iff.1 hc, hd, ⟨fun G => ?_⟩⟩
  rcases generalizedCertificate_collapse _ _ G with h | h | h
  · exact hc h
  · exact hd h.domination
  · refine hclass 0 1 (by decide) fun y v => ?_
    let i₀ : Fin k := ⟨0, hk⟩
    simpa only [scoreDiff_frozen] using
      h (frozen 0 i₀ 0) (frozen 0 i₀ 1) (fun _ => y) fun _ => v

end InfoTheory.PaperProofs.MismatchMultiletterLM
