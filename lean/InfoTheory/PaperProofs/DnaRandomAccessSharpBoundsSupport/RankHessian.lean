import InfoTheory.PaperProofs.DnaRandomAccessSharpBoundsSupport.PoissonAllK
import InfoTheory.PaperProofs.DnaRandomAccessSharpBoundsSupport.SubspaceMobiusAndProj
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Directional derivatives by finite subspace transforms. A null arrival makes no
contribution to the off-state rates. Signed rate directions allow correlated
variations of the two Poisson clocks, including the Taylor segment. -/

noncomputable section
namespace InfoTheory.PaperProofs.DnaRandomAccessSharpBounds
open Finset Classical

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k : ℕ}

local notation "Space" => Submodule F (Fin k → F)
local notation "Line" => ProjLine F k

/-- Total rate of arrivals outside a subspace. -/
def outside (b : Line → ℝ) (U : Space) : ℝ := ∑ L with ¬ L.1 ≤ U, b L

/-- The finite inverse transform of the Poisson avoidance probabilities. -/
def spanLaw (b : Line → ℝ) (V : Space) : ℝ :=
  ∑ U with U ≤ V, mobiusSub (Fintype.card F) U V * Real.exp (-outside b U)

lemma spanLaw_cumulative (b : Line → ℝ) (V : Space) :
    ∑ W with W ≤ V, spanLaw b W = Real.exp (-outside b V) := by
  unfold spanLaw
  simp_rw [sum_filter]
  have he : ∀ W : Space,
      (if W ≤ V then ∑ U, if U ≤ W then mobiusSub (Fintype.card F) U W * Real.exp (-outside b U)
        else 0 else 0) =
      ∑ U, (if U ≤ W ∧ W ≤ V then mobiusSub (Fintype.card F) U W else 0) *
        Real.exp (-outside b U) := by
    intro W
    by_cases h : W ≤ V <;> simp [h, ite_mul]
  simp_rw [he]
  rw [sum_comm]
  have hf : ∀ U : Space, (∑ W, (if U ≤ W ∧ W ≤ V then mobiusSub (Fintype.card F) U W else 0) *
      Real.exp (-outside b U)) = if U = V then Real.exp (-outside b V) else 0 := by
    intro U
    rw [← sum_mul, ← sum_filter]
    by_cases h : U ≤ V
    · rw [sum_mobiusSub_left h]
      by_cases e : U = V <;> simp [e]
    · have hh : ∀ W : Space, ¬ (U ≤ W ∧ W ≤ V) := fun W hW => h (hW.1.trans hW.2)
      simp [hh, ne_of_not_le h]
  simp_rw [hf]
  simp

/-- The independent Poisson law is uniquely specified by its avoidance probabilities. -/
theorem spanLaw_unique (b : Line → ℝ) (p : Space → ℝ)
    (hp : ∀ V, ∑ W with W ≤ V, p W = Real.exp (-outside b V)) (V : Space) :
    p V = spanLaw b V := by
  let s := univ.filter (fun W : Space => W ≤ V)
  have hm : V ∈ s := mem_filter.mpr ⟨mem_univ _, le_rfl⟩
  have he : ∑ W ∈ s.erase V, p W = ∑ W ∈ s.erase V, spanLaw b W := by
    apply sum_congr rfl
    intro W hW
    have hh := mem_erase.mp hW
    have hl := (mem_filter.mp hh.2).2
    exact spanLaw_unique b p hp W
  have h : ∑ W ∈ s, p W = ∑ W ∈ s, spanLaw b W := (hp V).trans (spanLaw_cumulative b V).symm
  rw [← add_sum_erase _ _ hm, ← add_sum_erase s (spanLaw b) hm, he] at h
  exact add_right_cancel h
termination_by Module.finrank F V
decreasing_by
  exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hl hh.1)

def spanMean (b : Line → ℝ) (f : Space → ℝ) : ℝ := ∑ V, spanLaw b V * f V

def addLine (v : Line → ℝ) (f : Space → ℝ) (V : Space) : ℝ :=
  ∑ L, v L * (f (V ⊔ L.1) - f V)

/-- Forward equation tested against the principal ideal of V. -/
lemma spanLaw_derivative_sum (b v : Line → ℝ) (V : Space) :
    (∑ W with W ≤ V, ∑ L, v L *
      ((∑ U : Space with U ⊔ L.1 = W, spanLaw b U) - spanLaw b W)) =
    Real.exp (-outside b V) * (-outside v V) := by
  rw [sum_comm]
  simp_rw [← mul_sum, sum_sub_distrib, sum_fiberwise_eq_sum_filter, spanLaw_cumulative]
  rw [mul_neg, ← neg_mul]
  conv_rhs => arg 2; unfold outside; rw [sum_filter]
  rw [mul_sum]
  apply sum_congr rfl
  intro L _
  by_cases h : L.1 ≤ V
  · have he : (univ.filter fun U : Space => U ⊔ L.1 ∈ univ.filter fun W => W ≤ V) =
        univ.filter fun U => U ≤ V := by ext; simp [sup_le_iff, h]
    rw [he, spanLaw_cumulative]
    simp [h, outside]
  · simp [sup_le_iff, h]
    ring

def spanFlux (b v : Line → ℝ) (W : Space) : ℝ :=
  ∑ L, v L * ((∑ U : Space with U ⊔ L.1 = W, spanLaw b U) - spanLaw b W)

theorem spanLaw_derivative (c : ℝ → Line → ℝ) (v : Line → ℝ) (t : ℝ)
    (h : ∀ L, HasDerivAt (fun x => c x L) (v L) t) (V : Space) :
    HasDerivAt (fun x => spanLaw (c x) V) (spanFlux (c t) v V) t := by
  let s := univ.filter (fun U : Space => U ≤ V)
  have hm : V ∈ s := mem_filter.mpr ⟨mem_univ _, le_rfl⟩
  have ha : HasDerivAt (fun x => ∑ W ∈ s, spanLaw (c x) W)
      (∑ W ∈ s, spanFlux (c t) v W) t := by
    simp only [s, spanFlux, spanLaw_cumulative, spanLaw_derivative_sum]
    have he : HasDerivAt (fun x => outside (c x) V) (outside v V) t :=
      HasDerivAt.fun_sum (A := fun L x => c x L) (A' := v) fun L _ => h L
    exact he.neg.exp
  have hb : HasDerivAt (fun x => ∑ W ∈ s.erase V, spanLaw (c x) W)
      (∑ W ∈ s.erase V, spanFlux (c t) v W) t := by
    apply HasDerivAt.fun_sum (A := fun W x => spanLaw (c x) W) (A' := spanFlux (c t) v)
    intro W hW
    have hh := mem_erase.mp hW
    have hl := (mem_filter.mp hh.2).2
    exact spanLaw_derivative c v t h W
  simpa only [sum_erase_eq_sub hm, sub_sub_cancel] using ha.fun_sub hb
termination_by Module.finrank F V
decreasing_by
  exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hl hh.1)

theorem spanMean_derivative (c : ℝ → Line → ℝ) (v : Line → ℝ) (t : ℝ)
    (h : ∀ L, HasDerivAt (fun x => c x L) (v L) t) (f : Space → ℝ) :
    HasDerivAt (fun x => spanMean (c x) f) (spanMean (c t) (addLine v f)) t := by
  have ha := HasDerivAt.fun_sum (u := univ) (A := fun W x => spanLaw (c x) W * f W)
    (A' := fun W => spanFlux (c t) v W * f W) fun W _ =>
      (spanLaw_derivative c v t h W).mul_const (f W)
  convert ha using 1
  · rfl
  unfold spanMean addLine spanFlux
  simp_rw [sum_mul, mul_sum]
  rw [sum_comm, sum_comm (f := fun W L => v L *
    ((∑ U : Space with U ⊔ L.1 = W, spanLaw (c t) U) - spanLaw (c t) W) * f W)]
  apply sum_congr rfl
  intro L _
  have he : ∑ W : Space, (∑ U : Space with U ⊔ L.1 = W, spanLaw (c t) U) * f W =
      ∑ U : Space, spanLaw (c t) U * f (U ⊔ L.1) := by
    simp_rw [sum_mul]
    rw [← sum_fiberwise univ (fun U : Space => U ⊔ L.1)
      (fun U => spanLaw (c t) U * f (U ⊔ L.1))]
    exact sum_congr rfl fun W _ => sum_congr rfl fun U hu => by rw [(mem_filter.mp hu).2]
  simp_rw [mul_assoc (v L), mul_left_comm _ (v L), ← mul_sum]
  simp_rw [sub_mul, mul_sub, sum_sub_distrib, he]
def rankStat (V : Space) : ℝ := Module.finrank F V

omit [DecidableEq F] in
lemma addLine_rank (v : Line → ℝ) (V : Space) :
    addLine v rankStat V = outside v V := by
  unfold addLine outside
  rw [sum_filter]
  apply sum_congr rfl
  intro L _
  by_cases h : L.1 ≤ V
  · simp [h]
  · have he := (sup_line_isSubspaceCover (le_top : V ≤ ⊤) le_top h).1.2
    simp [rankStat, h, ← he]

def quotientMass (v : Line → ℝ) (V W : Space) : ℝ :=
  ∑ L with V ⊔ L.1 = W, v L

omit [DecidableEq F] in
lemma outside_drop (v : Line → ℝ) (V : Space) (L : Line) (h : ¬ L.1 ≤ V) :
    outside v (V ⊔ L.1) - outside v V = - quotientMass v V (V ⊔ L.1) := by
  unfold outside quotientMass
  simp_rw [sum_filter, ← sum_sub_distrib, ← sum_neg_distrib]
  apply sum_congr rfl
  intro K _
  by_cases hx : K.1 ≤ V
  · simp [hx, h, hx.trans (le_sup_left : V ≤ V ⊔ L.1)]
  by_cases hy : K.1 ≤ V ⊔ L.1
  · have he := (sup_line_isSubspaceCover (le_top : V ≤ ⊤) le_top h).1.2
    have he' := (sup_line_isSubspaceCover (le_top : V ≤ ⊤) le_top hx).1.2
    have heq := Submodule.eq_of_le_of_finrank_eq (sup_le le_sup_left hy) (he'.symm.trans he)
    simp [hy, hx, heq]
  · have hne : V ⊔ K.1 ≠ V ⊔ L.1 := fun e => hy (e ▸ (le_sup_right : K.1 ≤ V ⊔ K.1))
    simp [hy, hx, hne]

omit [DecidableEq F] in
/-- The quotient lines are represented by their inverse images, the covers of V.
Only such covers have nonzero mass among W different from V. -/
theorem rank_generator_gram (v w : Line → ℝ) (V : Space) :
    addLine v (addLine w rankStat) V =
      - ∑ W : Space with W ≠ V, quotientMass v V W * quotientMass w V W := by
  unfold addLine
  change ∑ L, v L * (addLine w rankStat (V ⊔ L.1) - addLine w rankStat V) = _
  simp_rw [addLine_rank]
  rw [← sum_fiberwise univ (fun L : Line => V ⊔ L.1)
    (fun L => v L * (outside w (V ⊔ L.1) - outside w V)), sum_filter, ← sum_neg_distrib]
  apply sum_congr rfl
  intro W _
  by_cases e : W = V
  · rw [ite_eq_right (not_not.mpr e), neg_zero]
    apply sum_eq_zero
    intro L hL
    rw [(mem_filter.mp hL).2, e, sub_self, mul_zero]
  rw [ite_eq_left e, ← mul_neg]
  unfold quotientMass
  rw [sum_mul]
  apply sum_congr rfl
  intro L hL
  have he := (mem_filter.mp hL).2
  have hh : ¬ L.1 ≤ V := fun h => e (he.symm.trans (sup_eq_left.mpr h))
  rw [outside_drop w V L hh, he]
  rfl

/-- Boolean activity of independent Poisson line counts. -/
def activeSpan (a : Line → Bool) : Space := ⨆ L, if a L then L.1 else ⊥
def activeWeight (b : Line → ℝ) (L : Line) (a : Bool) : ℝ :=
  if a then 1 - Real.exp (-b L) else Real.exp (-b L)

theorem spanLaw_activity (b : Line → ℝ) (V : Space) :
    spanLaw b V = ∑ a : Line → Bool with activeSpan a = V, ∏ L, activeWeight b L (a L) := by
  symm
  apply spanLaw_unique b (fun W => ∑ a : Line → Bool with activeSpan a = W,
    ∏ L, activeWeight b L (a L))
  intro U
  rw [sum_fiberwise_eq_sum_filter]
  let s := fun L : Line => univ.filter fun a : Bool => (if a then L.1 else ⊥) ≤ U
  have he : (univ.filter fun a : Line → Bool => activeSpan a ∈ univ.filter fun W => W ≤ U) =
      Fintype.piFinset s := by
    ext a
    simp [activeSpan, Fintype.mem_piFinset, s, iSup_le_iff]
  rw [he, ← prod_univ_sum s (activeWeight b), outside, ← sum_neg_distrib, Real.exp_sum, prod_filter]
  apply prod_congr rfl
  intro L _
  by_cases h : L.1 ≤ U <;> simp [s, sum_filter, h, activeWeight]

theorem spanLaw_nonneg (b : Line → ℝ) (hb : ∀ L, 0 ≤ b L) (V : Space) :
    0 ≤ spanLaw b V := by
  rw [spanLaw_activity]
  refine sum_nonneg fun a _ => prod_nonneg fun L _ => ?_
  unfold activeWeight
  split
  · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hb L)))
  · exact (Real.exp_pos _).le

theorem rank_hessian (c : ℝ → Line → ℝ) (v w : Line → ℝ) (t : ℝ)
    (h : ∀ L, HasDerivAt (fun x => c x L) (v L) t) :
    HasDerivAt (fun x => spanMean (c x) (addLine w rankStat))
      (spanMean (c t) (fun V =>
        - ∑ W : Space with W ≠ V, quotientMass v V W * quotientMass w V W)) t := by
  simpa only [show addLine v (addLine w (rankStat (k := k) (F := F))) =
    (fun V => - ∑ W : Space with W ≠ V, quotientMass v V W * quotientMass w V W) from
      funext (rank_generator_gram v w)] using spanMean_derivative c v t h (addLine w rankStat)

theorem rank_hessian_nonpos (b v : Line → ℝ) (hb : ∀ L, 0 ≤ b L) :
    spanMean b (addLine v (addLine v rankStat)) ≤ 0 := by
  unfold spanMean
  apply sum_nonpos
  intro V _
  rw [rank_generator_gram]
  exact mul_nonpos_of_nonneg_of_nonpos (spanLaw_nonneg b hb V)
    (neg_nonpos.mpr (sum_nonneg fun _ _ => mul_self_nonneg _))

/-- Span rates along the segment between two independent Poisson inputs.
The source law may have missing line mass, corresponding to zero columns. -/
def segmentRate (p q : Line → ℝ) (x y t : ℝ) (L : Line) : ℝ :=
  (k : ℝ) * ((1 - t) * x * p L + t * y * q L)

def segmentSlope (p q : Line → ℝ) (x y : ℝ) (L : Line) : ℝ :=
  (k : ℝ) * (y * q L - x * p L)

omit [Fintype F] [DecidableEq F] in
lemma segment_derivative (p q : Line → ℝ) (x y t : ℝ) (L : Line) :
    HasDerivAt (fun s => segmentRate p q x y s L) (segmentSlope p q x y L) t := by
  have h := (hasDerivAt_id' t)
  have h1 := ((h.const_sub 1).mul_const x).mul_const (p L)
  have h2 := (h.mul_const y).mul_const (q L)
  convert (h1.fun_add h2).const_mul (k : ℝ) using 1
  · rfl
  · unfold segmentSlope
    ring

def rankRemainder (p q : Line → ℝ) (x y : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (1 - t) * ((k : ℝ) * spanMean (segmentRate p q x y t)
    (fun V => ∑ W : Space with W ≠ V, (x * quotientMass p V W - y * quotientMass q V W)^2))

theorem rankRemainder_nonneg (p q : Line → ℝ) (x y : ℝ)
    (hp : ∀ L, 0 ≤ p L) (hq : ∀ L, 0 ≤ q L) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ rankRemainder p q x y := by
  apply intervalIntegral.integral_nonneg zero_le_one
  intro t ht
  have ht0 := ht.1
  have ht1 := sub_nonneg.mpr ht.2
  refine mul_nonneg ht1 (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun V _ =>
    mul_nonneg (spanLaw_nonneg _ ?_ V) (sum_nonneg fun W _ => sq_nonneg _)))
  intro L
  unfold segmentRate
  have h1 := hp L
  have h2 := hq L
  positivity

omit [DecidableEq F] in
theorem rank_segment_second (p q : Line → ℝ) (x y : ℝ) (b : Line → ℝ) (hk : 0 < k) :
    -(spanMean b (addLine (segmentSlope p q x y) (addLine (segmentSlope p q x y) rankStat)) /
       (k : ℝ)) =
    (k : ℝ) * spanMean b
      (fun V => ∑ W : Space with W ≠ V, (x * quotientMass p V W - y * quotientMass q V W)^2) := by
  have h0 : (k : ℝ) ≠ 0 := by positivity
  have he : ∀ V W, quotientMass (segmentSlope p q x y) V W =
      (k : ℝ) * (y * quotientMass q V W - x * quotientMass p V W) := by
    intro V W
    unfold quotientMass segmentSlope
    simp_rw [← mul_sum, sum_sub_distrib, ← mul_sum]
  unfold spanMean
  rw [sum_div, ← sum_neg_distrib, mul_sum]
  apply sum_congr rfl
  intro V _
  rw [rank_generator_gram, mul_neg, neg_div, neg_neg, mul_sum, sum_div,
      mul_sum, mul_sum]
  apply sum_congr rfl
  intro W _
  rw [he]
  field_simp
  ring

/-- Taylor's formula for the normalized expected rank on the actual Poisson segment. -/
theorem poisson_rank_taylor (p q : Line → ℝ) (x y : ℝ) (hk : 0 < k) :
    spanMean (segmentRate p q x y 1) rankStat / (k : ℝ) =
      spanMean (segmentRate p q x y 0) rankStat / (k : ℝ) +
      spanMean (segmentRate p q x y 0) (addLine (segmentSlope p q x y) rankStat) / (k : ℝ) -
      rankRemainder p q x y := by
  let c := segmentRate p q x y
  let v := segmentSlope p q x y
  let m (f : Space → ℝ) (t : ℝ) := spanMean (c t) f / (k : ℝ)
  have hd : ∀ f t, HasDerivAt (m f) (m (addLine v f) t) t := fun f t =>
    (spanMean_derivative c v t (segment_derivative p q x y t) f).div_const _
  have hc : Continuous (m (addLine v (addLine v rankStat))) :=
    continuous_iff_continuousAt.mpr fun t => (hd _ t).continuousAt
  have ha := lem_pi4_taylor_remainder (f := m rankStat) (f' := m (addLine v rankStat))
    (f'' := m (addLine v (addLine v rankStat))) (fun t _ => hd _ t) (fun t _ => hd _ t)
    (hc.intervalIntegrable _ _)
  simp only [m, c, v, rank_segment_second p q x y _ hk] at ha
  exact ha

end InfoTheory.PaperProofs.DnaRandomAccessSharpBounds
