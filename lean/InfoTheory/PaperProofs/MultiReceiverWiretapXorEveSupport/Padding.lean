import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.Span

/-! Explicit strictly positive approximation in row TV using additional Eve symbols. -/
noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve
open Finset
variable {X Z : Type} [Fintype X] [Fintype Z]

def RationalRows (W : DMC X Z) := ∀ x z, ∃ q : ℚ, W.trans x z = q
def PositiveRows (W : DMC X Z) := ∀ x z, 0 < W.trans x z
def rows (W : DMC X Z) (x : X) : ProbDist Z := ⟨W.trans x,W.nonneg x,W.sum_one x⟩

structure Weight where
  t : ℚ
  pos : 0 < t
  le : t ≤ 1

theorem Weight.real_pos (r : Weight) : 0 < (r.t : ℝ) := by exact_mod_cast r.pos

theorem Weight.real_le (r : Weight) : (r.t : ℝ) ≤ 1 := by exact_mod_cast r.le

def blend (W U : DMC X Z) (r : Weight) : DMC X Z where
  trans x z := (1 - r.t) * W.trans x z + r.t * U.trans x z
  nonneg x z := add_nonneg (mul_nonneg (sub_nonneg.mpr r.real_le) (W.nonneg x z))
    (mul_nonneg r.real_pos.le (U.nonneg x z))
  sum_one x := by simp [sum_add_distrib, ← mul_sum, W.sum_one, U.sum_one]

theorem blend_pos (W U : DMC X Z) (r : Weight) (h : PositiveRows U) :
    PositiveRows (blend W U r) :=
  fun x z => add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr r.real_le) (W.nonneg x z))
    (mul_pos r.real_pos (h x z))

theorem blend_rat (W U : DMC X Z) (r : Weight) (h : RationalRows W) (g : RationalRows U) :
    RationalRows (blend W U r) := by
  intro x z
  obtain ⟨a,ha⟩ := h x z
  obtain ⟨b,hb⟩ := g x z
  exact ⟨(1-r.t)*a+r.t*b, by simp [blend,ha,hb]⟩

theorem blend_tv (W U : DMC X Z) (r : Weight) (x : X) :
    tvDistance (rows W x) (rows (blend W U r) x) ≤ r.t := by
  unfold tvDistance
  refine le_trans (b := (1/2 : ℝ) * ∑ z, (r.t : ℝ) * (W.trans x z + U.trans x z))
    (mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => ?_) (by norm_num)) ?_
  · change |W.trans x z - ((1 - (r.t : ℝ))*W.trans x z + r.t * U.trans x z)| ≤ _
    rw [show W.trans x z - ((1 - (r.t : ℝ))*W.trans x z + r.t * U.trans x z) =
      r.t * (W.trans x z - U.trans x z) by ring, abs_mul, abs_of_pos r.real_pos]
    exact mul_le_mul_of_nonneg_left (abs_sub_le_iff.mpr ⟨by linarith [U.nonneg x z],
      by linarith [W.nonneg x z]⟩) r.real_pos.le
  rw [← mul_sum, sum_add_distrib, W.sum_one, U.sum_one]
  exact le_of_eq (by ring)

abbrev Pad (X Z : Type) := Z ⊕ Option (X ⊕ X × X)

def pad (E : DMC X Z) : DMC X (Pad X Z) where
  trans x := Sum.elim (E.trans x) (fun _ => 0)
  nonneg x z := by cases z with
                   | inl i => exact E.nonneg x i
                   | inr i => exact le_rfl
  sum_one x := by simp [Fintype.sum_sum_type, E.sum_one]

theorem pad_rat (E : DMC X Z) (h : RationalRows E) : RationalRows (pad E) := by
  rintro x (z|z)
  · exact h x z
  · exact ⟨0,by simp [pad]⟩

variable [DecidableEq X]

def signal (x : X) : Pad X Z → ℝ
  | .inr (some (.inl i)) => atom i x
  | .inr (some (.inr (i,j))) => atom i x + atom j x
  | _ => 0

def den (X Z : Type) [Fintype X] [Fintype Z] :=
  Fintype.card (Pad X Z) + 1 + 2 * Fintype.card X

omit [DecidableEq X] in
theorem den_pos : 0 < (den X Z : ℝ) := by unfold den; positivity

omit [Fintype X] [Fintype Z] in
theorem signal_nn (x : X) (z : Pad X Z) : 0 ≤ signal x z := by
  unfold signal
  split <;> simp [atom] <;> split_ifs <;> norm_num

def probe (X Z : Type) [Fintype X] [Fintype Z] [DecidableEq X] : DMC X (Pad X Z) where
  trans x z := (1 + signal x z) / den X Z
  nonneg x z := div_nonneg (add_nonneg zero_le_one (signal_nn x z)) den_pos.le
  sum_one x := by
    rw [← sum_div, div_eq_iff den_pos.ne', one_mul, sum_add_distrib]
    have h : ∑ z : Pad X Z, signal x z = 1 + 2 * (Fintype.card X : ℝ) := by
      simp only [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_prod_type, signal,
        sum_add_distrib]
      simp [atom]
      ring
    rw [h]
    simp [den]
    ring

theorem probe_pos : PositiveRows (probe X Z) := by
  intro x z
  exact div_pos (add_pos_of_pos_of_nonneg one_pos (signal_nn x z)) den_pos

theorem probe_rat : RationalRows (probe X Z) := by
  intro x z
  have h : ∃ n : ℕ, signal x z = n := by
    unfold signal atom
    split <;> (try split_ifs) <;> first | (use 0; norm_num; done) | (use 1; norm_num; done) | (use 2; norm_num)
  obtain ⟨n,hn⟩ := h
  exact ⟨(1+n : ℚ) / den X Z, by simp [probe, hn]⟩

def approxEve (E : DMC X Z) (r : Weight) := blend (pad E) (probe X Z) r

theorem approx_span (E : DMC X Z) (r : Weight) :
    QuadraticSpan (columns (approxEve E r)) := by
  apply shifted_span (div_pos r.real_pos (den_pos (X := X) (Z := Z))).ne'
    (fun _ => (r.t : ℝ) / den X Z)
  · refine ⟨.inr none,?_⟩
    funext x
    simp [columns, approxEve, blend, pad, probe, signal, div_eq_mul_inv]
  · intro i
    refine ⟨.inr (some (.inl i)),?_⟩
    funext x
    simp [columns, approxEve, blend, pad, probe, signal]
    ring
  intro i j
  refine ⟨.inr (some (.inr (i,j))),?_⟩
  funext x
  simp [columns, approxEve, blend, pad, probe, signal]
  ring

theorem positive_eve (E : DMC X Z) (h : RationalRows E) (r : Weight) :
    RationalRows (approxEve E r) ∧ PositiveRows (approxEve E r) ∧
    QuadraticSpan (columns (approxEve E r)) ∧
    ∀ x, tvDistance (rows (pad E) x) (rows (approxEve E r) x) ≤ r.t :=
  ⟨blend_rat _ _ _ (pad_rat E h) probe_rat, blend_pos _ _ _ probe_pos, approx_span E r,
    blend_tv _ _ _⟩

omit [DecidableEq X] in
def flat (X Z : Type) [Fintype X] [Fintype Z] [Nonempty Z] : DMC X Z :=
  ⟨fun _ => ProbDist.uniform.pmf, fun _ => ProbDist.uniform.nonneg,
    fun _ => ProbDist.uniform.sum_one⟩

omit [DecidableEq X] in
theorem positive_receiver [Nonempty Z] (W : DMC X Z) (h : RationalRows W) (r : Weight) :
    RationalRows (blend W (flat X Z) r) ∧ PositiveRows (blend W (flat X Z) r) ∧
    ∀ x, tvDistance (rows W x) (rows (blend W (flat X Z) r) x) ≤ r.t := by
  refine ⟨blend_rat _ _ _ h ?_,blend_pos _ _ _ ?_,blend_tv _ _ _⟩
  · exact fun _ _ => ⟨(1 : ℚ) / Fintype.card Z, by simp [flat, ProbDist.uniform]⟩
  intro x z
  change 0 < (1 : ℝ) / Fintype.card Z
  positivity

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve
