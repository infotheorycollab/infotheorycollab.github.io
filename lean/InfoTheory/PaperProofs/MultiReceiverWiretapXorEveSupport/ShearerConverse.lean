import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.ShearerViews

/-! A finite-block converse, retaining the full prefix penalty instead of a Fano remainder. -/
noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Shearer
open Bridge

variable {Ω A B C D G : Type} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]
  [Fintype D] [Fintype G] {n : ℕ}

variable [Nonempty G]

def equivocation (P : ProbDist Ω) (m : Ω → A) (L : Latin G) (x y : Ω → Word G n)
    (p : StateLaw) : ℝ :=
  ∑ s, (iidDist p n).pmf s * given P m (obs L x y s)

theorem average_const (P : ProbDist Ω) (c : ℝ) : ∑ w, P.pmf w * c = c := by
  rw [← Finset.sum_mul, P.sum_one, one_mul]

theorem equivocation_le (P : ProbDist Ω) (m : Ω → A) (L : Latin G) (x y : Ω → Word G n)
    (p : StateLaw) : equivocation P m L x y p ≤ H P m := by
  refine le_trans ?_ ((average_const (iidDist p n) (H P m)).le)
  apply Finset.sum_le_sum
  intro s _
  apply mul_le_mul_of_nonneg_left _ ((iidDist p n).nonneg s)
  rw [← given_unit P m]
  exact given_le P m (fun _ _ _ => rfl)

theorem equivocation_add (P : ProbDist Ω) (m : Ω → A) (L : Latin G) (x y : Ω → Word G n)
    (p : StateLaw) :
    equivocation P m L x y p + (∑ s, (iidDist p n).pmf s * H P (obs L x y s)) ≤
      H P (pair m (pair x y)) := by
  unfold equivocation
  rw [← Finset.sum_add_distrib]
  refine le_trans ?_ (average_const (iidDist p n) _).le
  apply Finset.sum_le_sum
  intro s _
  rw [← mul_add, given, sub_add_cancel]
  apply mul_le_mul_of_nonneg_left _ ((iidDist p n).nonneg s)
  apply H_le
  simp only [pair, Prod.mk.injEq]
  rintro i j ⟨a,b,c⟩
  exact ⟨a, by funext k; simp [obs, b, c]⟩

def factor (p : StateLaw) := (1 + p.pmf 0) / (1 + p.pmf 0 + min (p.pmf 1 + p.pmf 2) (p.pmf 3))

theorem elimination (p : StateLaw) (r j w q d : ℝ)
    (hd : 0 ≤ d) (hj : j ≤ 2 * q - r + d)
    (h : r + (p.pmf 1 + p.pmf 2) * j + (p.pmf 3 - (p.pmf 1 + p.pmf 2)) * w ≤ j - d)
    (hw : w ≤ q) (hjw : j ≤ q + w) : r ≤ factor p * q := by
  have h0 := p.nonneg 0
  have a := add_nonneg (p.nonneg 1) (p.nonneg 2)
  have b := p.nonneg 3
  have t := weights p
  have ha : 0 ≤ 1 - (p.pmf 1 + p.pmf 2) := by linarith
  have hb : 0 ≤ 1 - p.pmf 3 := by linarith
  unfold factor
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  rcases le_total (p.pmf 1 + p.pmf 2) (p.pmf 3) with h₁|h₁
  · rw [min_eq_left h₁]
    linarith only [h, mul_le_mul_of_nonneg_left hj hb,
      mul_le_mul_of_nonneg_left hjw (sub_nonneg.mpr h₁), mul_nonneg b hd,
      congrArg (fun v => v * q) t, congrArg (fun v => v * r) t]
  · rw [min_eq_right h₁]
    linarith only [h, mul_le_mul_of_nonneg_left hj ha,
      mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr h₁), mul_nonneg a hd,
      congrArg (fun v => v * q) t, congrArg (fun v => v * r) t]

theorem block_converse (P : ProbDist Ω) (m : Ω → A) (L : Latin G) (x y : Ω → Word G n)
    (p : StateLaw) :
    equivocation P m L x y p - max (given P m x) (given P m y) ≤
      factor p * (n * log2 (Fintype.card G)) := by
  let d := max (given P m x) (given P m y)
  have f : given P m (pair x y) ≤ given P m x :=
    given_le P m (fun _ _ e => congrArg Prod.fst e)
  have g : given P m x ≤ d := le_max_left _ _
  have k : given P m y ≤ d := le_max_right _ _
  apply elimination p _ (H P (pair x y)) (H P (total L x y)) _ (d - given P m (pair x y))
  · exact sub_nonneg.mpr (f.trans g)
  · have a : H P (pair m (pair x y)) + H P m ≤ H P (pair m x) + H P (pair m y) := by
      apply H_sub <;> simp only [pair, Prod.mk.injEq]
      · exact fun _ _ e => e.1
      · exact fun _ _ e => e.1
      · exact fun _ _ a b => ⟨a.1, a.2, b.2⟩
    change H P (pair x y) ≤ _ - (_ - d) + _
    unfold given at g k ⊢
    linarith only [g, k, a, H_word P x, H_word P y, equivocation_le P m L x y p]
  · change _ - d + _ + _ ≤ _
    rw [given]
    linarith only [equivocation_add P m L x y p, entropy_lower P L x y p]
  · exact H_word P _
  · rw [← pair_total P L x y]
    exact (H_add P (x := x) (y := total L x y) fun _ _ a b => Prod.ext a b).trans
      (add_le_add (H_word P x) le_rfl)

theorem symmetric (p : StateLaw) (h : p.pmf 1 = p.pmf 2) (hpos : 0 < p.pmf 1) :
    factor p < 1 - p.pmf 1 ↔ p.pmf 1 < 1 - Real.sqrt ((1 + p.pmf 0) / 2) := by
  have t := weights p
  have h0 := p.nonneg 0
  have h3 := p.nonneg 3
  rw [← h] at t
  have u : 0 ≤ 1 - p.pmf 1 := by linarith
  have e : p.pmf 1 < 1 - Real.sqrt ((1 + p.pmf 0) / 2) ↔
      (1 + p.pmf 0) / 2 < (1 - p.pmf 1)^2 := by
    rw [lt_sub_comm, Real.sqrt_lt' (by linarith : 0 < 1 - p.pmf 1)]
  rw [e, factor, ← h, div_lt_iff₀ (by positivity)]
  rcases le_total (p.pmf 1 + p.pmf 1) (p.pmf 3) with a|a
  · rw [min_eq_left a]
    constructor
    · intro _
      nlinarith [sq_pos_of_pos hpos]
    · intro _
      nlinarith [mul_pos hpos (show 0 < p.pmf 3 by linarith)]
  · rw [min_eq_right a]
    constructor <;> intro b <;> nlinarith [congrArg (fun x => x * p.pmf 1) t]

run_cmd do
  for result in #[``average_const, ``equivocation_le, ``equivocation_add, ``elimination, ``block_converse, ``symmetric] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Shearer
