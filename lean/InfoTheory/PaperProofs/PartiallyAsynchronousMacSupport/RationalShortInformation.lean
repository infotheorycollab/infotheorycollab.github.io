import Lean.Util.CollectAxioms
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.RationalShortJoint
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.RationalInformation

/-! Outward rational bounds for the information functionals of a short-block code. -/

open InfoTheory

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

variable {X₁ X₂ Y : Type} [Fintype X₁] [Fintype X₂] [Fintype Y]
variable [DecidableEq X₁] [DecidableEq X₂] [DecidableEq Y]
variable {m d : ℕ}

/-- The rational entropy-sum approximation to a single subset's short-block information. -/
def rationalShortInformation
    (n : ℕ) (w : X₁ × X₂ → Y → ℚ) (p₁ : (Fin m → X₁) → ℚ) (p₂ : (Fin m → X₂) → ℚ)
    (hd : d < m) (S : SubsetId) (e₁ e₂ : Fin (d + 1)) : ℚ :=
  let joint := rationalShortJoint w p₁ p₂ hd e₁ e₂
  match S with
  | .s1 => rationalCondMutualInfoApprox n (rationalMarginal joint (fun t => (t.1, t.2.2, t.2.1)))
  | .s2 => rationalCondMutualInfoApprox n (rationalMarginal joint (fun t => (t.2.1, t.2.2, t.1)))
  | .s12 => rationalMutualInfoApprox n (rationalMarginal joint (fun t => ((t.1, t.2.1), t.2.2)))

theorem rationalShortInformation_error
    (W : MACChannel X₁ X₂ Y) (P₁ : ProbDist (Fin m → X₁)) (P₂ : ProbDist (Fin m → X₂))
    (w : X₁ × X₂ → Y → ℚ) (p₁ : (Fin m → X₁) → ℚ) (p₂ : (Fin m → X₂) → ℚ)
    (hw : ∀ x y, (w x y : ℝ) = W.trans x y)
    (hp₁ : ∀ x, (p₁ x : ℝ) = P₁.pmf x) (hp₂ : ∀ x, (p₂ x : ℝ) = P₂.pmf x)
    {n : ℕ} (hn : 0 < n) (hd : d < m) (S : SubsetId) (e₁ e₂ : Fin (d + 1)) :
    |(rationalShortInformation n w p₁ p₂ hd S e₁ e₂ : ℝ) -
      shortJ_S W hd P₁ P₂ S e₁.val e₂.val
        (Nat.le_of_lt_succ e₁.isLt) (Nat.le_of_lt_succ e₂.isLt)| ≤ 4 * (1 / (n : ℝ)) := by
  let P := shortBlockJoint W hd P₁ P₂ e₁.val e₂.val
    (Nat.le_of_lt_succ e₁.isLt) (Nat.le_of_lt_succ e₂.isLt)
  have hcast := rationalShortJoint_cast W P₁ P₂ w p₁ p₂ hw hp₁ hp₂ hd e₁ e₂
  cases S with
  | s1 =>
      simpa only [rationalShortInformation, shortJ_S, P] using
        rationalCondMutualInfoApprox_error (P.map (fun t => (t.1, t.2.2, t.2.1)))
          (rationalMarginal_cast P hcast _) hn
  | s2 =>
      simpa only [rationalShortInformation, shortJ_S, P] using
        rationalCondMutualInfoApprox_error (P.map (fun t => (t.2.1, t.2.2, t.1)))
          (rationalMarginal_cast P hcast _) hn
  | s12 =>
      have herr := rationalMutualInfoApprox_error (P.map (fun t => ((t.1, t.2.1), t.2.2)))
        (rationalMarginal_cast P hcast _) hn
      have hprec : 0 ≤ (1 : ℝ) / n := by positivity
      simpa only [rationalShortInformation, shortJ_S, P] using herr.trans (by linarith :
        3 * (1 / (n : ℝ)) ≤ 4 * (1 / (n : ℝ)))

/-- The approximation rounded outward as a lower bound. -/
def rationalShortInformationLower
    (n : ℕ) (w : X₁ × X₂ → Y → ℚ) (p₁ : (Fin m → X₁) → ℚ) (p₂ : (Fin m → X₂) → ℚ)
    (hd : d < m) (S : SubsetId) (e₁ e₂ : Fin (d + 1)) : ℚ :=
  rationalShortInformation n w p₁ p₂ hd S e₁ e₂ - 4 * (1 / (n : ℚ))

theorem rationalShortInformationLower_bounds
    (W : MACChannel X₁ X₂ Y) (P₁ : ProbDist (Fin m → X₁)) (P₂ : ProbDist (Fin m → X₂))
    (w : X₁ × X₂ → Y → ℚ) (p₁ : (Fin m → X₁) → ℚ) (p₂ : (Fin m → X₂) → ℚ)
    (hw : ∀ x y, (w x y : ℝ) = W.trans x y)
    (hp₁ : ∀ x, (p₁ x : ℝ) = P₁.pmf x) (hp₂ : ∀ x, (p₂ x : ℝ) = P₂.pmf x)
    {n : ℕ} (hn : 0 < n) (hd : d < m) (S : SubsetId) (e₁ e₂ : Fin (d + 1)) :
    let J := shortJ_S W hd P₁ P₂ S e₁.val e₂.val
      (Nat.le_of_lt_succ e₁.isLt) (Nat.le_of_lt_succ e₂.isLt)
    let L := rationalShortInformationLower n w p₁ p₂ hd S e₁ e₂
    J - 8 * (1 / (n : ℝ)) ≤ (L : ℝ) ∧ (L : ℝ) ≤ J := by
  have h := abs_le.mp (rationalShortInformation_error W P₁ P₂ w p₁ p₂ hw hp₁ hp₂ hn hd S e₁ e₂)
  dsimp only [rationalShortInformationLower]
  push_cast
  exact ⟨by linarith [h.1], by linarith [h.2]⟩


private def rationalWeightSum (S : SubsetId) (w₁ w₂ : ℚ) : ℚ :=
  match S with
  | .s1 => w₁
  | .s2 => w₂
  | .s12 => w₁ + w₂

private theorem rationalWeightSum_cast (S : SubsetId) (w₁ w₂ : ℚ) :
    (rationalWeightSum S w₁ w₂ : ℝ) = weightSum S (w₁ : ℝ) (w₂ : ℝ) := by
  cases S <;> simp [rationalWeightSum, weightSum, rateSum]

private theorem ratCast_inf' {A : Type} (s : Finset A) (hs : s.Nonempty) (f : A → ℚ) :
    (↑(s.inf' hs f : ℚ) : ℝ) = s.inf' hs (fun x => (f x : ℝ)) := by
  apply le_antisymm
  · apply Finset.le_inf'
    intro x hx
    exact_mod_cast Finset.inf'_le f hx
  · obtain ⟨x, hx, heq⟩ := Finset.exists_mem_eq_inf' hs f
    rw [heq]
    exact Finset.inf'_le _ hx

/-- A rational lower bound for one candidate in the multi-letter ray formula. -/
def rationalShortRateLower
    (n : ℕ) (w : X₁ × X₂ → Y → ℚ) (p₁ : (Fin m → X₁) → ℚ) (p₂ : (Fin m → X₂) → ℚ)
    (hd : d < m) (w₁ w₂ : ℚ) : ℚ :=
  Finset.univ.inf' Finset.univ_nonempty fun S : SubsetId =>
    (1 / ((m : ℚ) * rationalWeightSum S w₁ w₂)) *
      (Finset.univ.inf' Finset.univ_nonempty fun e : Fin (d + 1) × Fin (d + 1) =>
        rationalShortInformationLower n w p₁ p₂ hd S e.1 e.2)

theorem rationalShortRateLower_bounds
    (W : MACChannel X₁ X₂ Y) (P₁ : ProbDist (Fin m → X₁)) (P₂ : ProbDist (Fin m → X₂))
    (w : X₁ × X₂ → Y → ℚ) (p₁ : (Fin m → X₁) → ℚ) (p₂ : (Fin m → X₂) → ℚ)
    (hw : ∀ x y, (w x y : ℝ) = W.trans x y)
    (hp₁ : ∀ x, (p₁ x : ℝ) = P₁.pmf x) (hp₂ : ∀ x, (p₂ x : ℝ) = P₂.pmf x)
    {n : ℕ} (hn : 0 < n) (hd : d < m)
    {w₁ w₂ : ℚ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    let R := Finset.univ.inf' Finset.univ_nonempty fun S : SubsetId =>
      (1 / ((m : ℝ) * weightSum S (w₁ : ℝ) (w₂ : ℝ))) * shortMinJ_S W hd P₁ P₂ S
    let L := rationalShortRateLower n w p₁ p₂ hd w₁ w₂
    R - 8 / ((n : ℝ) * min (w₁ : ℝ) (w₂ : ℝ)) ≤ (L : ℝ) ∧ (L : ℝ) ≤ R := by
  let δ := 8 / ((n : ℝ) * min (w₁ : ℝ) (w₂ : ℝ))
  have hw₁R : (0 : ℝ) < (w₁ : ℝ) := by exact_mod_cast hw₁
  have hw₂R : (0 : ℝ) < (w₂ : ℝ) := by exact_mod_cast hw₂
  have hmin : 0 < min (w₁ : ℝ) (w₂ : ℝ) := lt_min hw₁R hw₂R
  have hm : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hlocal (S : SubsetId) :
      let c := 1 / ((m : ℝ) * weightSum S (w₁ : ℝ) (w₂ : ℝ))
      let L := Finset.univ.inf' Finset.univ_nonempty fun e : Fin (d + 1) × Fin (d + 1) =>
        (rationalShortInformationLower n w p₁ p₂ hd S e.1 e.2 : ℝ)
      c * shortMinJ_S W hd P₁ P₂ S - δ ≤ c * L ∧
        c * L ≤ c * shortMinJ_S W hd P₁ P₂ S := by
    dsimp only
    have hwS : min (w₁ : ℝ) (w₂ : ℝ) ≤ weightSum S (w₁ : ℝ) (w₂ : ℝ) := by
      cases S <;> simp only [weightSum, rateSum]
      · exact min_le_left _ _
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (le_add_of_nonneg_right hw₂R.le)
    have hwM : min (w₁ : ℝ) (w₂ : ℝ) ≤ (m : ℝ) * weightSum S (w₁ : ℝ) (w₂ : ℝ) :=
      hwS.trans (le_mul_of_one_le_left (hmin.le.trans hwS) hm)
    have hc : 0 ≤ (1 / ((m : ℝ) * weightSum S (w₁ : ℝ) (w₂ : ℝ))) :=
      div_nonneg zero_le_one (hmin.le.trans hwM)
    have hδ : (1 / ((m : ℝ) * weightSum S (w₁ : ℝ) (w₂ : ℝ))) *
        (8 * (1 / (n : ℝ))) ≤ δ := by
      calc
        _ ≤ (1 / min (w₁ : ℝ) (w₂ : ℝ)) * (8 * (1 / (n : ℝ))) :=
          mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hmin hwM) (by positivity)
        _ = δ := by
          have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
          dsimp [δ]
          field_simp [hnR, hmin.ne']
    have hb (e : Fin (d + 1) × Fin (d + 1)) :=
      rationalShortInformationLower_bounds W P₁ P₂ w p₁ p₂ hw hp₁ hp₂ hn hd S e.1 e.2
    constructor
    · have hb' : shortMinJ_S W hd P₁ P₂ S - 8 * (1 / (n : ℝ)) ≤
          Finset.univ.inf' Finset.univ_nonempty (fun e : Fin (d + 1) × Fin (d + 1) =>
            (rationalShortInformationLower n w p₁ p₂ hd S e.1 e.2 : ℝ)) := by
        apply Finset.le_inf'
        intro e he
        exact (sub_le_sub_right (Finset.inf'_le _ he) _).trans (hb e).1
      have := mul_le_mul_of_nonneg_left hb' hc
      nlinarith only [this, hδ]
    · apply mul_le_mul_of_nonneg_left _ hc
      unfold shortMinJ_S
      apply Finset.le_inf'
      intro e he
      exact (Finset.inf'_le _ he).trans (hb e).2
  dsimp only [rationalShortRateLower]
  rw [ratCast_inf']
  simp only [Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, rationalWeightSum_cast, ratCast_inf']
  constructor
  · apply Finset.le_inf'
    intro S hS
    exact (sub_le_sub_right (Finset.inf'_le _ hS) δ).trans (hlocal S).1
  · apply Finset.le_inf'
    intro S hS
    exact (Finset.inf'_le _ hS).trans (hlocal S).2

open Lean Elab Command in
run_cmd do
  for decl in #[``rationalShortInformation_error, ``rationalShortInformationLower_bounds,
      ``rationalShortRateLower_bounds] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on non-standard axioms: {extra}"

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
