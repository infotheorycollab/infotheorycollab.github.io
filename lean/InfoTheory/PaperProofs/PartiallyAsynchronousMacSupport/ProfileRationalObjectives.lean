import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.ProfileLowerGrid
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.ProfileUpperGrid
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.ProfileRationalSums

/-! Executable rational evaluations of the finite lower and upper profile objectives. -/

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [DecidableEq X₁] [DecidableEq X₂] [DecidableEq Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

private lemma rationalInf_error {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (f : ι → ℚ) (g : ι → ℝ) {e : ℝ}
    (h : ∀ i ∈ s, |(f i : ℝ) - g i| ≤ e) :
    |((s.inf' hs f : ℚ) : ℝ) - s.inf' hs g| ≤ e := by
  rw [abs_le]
  constructor
  · obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_inf' hs f
    rw [he]
    linarith [(abs_le.mp (h i hi)).1, Finset.inf'_le g hi]
  · obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_inf' hs g
    rw [he]
    have hle : ((s.inf' hs f : ℚ) : ℝ) ≤ (f i : ℝ) := by exact_mod_cast Finset.inf'_le f hi
    linarith [(abs_le.mp (h i hi)).2]

private lemma rationalSup_error {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (f : ι → ℚ) (g : ι → ℝ) {e : ℝ}
    (h : ∀ i ∈ s, |(f i : ℝ) - g i| ≤ e) :
    |((s.sup' hs f : ℚ) : ℝ) - s.sup' hs g| ≤ e := by
  rw [abs_le]
  constructor
  · obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' hs g
    rw [he]
    have hle : (f i : ℝ) ≤ ((s.sup' hs f : ℚ) : ℝ) := by exact_mod_cast Finset.le_sup' f hi
    linarith [(abs_le.mp (h i hi)).1]
  · obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' hs f
    rw [he]
    linarith [(abs_le.mp (h i hi)).2, Finset.le_sup' g hi]

/-- The rational version of the three subset weights. -/
def rationalProfileWeight (S : SubsetId) (w₁ w₂ : ℚ) : ℚ :=
  match S with
  | .s1 => w₁
  | .s2 => w₂
  | .s12 => w₁ + w₂

@[simp] theorem rationalProfileWeight_cast (S : SubsetId) (w₁ w₂ : ℚ) :
    (rationalProfileWeight S w₁ w₂ : ℝ) = weightSum S (w₁ : ℝ) (w₂ : ℝ) := by
  cases S <;> simp [rationalProfileWeight, weightSum, rateSum]

private lemma rationalWeighted_error (S : SubsetId) {w₁ w₂ : ℚ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    {f : ℚ} {g e : ℝ} (h : |(f : ℝ) - g| ≤ e) :
    |((1 / rationalProfileWeight S w₁ w₂ * f : ℚ) : ℝ) -
        (1 / weightSum S (w₁ : ℝ) (w₂ : ℝ)) * g| ≤ e / min (w₁ : ℝ) (w₂ : ℝ) := by
  have h₁ : (0 : ℝ) < w₁ := by exact_mod_cast hw₁
  have h₂ : (0 : ℝ) < w₂ := by exact_mod_cast hw₂
  let w := min (w₁ : ℝ) (w₂ : ℝ)
  have hw : 0 < w := lt_min h₁ h₂
  have hwS : w ≤ weightSum S (w₁ : ℝ) (w₂ : ℝ) := by
    cases S
    · exact min_le_left _ _
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (by change (w₁ : ℝ) ≤ (w₁ : ℝ) + w₂; linarith)
  have hwS' := hw.trans_le hwS
  have he : 0 ≤ e := (abs_nonneg _).trans h
  simp only [Rat.cast_mul, Rat.cast_div, Rat.cast_one, rationalProfileWeight_cast, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 1 / weightSum S (w₁ : ℝ) (w₂ : ℝ))]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  rw [one_div_mul_eq_div]
  exact div_le_div_of_nonneg_left he hw hwS

/-- Rational evaluation of the lower maximum at a specified entropy precision. -/
def rationalProfileLowerGrid (n : ℕ) (w : (X₁ × X₂) → Y → ℚ) (w₁ w₂ : ℚ)
    (a b t : ℕ) (hb : 0 < b) (ht : 0 < t) : ℚ :=
  let hm := profileLowerCells_pos hb ht
  let d := profileLowerRadius a b t
  Finset.univ.sup' Finset.univ_nonempty
    (fun pq : (Fin (profileLowerCells b t) → SimplexCounts X₁ t) ×
        (Fin (profileLowerCells b t) → SimplexCounts X₂ t) =>
      Finset.univ.inf' Finset.univ_nonempty fun S : SubsetId =>
        (profileGridDelays d).inf' (profileGridDelays_nonempty d) fun s =>
          (1 / rationalProfileWeight S w₁ w₂) * rationalProfileGridDelay n S w hm pq.1 pq.2 s)

/-- Rational evaluation of the upper maximum at a specified entropy precision. -/
def rationalProfileUpperGrid (n : ℕ) (w : (X₁ × X₂) → Y → ℚ) (w₁ w₂ : ℚ)
    {a b t : ℕ} (ht : 0 < t) (hne : (profileUpperBins a b t).Nonempty) : ℚ :=
  let k := profileUpperMeshDenom (Fintype.card X₁) (Fintype.card X₂) (Fintype.card Y)
    (profileUpperMeshPrecision w₁ w₂ t)
  Finset.univ.sup' Finset.univ_nonempty
    (fun pq : (Fin (t * t) → SimplexCounts X₁ k) × (Fin (t * t) → SimplexCounts X₂ k) =>
      Finset.univ.inf' Finset.univ_nonempty fun S : SubsetId =>
        (profileUpperBins a b t).inf' hne fun j =>
          (1 / rationalProfileWeight S w₁ w₂) *
            (rationalProfileGridBin n S w ht pq.1 pq.2 j +
              4 * Dmbc.approxLog n (Fintype.card Y : ℚ) / (t : ℚ)))

omit [Nonempty Y] in
theorem rationalProfileLowerGrid_error (W : MACChannel X₁ X₂ Y) {w : (X₁ × X₂) → Y → ℚ}
    (hw : ∀ xy y, (w xy y : ℝ) = W.trans xy y) {w₁ w₂ : ℚ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    {n a b t : ℕ} (hb : 0 < b) (ht : 0 < t) (hn : 0 < n) :
    |(rationalProfileLowerGrid n w w₁ w₂ a b t hb ht : ℝ) -
        profileLowerGrid W (w₁ : ℝ) (w₂ : ℝ) a b t hb ht| ≤
      (4 * (1 / (n : ℝ))) / min (w₁ : ℝ) (w₂ : ℝ) := by
  unfold rationalProfileLowerGrid profileLowerGrid
  refine rationalSup_error _ _ _ fun pq _ => ?_
  unfold profileLowerGridScore
  refine rationalInf_error _ _ _ fun S _ => rationalInf_error _ _ _ fun s _ => ?_
  exact rationalWeighted_error S hw₁ hw₂
    (rationalProfileGridDelay_error W hw S (profileLowerCells_pos hb ht) ht hn pq.1 pq.2 s)

theorem rationalProfileUpperGrid_error (W : MACChannel X₁ X₂ Y) {w : (X₁ × X₂) → Y → ℚ}
    (hw : ∀ xy y, (w xy y : ℝ) = W.trans xy y) {w₁ w₂ : ℚ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    {n a b t : ℕ} (ht : 0 < t) (hne : (profileUpperBins a b t).Nonempty) (hn : 0 < n) :
    |(rationalProfileUpperGrid n w w₁ w₂ ht hne : ℝ) - profileUpperGrid W w₁ w₂ ht hne| ≤
      (8 * (1 / (n : ℝ))) / min (w₁ : ℝ) (w₂ : ℝ) := by
  unfold rationalProfileUpperGrid profileUpperGrid profileUpperGridAt
  refine rationalSup_error _ _ _ fun pq _ => ?_
  unfold profileUpperGridScore
  refine rationalInf_error _ _ _ fun S _ => rationalInf_error _ _ _ fun j _ => ?_
  apply rationalWeighted_error S hw₁ hw₂
  let l := Dmbc.approxLog n (Fintype.card Y : ℚ)
  let L := log2 (Fintype.card Y : ℝ)
  let a := (rationalProfileGridBin n S w ht pq.1 pq.2 j : ℝ)
  let hn' := profileUpperMeshPrecision_pos w₁ w₂ t
  let hk := profileUpperMeshDenom_pos (c₂ := Fintype.card X₂) (cY := Fintype.card Y)
    (Fintype.card_pos (α := X₁)) hn'
  let A := profileGridBin ht W S (fun i => (pq.1 i).toProbDist hk) (fun i => (pq.2 i).toProbDist hk) j
  have hlog : |(l : ℝ) - L| ≤ 1 / (n : ℝ) := by
    simpa [l, L] using Dmbc.approxLog_error (x := (Fintype.card Y : ℚ))
      (by exact_mod_cast Fintype.card_pos (α := Y)) hn
  have hbin : |a - A| ≤ 4 * (1 / (n : ℝ)) :=
    rationalProfileGridBin_error W hw S ht hk hn pq.1 pq.2 j
  have hcoeff : 4 / (t : ℝ) ≤ 4 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < t)).mpr
    have ht₁ : (1 : ℝ) ≤ t := by exact_mod_cast ht
    linarith
  simp only [Rat.cast_add, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
  change |a + 4 * (l : ℝ) / (t : ℝ) - (A + 4 * L / (t : ℝ))| ≤ _
  have heq : a + 4 * (l : ℝ) / (t : ℝ) - (A + 4 * L / (t : ℝ)) =
      (a - A) + (4 / (t : ℝ)) * ((l : ℝ) - L) := by ring
  rw [heq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 / (t : ℝ))]
  have hcorr : 4 / (t : ℝ) * |(l : ℝ) - L| ≤ 4 * (1 / (n : ℝ)) :=
    mul_le_mul hcoeff hlog (abs_nonneg _) (by norm_num)
  linarith

/-- One entropy precision suffices for both certified brackets at index `t`. -/
def profileObjectivePrecision (w₁ w₂ : ℚ) (t : ℕ) : ℕ :=
  profileUpperMeshPrecision w₁ w₂ (32 * t)

/-- Rational lower certificate, rounded down from the exact finite maximum. -/
def rationalProfileLowerBracket (w : (X₁ × X₂) → Y → ℚ) (w₁ w₂ : ℚ)
    (a b t : ℕ) (hb : 0 < b) (ht : 0 < t) : ℚ :=
  let n := profileObjectivePrecision w₁ w₂ t
  rationalProfileLowerGrid n w w₁ w₂ a b t hb ht - (8 * (1 / (n : ℚ))) / min w₁ w₂

/-- Rational upper certificate, allowing both the mesh error and evaluation error. -/
def rationalProfileUpperBracket (w : (X₁ × X₂) → Y → ℚ) (w₁ w₂ : ℚ)
    {a b t : ℕ} (ht : 0 < t) (hne : (profileUpperBins a b t).Nonempty) : ℚ :=
  let n := profileObjectivePrecision w₁ w₂ t
  rationalProfileUpperGrid n w w₁ w₂ ht hne + (8 * (1 / (n : ℚ))) / min w₁ w₂ + 1 / (2 * (t : ℚ))

private lemma profileObjectivePrecision_error {w₁ w₂ : ℚ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    {t : ℕ} (ht : 0 < t) :
    (8 * (1 / (profileObjectivePrecision w₁ w₂ t : ℝ))) / min (w₁ : ℝ) (w₂ : ℝ) ≤ 1 / (4 * (t : ℝ)) := by
  let n := profileObjectivePrecision w₁ w₂ t
  let w := min (w₁ : ℝ) (w₂ : ℝ)
  have hw₁' : (0 : ℝ) < w₁ := by exact_mod_cast hw₁
  have hw₂' : (0 : ℝ) < w₂ := by exact_mod_cast hw₂
  have hw : 0 < w := lt_min hw₁' hw₂'
  have hn : (0 : ℝ) < n := by exact_mod_cast profileUpperMeshPrecision_pos w₁ w₂ (32 * t)
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hceil : (32 * (t : ℚ)) / min w₁ w₂ ≤ (n : ℚ) := by
    have h := (Nat.le_ceil ((↑(32 * t : ℕ) : ℚ) / min w₁ w₂)).trans
      (show (⌈(↑(32 * t : ℕ) : ℚ) / min w₁ w₂⌉₊ : ℚ) ≤ (n : ℚ) from
        by exact_mod_cast (le_max_right 1 ⌈(↑(32 * t : ℕ) : ℚ) / min w₁ w₂⌉₊ : _ ≤ n))
    simpa using h
  have hcast : (32 * (t : ℝ)) / w ≤ n := by
    simpa only [w, Rat.cast_div, Rat.cast_natCast, Rat.cast_min, Rat.cast_mul, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr hceil
  have hmul := (div_le_iff₀ hw).mp hcast
  change (8 * (1 / (n : ℝ))) / w ≤ 1 / (4 * (t : ℝ))
  rw [mul_one_div, div_div, div_le_div_iff₀ (by positivity : 0 < (n : ℝ) * w)
    (by positivity : 0 < 4 * (t : ℝ))]
  linarith

omit [Nonempty Y] in
theorem rationalProfileLowerBracket_bounds (W : MACChannel X₁ X₂ Y) {w : (X₁ × X₂) → Y → ℚ}
    (hw : ∀ xy y, (w xy y : ℝ) = W.trans xy y) {w₁ w₂ : ℚ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    {a b t : ℕ} (hb : 0 < b) (ht : 0 < t) :
    profileLowerGrid W (w₁ : ℝ) (w₂ : ℝ) a b t hb ht - 1 / (t : ℝ) ≤
      (rationalProfileLowerBracket w w₁ w₂ a b t hb ht : ℝ) ∧
    (rationalProfileLowerBracket w w₁ w₂ a b t hb ht : ℝ) ≤
      profileLowerGrid W (w₁ : ℝ) (w₂ : ℝ) a b t hb ht := by
  let n := profileObjectivePrecision w₁ w₂ t
  have hn : 0 < n := profileUpperMeshPrecision_pos w₁ w₂ (32 * t)
  have hwmin : 0 < min (w₁ : ℝ) (w₂ : ℝ) := lt_min (by exact_mod_cast hw₁) (by exact_mod_cast hw₂)
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hraw := rationalProfileLowerGrid_error W hw hw₁ hw₂ (a := a) hb ht hn
  have herr := profileObjectivePrecision_error hw₁ hw₂ ht
  have henlarge : (4 * (1 / (n : ℝ))) / min (w₁ : ℝ) (w₂ : ℝ) ≤
      (8 * (1 / (n : ℝ))) / min (w₁ : ℝ) (w₂ : ℝ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) hwmin.le
  have he := abs_le.mp (hraw.trans henlarge)
  have hsum : 2 * (1 / (4 * (t : ℝ))) ≤ 1 / (t : ℝ) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity : 0 < 4 * (t : ℝ)) ht']
    linarith
  unfold rationalProfileLowerBracket
  simp only [Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_natCast, Rat.cast_min]
  dsimp only [n] at he
  constructor <;> linarith [he.1, he.2]

theorem rationalProfileUpperBracket_bounds (W : MACChannel X₁ X₂ Y) {w : (X₁ × X₂) → Y → ℚ}
    (hw : ∀ xy y, (w xy y : ℝ) = W.trans xy y) {w₁ w₂ : ℚ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    {a b t : ℕ} (ht : 0 < t) (hne : (profileUpperBins a b t).Nonempty) :
    profileUpperApprox W ((a : ℝ) / b) (w₁ : ℝ) (w₂ : ℝ) t ht ≤
      (rationalProfileUpperBracket w w₁ w₂ ht hne : ℝ) ∧
    (rationalProfileUpperBracket w w₁ w₂ ht hne : ℝ) ≤
      profileUpperApprox W ((a : ℝ) / b) (w₁ : ℝ) (w₂ : ℝ) t ht + 1 / (t : ℝ) := by
  let n := profileObjectivePrecision w₁ w₂ t
  have hn : 0 < n := profileUpperMeshPrecision_pos w₁ w₂ (32 * t)
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have he := abs_le.mp (rationalProfileUpperGrid_error W hw hw₁ hw₂ ht hne hn)
  have herr := profileObjectivePrecision_error hw₁ hw₂ ht
  have hgrid := theorem2_upper_grid_sandwich W hw₁ hw₂ ht hne
  have hsum : 2 * (1 / (4 * (t : ℝ))) + 1 / (2 * (t : ℝ)) = 1 / (t : ℝ) := by
    field_simp
    ring
  unfold rationalProfileUpperBracket
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_natCast, Rat.cast_min]
  dsimp only [n] at he
  constructor <;> linarith [he.1, he.2, hgrid.1, hgrid.2]

end InfoTheory.PaperProofs.PartiallyAsynchronousMac

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``InfoTheory.PaperProofs.PartiallyAsynchronousMac.rationalProfileLowerGrid_error,
      ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.rationalProfileUpperGrid_error,
      ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.rationalProfileLowerBracket_bounds,
      ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.rationalProfileUpperBracket_bounds] do
    for ax in ← Lean.collectAxioms name do
      if ax ∉ allowed then
        throwError "Non-standard axiom {ax} in {name}"
