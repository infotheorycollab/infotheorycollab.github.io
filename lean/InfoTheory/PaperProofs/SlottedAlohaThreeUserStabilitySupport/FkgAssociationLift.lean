import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.NUserFKG
import Lean.Util.CollectAxioms

/-! Boolean and real-valued association of the four-user counterexample. -/

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

/-- Increasing Boolean indicators on the coordinatewise ordered three-cube. -/
def IncreasingCubeIndicator (f : (Fin 3 → Bool) → Bool) : Prop :=
  ∀ x y, BoolLe x y → f x = true → f y = true

/-- A Boolean function taking both values. -/
def NonconstantCubeIndicator (f : (Fin 3 → Bool) → Bool) : Prop :=
  ∃ x y, f x ≠ f y

section Count

local instance (x y : Fin 3 → Bool) : Decidable (BoolLe x y) := by
  unfold BoolLe
  infer_instance

local instance (f : (Fin 3 → Bool) → Bool) : Decidable (IncreasingCubeIndicator f) := by
  unfold IncreasingCubeIndicator
  letI : DecidablePred (fun x : Fin 3 → Bool => ∀ y, BoolLe x y → f x = true → f y = true) :=
    fun _ => inferInstance
  exact inferInstance

local instance (f : (Fin 3 → Bool) → Bool) : Decidable (NonconstantCubeIndicator f) := by
  unfold NonconstantCubeIndicator
  letI : DecidablePred (fun x : Fin 3 → Bool => ∃ y, f x ≠ f y) := fun _ => inferInstance
  exact inferInstance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- There are exactly eighteen nonconstant increasing Boolean functions on the three-cube. -/
theorem aloha_three_cube_increasing_indicator_count :
    ((Finset.univ : Finset ((Fin 3 → Bool) → Bool)).filter
      (fun f => IncreasingCubeIndicator f ∧ NonconstantCubeIndicator f)).card = 18 := by
  decide +kernel

end Count

noncomputable section

/-- Real indicator of a Boolean-valued function. -/
def realBooleanIndicator {α : Type*} (b : α → Bool) (x : α) : ℝ := if b x then 1 else 0

/-- The indicator of the upper level set at `t`. -/
def upperLevelBit {α : Type*} (f : α → ℝ) (t : ℝ) (x : α) : Bool := decide (t ≤ f x)

/-- A finite positively weighted sum of upper level indicators. -/
def finiteLevelSum {α : Type*} (f : α → ℝ) (L : List (ℝ × ℝ)) (x : α) : ℝ :=
  (L.map fun l => l.1 * realBooleanIndicator (upperLevelBit f l.2) x).sum

private theorem finite_level_decomposition_by_card {α : Type*} [Fintype α] [Nonempty α] :
    ∀ (n : ℕ) (f : α → ℝ), (Finset.univ.image f).card = n →
      ∃ (c : ℝ) (L : List (ℝ × ℝ)),
        (∀ l ∈ L, 0 < l.1) ∧
        (∀ l ∈ L, ∃ x y, f x < l.2 ∧ l.2 ≤ f y) ∧
        ∀ x, f x = c + finiteLevelSum f L x := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f hn
    let S := Finset.univ.image f
    have hmem (x : α) : f x ∈ S := Finset.mem_image_of_mem f (Finset.mem_univ x)
    have hS : S.Nonempty := ⟨f (Classical.choice ‹Nonempty α›), hmem _⟩
    let top := S.max' hS
    have htop : top ∈ S := Finset.max'_mem S hS
    let T := S.erase top
    by_cases hT : T.Nonempty
    · let second := T.max' hT
      have hsecond : second ∈ T := Finset.max'_mem T hT
      have hsecondS : second ∈ S := (Finset.mem_erase.mp hsecond).2
      have hlt : second < top :=
        lt_of_le_of_ne (Finset.le_max' S second hsecondS) (Finset.mem_erase.mp hsecond).1
      let g := fun x : α => min (f x) second
      have hsecond_bound {x : α} (hx : f x ≠ top) : f x ≤ second :=
        Finset.le_max' T (f x) (Finset.mem_erase.mpr ⟨hx, hmem x⟩)
      have hsub : Finset.univ.image g ⊆ T := by
        intro y hy
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
        by_cases hx : f x = top
        · simpa only [g, hx, min_eq_right hlt.le] using hsecond
        · simpa only [g, min_eq_left (hsecond_bound hx)] using
            (Finset.mem_erase.mpr ⟨hx, hmem x⟩ : f x ∈ T)
      have hcard : (Finset.univ.image g).card < n := by
        calc
          _ ≤ T.card := Finset.card_le_card hsub
          _ < S.card := Finset.card_erase_lt_of_mem htop
          _ = n := hn
      obtain ⟨c, L, hLpos, hLlevels, hg⟩ := ih _ hcard g rfl
      have hcut (l : ℝ × ℝ) (hl : l ∈ L) : l.2 ≤ second := by
        obtain ⟨_, y, _, hy⟩ := hLlevels l hl
        exact hy.trans (min_le_right (f y) second)
      have hlevel (l : ℝ × ℝ) (hl : l ∈ L) (x : α) :
          upperLevelBit g l.2 x = upperLevelBit f l.2 x := by
        simp only [upperLevelBit, g, le_min_iff, hcut l hl, and_true]
      have hsame (x : α) : finiteLevelSum g L x = finiteLevelSum f L x := by
        unfold finiteLevelSum
        apply congrArg List.sum
        exact List.map_congr_left fun l hl => by
          rw [show upperLevelBit g l.2 = upperLevelBit f l.2 from funext (hlevel l hl)]
      have htopUpdate (x : α) : f x =
          g x + (top - second) * realBooleanIndicator (upperLevelBit f top) x := by
        by_cases hx : f x = top
        · simp [g, hx, min_eq_right hlt.le, upperLevelBit, realBooleanIndicator]
        · have hb := hsecond_bound hx
          have hn : ¬ top ≤ f x := not_le.mpr (hb.trans_lt hlt)
          simp [g, min_eq_left hb, upperLevelBit, realBooleanIndicator, hn]
      refine ⟨c, (top - second, top) :: L, ?_, ?_, ?_⟩
      · intro l hl
        rcases List.mem_cons.mp hl with he | he
        · subst l
          exact sub_pos.mpr hlt
        · exact hLpos l he
      · intro l hl
        rcases List.mem_cons.mp hl with he | he
        · subst l
          obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hsecondS
          obtain ⟨y, _, hy⟩ := Finset.mem_image.mp htop
          exact ⟨x, y, hx ▸ hlt, hy ▸ le_rfl⟩
        · obtain ⟨x, y, hx, hy⟩ := hLlevels l he
          have hfx : f x < l.2 := by
            by_contra! hneg
            exact (not_lt_of_ge (le_min hneg (hcut l he))) hx
          exact ⟨x, y, hfx, hy.trans (min_le_left (f y) second)⟩
      · intro x
        rw [htopUpdate x, hg x, hsame x]
        simp only [finiteLevelSum, List.map_cons, List.sum_cons]
        ring
    · have hempty : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
      have hconst (x : α) : f x = top := by
        by_contra hx
        have hh : f x ∈ T := Finset.mem_erase.mpr ⟨hx, hmem x⟩
        simp [hempty] at hh
      exact ⟨top, [], by simp, by simp, fun x => by simp [finiteLevelSum, hconst x]⟩

/-- Every real function on a finite space is a constant plus a positive sum of
nonconstant upper level indicators of that same function. -/
theorem finite_positive_level_decomposition {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    ∃ (c : ℝ) (L : List (ℝ × ℝ)),
      (∀ l ∈ L, 0 < l.1) ∧ (∀ l ∈ L, ∃ x y, f x < l.2 ∧ l.2 ≤ f y) ∧
      ∀ x, f x = c + finiteLevelSum f L x := by
  classical
  exact finite_level_decomposition_by_card _ f rfl

private def counterMean (f : (Fin 3 → Bool) → ℝ) : ℝ :=
  ∑ b, (piCounter b : ℝ) * f b

/-- Covariance under the rational four-user obstruction, taken over the real numbers. -/
def alohaCounterCovariance (f g : (Fin 3 → Bool) → ℝ) : ℝ :=
  counterMean (fun b => f b * g b) - counterMean f * counterMean g

private theorem counterMean_add (f g : (Fin 3 → Bool) → ℝ) :
    counterMean (fun b => f b + g b) = counterMean f + counterMean g := by
  simp only [counterMean, mul_add, Finset.sum_add_distrib]

private theorem counterMean_scale (c : ℝ) (f : (Fin 3 → Bool) → ℝ) :
    counterMean (fun b => c * f b) = c * counterMean f := by
  unfold counterMean
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem counterMean_const (c : ℝ) : counterMean (fun _ => c) = c := by
  have hsum : (∑ b, (piCounter b : ℝ)) = 1 := by exact_mod_cast piCounter_sum
  simp only [counterMean, ← Finset.sum_mul, hsum, one_mul]

private theorem counterCovariance_comm (f g : (Fin 3 → Bool) → ℝ) :
    alohaCounterCovariance f g = alohaCounterCovariance g f := by
  simp only [alohaCounterCovariance, mul_comm]

private theorem counterCovariance_add (f g h : (Fin 3 → Bool) → ℝ) :
    alohaCounterCovariance (fun b => f b + g b) h =
      alohaCounterCovariance f h + alohaCounterCovariance g h := by
  simp only [alohaCounterCovariance, add_mul, counterMean_add]
  ring

private theorem counterCovariance_scale (c : ℝ) (f g : (Fin 3 → Bool) → ℝ) :
    alohaCounterCovariance (fun b => c * f b) g = c * alohaCounterCovariance f g := by
  simp only [alohaCounterCovariance, mul_assoc, counterMean_scale]
  ring

private theorem counterCovariance_const (c : ℝ) (g : (Fin 3 → Bool) → ℝ) :
    alohaCounterCovariance (fun _ => c) g = 0 := by
  simp only [alohaCounterCovariance, counterMean_const, counterMean_scale, sub_self]

private theorem counterCovariance_level_sum (f g : (Fin 3 → Bool) → ℝ) (L : List (ℝ × ℝ))
    (hcoeff : ∀ l ∈ L, 0 < l.1)
    (hlevel : ∀ l ∈ L, 0 < alohaCounterCovariance
      (realBooleanIndicator (upperLevelBit f l.2)) g) :
    0 ≤ alohaCounterCovariance (finiteLevelSum f L) g ∧
      (L ≠ [] → 0 < alohaCounterCovariance (finiteLevelSum f L) g) := by
  induction L with
  | nil =>
    change 0 ≤ alohaCounterCovariance (fun _ => 0) g ∧
      (([] : List (ℝ × ℝ)) ≠ [] → 0 < alohaCounterCovariance (fun _ => 0) g)
    simp [counterCovariance_const]
  | cons l L ih =>
    have ht := ih (fun k hk => hcoeff k (List.mem_cons_of_mem _ hk))
      (fun k hk => hlevel k (List.mem_cons_of_mem _ hk))
    have hl := mul_pos (hcoeff l (by simp)) (hlevel l (by simp))
    have he : finiteLevelSum f (l :: L) =
        fun b => l.1 * realBooleanIndicator (upperLevelBit f l.2) b + finiteLevelSum f L b := by
      funext b
      rfl
    rw [he, counterCovariance_add, counterCovariance_scale]
    exact ⟨(add_pos_of_pos_of_nonneg hl ht.1).le, fun _ => add_pos_of_pos_of_nonneg hl ht.1⟩

private theorem upperLevelBit_increasing {f : (Fin 3 → Bool) → ℝ} (hf : IsBoolIncreasing f)
    (t : ℝ) : IncreasingCubeIndicator (upperLevelBit f t) := by
  intro x y hxy hx
  have hx' : t ≤ f x := of_decide_eq_true hx
  exact decide_eq_true (hx'.trans (hf x y hxy))

private theorem upperLevelBit_nonconstant {f : (Fin 3 → Bool) → ℝ} {t : ℝ}
    (ht : ∃ x y, f x < t ∧ t ≤ f y) : NonconstantCubeIndicator (upperLevelBit f t) := by
  obtain ⟨x, y, hx, hy⟩ := ht
  exact ⟨x, y, by simp [upperLevelBit, hx.not_ge, hy]⟩

private theorem counterCovariance_indicator_pos {f g : (Fin 3 → Bool) → Bool}
    (hf : IncreasingCubeIndicator f) (hg : IncreasingCubeIndicator g)
    (hfn : NonconstantCubeIndicator f) (hgn : NonconstantCubeIndicator g) :
    0 < alohaCounterCovariance (realBooleanIndicator f) (realBooleanIndicator g) := by
  have h := thm6_part4_strict_pa.1 f g hf hg hfn hgn
  have hc : (1 / 40 : ℝ) ≤
      (∑ b, (piCounter b : ℝ) * (if f b && g b then 1 else 0)) -
        (∑ b, (piCounter b : ℝ) * (if f b then 1 else 0)) *
        (∑ b, (piCounter b : ℝ) * (if g b then 1 else 0)) := by
    have hsum (k : (Fin 3 → Bool) → Bool) :
        (∑ b, (piCounter b : ℝ) * (if k b then 1 else 0)) =
        ((∑ b, piCounter b * (if k b then 1 else 0) : ℚ) : ℝ) := by
      push_cast
      apply Finset.sum_congr rfl
      intro b _
      by_cases hb : k b = true <;> simp [hb]
    rw [hsum, hsum, hsum, ← Rat.cast_mul, ← Rat.cast_sub]
    calc
      (1 / 40 : ℝ) = ((1 / 40 : ℚ) : ℝ) := by norm_num
      _ ≤ _ := Rat.cast_le.mpr h
  have hprod : (fun b => realBooleanIndicator f b * realBooleanIndicator g b) =
      realBooleanIndicator (fun b => f b && g b) := by
    funext b
    cases hf' : f b <;> cases hg' : g b <;> simp [realBooleanIndicator, hf', hg']
  rw [alohaCounterCovariance, hprod]
  exact (by norm_num : (0 : ℝ) < 1 / 40).trans_le
    (by simpa only [counterMean, realBooleanIndicator] using hc)

private theorem counterCovariance_level_const (f g : (Fin 3 → Bool) → ℝ) {c : ℝ}
    {L : List (ℝ × ℝ)} (h : ∀ x, f x = c + finiteLevelSum f L x) :
    alohaCounterCovariance f g = alohaCounterCovariance (finiteLevelSum f L) g := by
  conv_lhs => rw [show f = (fun x => c + finiteLevelSum f L x) from funext h]
  rw [counterCovariance_add, counterCovariance_const, zero_add]

/-- Strictly positive association extends from the exact Boolean calculation
to all nonconstant increasing real functions on the cube. -/
theorem aloha_counterexample_strict_real_association {f g : (Fin 3 → Bool) → ℝ}
    (hf : IsBoolIncreasing f) (hg : IsBoolIncreasing g)
    (hfn : ∃ x y, f x ≠ f y) (hgn : ∃ x y, g x ≠ g y) :
    0 < alohaCounterCovariance f g := by
  obtain ⟨c, L, hL, hLf, hrectf⟩ := finite_positive_level_decomposition f
  obtain ⟨d, K, hK, hKg, hrectg⟩ := finite_positive_level_decomposition g
  have hnL : L ≠ [] := by
    intro he
    obtain ⟨x, y, hxy⟩ := hfn
    apply hxy
    rw [hrectf x, hrectf y, he]
    rfl
  have hnK : K ≠ [] := by
    intro he
    obtain ⟨x, y, hxy⟩ := hgn
    apply hxy
    rw [hrectg x, hrectg y, he]
    rfl
  rw [counterCovariance_level_const f g hrectf]
  apply (counterCovariance_level_sum f g L hL ?_).2 hnL
  intro l hl
  rw [counterCovariance_comm, counterCovariance_level_const g _ hrectg]
  apply (counterCovariance_level_sum g _ K hK ?_).2 hnK
  intro k hk
  exact counterCovariance_indicator_pos (upperLevelBit_increasing hg k.2) (upperLevelBit_increasing hf l.2)
    (upperLevelBit_nonconstant (hKg k hk)) (upperLevelBit_nonconstant (hLf l hl))

/-- The four-user obstruction is positively associated for real increasing functions. -/
theorem aloha_counterexample_real_association {f g : (Fin 3 → Bool) → ℝ}
    (hf : IsBoolIncreasing f) (hg : IsBoolIncreasing g) : 0 ≤ alohaCounterCovariance f g := by
  by_cases hfn : ∃ x y, f x ≠ f y
  · by_cases hgn : ∃ x y, g x ≠ g y
    · exact (aloha_counterexample_strict_real_association hf hg hfn hgn).le
    · push Not at hgn
      rw [counterCovariance_comm, show g = (fun _ => g (fun _ => false)) from
        funext fun x => hgn x _, counterCovariance_const]
  · push Not at hfn
    rw [show f = (fun _ => f (fun _ => false)) from funext fun x => hfn x _, counterCovariance_const]

open Lean Elab Command in
run_cmd do
  for n in [``aloha_three_cube_increasing_indicator_count, ``finite_positive_level_decomposition,
      ``aloha_counterexample_strict_real_association, ``aloha_counterexample_real_association] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
