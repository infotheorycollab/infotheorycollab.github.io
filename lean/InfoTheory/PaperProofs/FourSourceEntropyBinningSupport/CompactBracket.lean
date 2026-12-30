import Mathlib.Data.Nat.Find
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic
import Lean.Util.CollectAxioms

/-! A compact upper relaxation and a terminating rational bracket search for Theorem 6(c). -/

namespace InfoTheory.PaperProofs.FourSourceEntropyBinning

open Filter Topology

open scoped BigOperators

/-- On a compact parameter set, any score strictly above the feasible maximum forces a
    positive constraint violation, uniformly over the offending parameters. -/
theorem compactRelaxation_upper {A : Type*} [TopologicalSpace A] {K : Set A}
    (hK : IsCompact K) {score violation : A → ℝ} (hs : Continuous score) (hv : Continuous violation)
    {s : ℝ} (hmax : ∀ x ∈ K, violation x ≤ 0 → score x ≤ s) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, violation x ≤ δ → score x ≤ s + ε := by
  let D : Set A := K ∩ { x | s + ε ≤ score x }
  by_cases hD : D.Nonempty
  · have hDcompact : IsCompact D := hK.inter_right (isClosed_le continuous_const hs)
    obtain ⟨x₀, hx₀, hmin⟩ := hDcompact.exists_isMinOn hD hv.continuousOn
    have hpos : 0 < violation x₀ := by
      by_contra! hn
      exact (not_lt_of_ge (hmax x₀ hx₀.1 hn)) (lt_of_lt_of_le (by linarith) hx₀.2)
    refine ⟨violation x₀ / 2, by positivity, fun x hx hδ => ?_⟩
    by_contra! hscore
    have hmem : x ∈ D := ⟨hx, hscore.le⟩
    linarith [isMinOn_iff.mp hmin x hmem]
  · refine ⟨1, by norm_num, fun x hx _ => ?_⟩
    by_contra! hscore
    exact hD ⟨x, hx, hscore.le⟩

/-- Finite grid, rational score, and rational constraint evaluation at each precision. -/
structure RationalOuterGrid (A : Type*) [DecidableEq A] where
  points : ℕ → Finset A
  score : ℕ → A → ℚ
  violation : ℕ → A → ℚ
  error : ℕ → ℚ

def RationalOuterGrid.relaxed {A : Type*} [DecidableEq A] (G : RationalOuterGrid A) (n : ℕ) : Finset A :=
  (G.points n).filter fun x => G.violation n x ≤ 2 * G.error n

/-- The rational maximization over relaxed grid points, plus its discretization margin. -/
def RationalOuterGrid.upper {A : Type*} [DecidableEq A] (G : RationalOuterGrid A) (n : ℕ)
    (hn : (G.relaxed n).Nonempty) : ℚ :=
  (G.relaxed n).sup' hn (G.score n) + 2 * G.error n

theorem RationalOuterGrid.admits_near_maximizer {A T : Type*} [DecidableEq A]
    (G : RationalOuterGrid A) (lift : A → T) (F V : T → ℝ) (n : ℕ) {x : T} (hx : V x ≤ 0)
    (hcover : ∃ y ∈ G.points n, |F (lift y) - F x| ≤ (G.error n : ℝ) ∧
      |V (lift y) - V x| ≤ (G.error n : ℝ))
    (heval : ∀ y ∈ G.points n, |(G.score n y : ℝ) - F (lift y)| ≤ (G.error n : ℝ) ∧
      |(G.violation n y : ℝ) - V (lift y)| ≤ (G.error n : ℝ)) :
    ∃ y ∈ G.relaxed n, F x ≤ (G.score n y : ℝ) + 2 * (G.error n : ℝ) := by
  obtain ⟨y, hy, hF, hV⟩ := hcover
  obtain ⟨hscore, hviolation⟩ := heval y hy
  have hkept : (G.violation n y : ℝ) ≤ 2 * (G.error n : ℝ) := by
    linarith [(abs_le.mp hviolation).2, (abs_le.mp hV).2]
  refine ⟨y, Finset.mem_filter.mpr ⟨hy, by exact_mod_cast hkept⟩, ?_⟩
  linarith [(abs_le.mp hF).1, (abs_le.mp hscore).1]

theorem RationalOuterGrid.upper_sound {A T : Type*} [DecidableEq A]
    (G : RationalOuterGrid A) (lift : A → T) (F V : T → ℝ) (n : ℕ) {x : T} (hx : V x ≤ 0)
    (hcover : ∃ y ∈ G.points n, |F (lift y) - F x| ≤ (G.error n : ℝ) ∧
      |V (lift y) - V x| ≤ (G.error n : ℝ))
    (heval : ∀ y ∈ G.points n, |(G.score n y : ℝ) - F (lift y)| ≤ (G.error n : ℝ) ∧
      |(G.violation n y : ℝ) - V (lift y)| ≤ (G.error n : ℝ))
    (hn : (G.relaxed n).Nonempty) : F x ≤ (G.upper n hn : ℝ) := by
  obtain ⟨y, hy, hF⟩ := G.admits_near_maximizer lift F V n hx hcover heval
  have hs := Finset.le_sup' (G.score n) hy
  have hsR : (G.score n y : ℝ) ≤ (((G.relaxed n).sup' hn (G.score n) : ℚ) : ℝ) := by exact_mod_cast hs
  unfold RationalOuterGrid.upper
  push_cast
  linarith

/-- The relaxed upper bounds converge to the certified support maximum, without an a priori
    rate for the convergence of the constraint relaxation. -/
theorem RationalOuterGrid.upper_tendsto {A T : Type*} [DecidableEq A] [TopologicalSpace T]
    (G : RationalOuterGrid A) (lift : A → T) {K : Set T} (hK : IsCompact K)
    {F V : T → ℝ} (hF : Continuous F) (hV : Continuous V) {s : ℝ}
    (hmax : ∀ x ∈ K, V x ≤ 0 → F x ≤ s)
    (hlift : ∀ n y, y ∈ G.points n → lift y ∈ K)
    (heval : ∀ n y, y ∈ G.points n → |(G.score n y : ℝ) - F (lift y)| ≤ (G.error n : ℝ) ∧
      |(G.violation n y : ℝ) - V (lift y)| ≤ (G.error n : ℝ))
    (herror : Tendsto (fun n => (G.error n : ℝ)) atTop (𝓝 0))
    (hn : ∀ n, (G.relaxed n).Nonempty) (hs : ∀ n, s ≤ (G.upper n (hn n) : ℝ)) :
    Tendsto (fun n => (G.upper n (hn n) : ℝ)) atTop (𝓝 s) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (hs n), fun a ha => ?_⟩
  obtain ⟨δ, hδ, hrelax⟩ := compactRelaxation_upper hK hF hV hmax
    (ε := (a - s) / 2) (by linarith)
  have hsmall : 0 < min (δ / 3) ((a - s) / 6) := lt_min (by linarith) (by linarith)
  filter_upwards [(tendsto_order.mp herror).2 _ hsmall] with n hnSmall
  have hδn : (G.error n : ℝ) < δ / 3 := hnSmall.trans_le (min_le_left _ _)
  have hεn : (G.error n : ℝ) < (a - s) / 6 := hnSmall.trans_le (min_le_right _ _)
  obtain ⟨y, hy, hvalue⟩ := Finset.exists_mem_eq_sup' (hn n) (G.score n)
  have hp : y ∈ G.points n := (Finset.mem_filter.mp hy).1
  have hkeep : (G.violation n y : ℝ) ≤ 2 * (G.error n : ℝ) := by
    exact_mod_cast (Finset.mem_filter.mp hy).2
  have hVr : V (lift y) ≤ δ := by linarith [(abs_le.mp (heval n y hp).2).1]
  have hyUpper := hrelax (lift y) (hlift n y hp) hVr
  have hFapprox := (abs_le.mp (heval n y hp).1).2
  unfold RationalOuterGrid.upper
  rw [hvalue]
  push_cast
  linarith

/-- Take the midpoint of the first rational bracket at the requested precision. The proof of
    eventual success justifies termination but is erased on execution. -/
def rationalBracketAt (lower upper : ℕ → ℚ) (ε : ℚ)
    (hclose : ∃ n, upper n - lower n ≤ 2 * ε) : ℚ :=
  let n := Nat.find hclose
  (lower n + upper n) / 2

/-- The returned midpoint approximates every real in the certified brackets. -/
theorem rationalBracketAt_error (lower upper : ℕ → ℚ) (ε : ℚ)
    (hclose : ∃ n, upper n - lower n ≤ 2 * ε) {s : ℝ}
    (hlo : ∀ n, (lower n : ℝ) ≤ s) (hhi : ∀ n, s ≤ (upper n : ℝ)) :
    |(rationalBracketAt lower upper ε hclose : ℝ) - s| ≤ (ε : ℝ) := by
  let n := Nat.find hclose
  have hgapQ : upper n - lower n ≤ 2 * ε := Nat.find_spec hclose
  have hgap : (upper n : ℝ) - (lower n : ℝ) ≤ 2 * (ε : ℝ) := by exact_mod_cast hgapQ
  change |(((lower n + upper n) / 2 : ℚ) : ℝ) - s| ≤ (ε : ℝ)
  rw [Rat.cast_div, Rat.cast_add, Rat.cast_ofNat, abs_le]
  exact ⟨by linarith [hlo n, hhi n], by linarith [hlo n, hhi n]⟩

private theorem rationalBracket_exists (lower upper : ℕ → ℚ) {ε : ℚ} (hε : 0 < ε) {s : ℝ}
    (hLower : Tendsto (fun n => (lower n : ℝ)) atTop (𝓝 s))
    (hUpper : Tendsto (fun n => (upper n : ℝ)) atTop (𝓝 s)) :
    ∃ n, upper n - lower n ≤ 2 * ε := by
  have hεR : 0 < (ε : ℝ) := by exact_mod_cast hε
  have hlo := (tendsto_order.mp hLower).1 (s - (ε : ℝ)) (by linarith)
  have hhi := (tendsto_order.mp hUpper).2 (s + (ε : ℝ)) (by linarith)
  obtain ⟨n, h₁, h₂⟩ := (hlo.and hhi).exists
  have hgap : (upper n : ℝ) - (lower n : ℝ) ≤ 2 * (ε : ℝ) := by linarith
  exact ⟨n, by exact_mod_cast hgap⟩

/-- Convergence of the rational lower and upper bounds guarantees termination of the search. -/
def rationalSupportFromBrackets (lower upper : ℕ → ℚ) (ε : ℚ) (hε : 0 < ε) {s : ℝ}
    (hLower : Tendsto (fun n => (lower n : ℝ)) atTop (𝓝 s))
    (hUpper : Tendsto (fun n => (upper n : ℝ)) atTop (𝓝 s)) : ℚ :=
  rationalBracketAt lower upper ε (rationalBracket_exists lower upper hε hLower hUpper)

/-- The executable search gives a uniform rational estimate whenever the certified bounds
    converge to the same value. -/
theorem rationalSupportFromBrackets_error (lower upper : ℕ → ℚ) (ε : ℚ) (hε : 0 < ε) {s : ℝ}
    (hLower : Tendsto (fun n => (lower n : ℝ)) atTop (𝓝 s))
    (hUpper : Tendsto (fun n => (upper n : ℝ)) atTop (𝓝 s))
    (hlo : ∀ n, (lower n : ℝ) ≤ s) (hhi : ∀ n, s ≤ (upper n : ℝ)) :
    |(rationalSupportFromBrackets lower upper ε hε hLower hUpper : ℝ) - s| ≤ (ε : ℝ) :=
  rationalBracketAt_error lower upper ε _ hlo hhi

open Lean in
run_cmd do
  for decl in [``compactRelaxation_upper, ``RationalOuterGrid.upper_sound, ``RationalOuterGrid.upper_tendsto,
      ``rationalBracketAt_error, ``rationalSupportFromBrackets_error] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FourSourceEntropyBinning
