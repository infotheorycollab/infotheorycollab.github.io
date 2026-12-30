import InfoTheory.PaperProofs.QaryGvBoundAlphabet41Support.BucketLaw
import Mathlib.Analysis.SpecificLimits.Basic

open Filter Finset
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.QaryGvBoundAlphabet41

/-- The floor degree has the prescribed ratio. On the tail of a tower of
genus ratio one sixth it lies above twice the genus and below twice the
blocklength. -/
theorem orderTwoDegree_asymptotics (n g : ℕ → ℕ) {a : ℝ}
    (ha₀ : 1 / 3 < a) (ha₁ : a < 2)
    (hn : Tendsto n atTop atTop)
    (hg : Tendsto (fun k => (g k : ℝ) / n k) atTop (𝓝 (1 / 6))) :
    let m (k : ℕ) := ⌊a * (n k : ℝ)⌋₊
    Tendsto (fun k => (m k : ℝ) / n k) atTop (𝓝 a) ∧
      ∀ᶠ k in atTop, 0 < n k ∧ 2 * g k ≤ m k ∧ m k < 2 * n k := by
  dsimp only
  let m (k : ℕ) := ⌊a * (n k : ℝ)⌋₊
  have hnR : Tendsto (fun k => (n k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hm : Tendsto (fun k => (m k : ℝ) / n k) atTop (𝓝 a) :=
    (tendsto_nat_floor_mul_div_atTop (show 0 ≤ a by linarith)).comp hnR
  refine ⟨hm, ?_⟩
  have h2g : Tendsto (fun k => 2 * ((g k : ℝ) / n k)) atTop (𝓝 (1 / 3)) := by
    convert hg.const_mul (2 : ℝ) using 1 <;> norm_num
  filter_upwards [hn.eventually (eventually_gt_atTop (0 : ℕ)), h2g.eventually_lt hm ha₀,
    hm.eventually_lt_const ha₁] with k hnk hlo hhi
  have hpos : (0 : ℝ) < n k := Nat.cast_pos.mpr hnk
  have hlow : 2 * (g k : ℝ) < (m k : ℝ) := by
    rw [← mul_div_assoc] at hlo
    exact (div_lt_div_iff_of_pos_right hpos).mp hlo
  have hhigh : (m k : ℝ) < 2 * (n k : ℝ) := (div_lt_iff₀ hpos).mp hhi
  have hloNat : 2 * g k < m k := by exact_mod_cast hlow
  exact ⟨hnk, hloNat.le, by exact_mod_cast hhigh⟩

/-- Order-two jet evaluation is injective once the divisor degree is below
twice the number of evaluation places, since an element in its kernel has
two prescribed zeros at every evaluation place. -/
theorem orderTwoJetEval_injective_of_degree {F K : Type*} [AddCommGroup F] [AddCommGroup K]
    [DecidableEq K] {n m : ℕ} (ev : F →+ (Fin n → K × K))
    (hm : m < 2 * n)
    (hDegree : ∀ f, f ≠ 0 → (∑ i, prefixLengthTwo (ev f i) 0) ≤ m) :
    Function.Injective ev := by
  intro f g he
  by_contra hfg
  have hz : ev (f - g) = 0 := by rw [map_sub, he, sub_self]
  have h := hDegree (f - g) (sub_ne_zero.mpr hfg)
  rw [hz] at h
  simp only [Pi.zero_apply, prefixLengthTwo, if_true, sum_const, card_univ,
    Fintype.card_fin, Nat.nsmul_eq_mul] at h
  omega

open Lean in
run_cmd do
  for result in #[``orderTwoDegree_asymptotics, ``orderTwoJetEval_injective_of_degree] do
    for ax in ← collectAxioms result do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{result} depends on disallowed axiom {ax}"

end InfoTheory.PaperProofs.QaryGvBoundAlphabet41
