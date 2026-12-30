import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.BlockFit
import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.BlockSharpBinomial
import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.ScalarCertificates
import Mathlib.Data.Nat.Prime.Infinite
import Lean.Util.CollectAxioms

/-!
# The two normalized-rank infima on the sharp block-fitting layers
-/

open InfoTheory InfoTheory.Known
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.ShannonCapacityComplementProduct

/-- The admissible normalized ranks for the graph side of Theorem 6(b). -/
def graphBlockRanks (r k p : ℕ) : Set ℝ :=
  {x | ∃ (F : Type) (hF : Field F) (b : ℕ) (_ : 1 ≤ b)
         (M : Matrix (JohnsonVertex r k × Fin b) (JohnsonVertex r k × Fin b) F),
      letI := hF
      IsBlockFittingMatrix (modIntGraph r k p) F b M ∧ x = (M.rank : ℝ) / (b : ℝ)}

/-- The admissible normalized ranks for the complement side of Theorem 6(b). -/
def complementInvariantBlockRanks (r k p : ℕ) : Set ℝ :=
  {x | ∃ (F : Type) (hF : Field F) (b : ℕ) (_ : 1 ≤ b)
         (M : Matrix (JohnsonVertex r k × Fin b) (JohnsonVertex r k × Fin b) F),
      letI := hF
      IsBlockFittingMatrix (modIntGraph r k p)ᶜ F b M ∧ IsIntersectionInvariant M ∧
        x = (M.rank : ℝ) / (b : ℝ)}

/-- The manuscript's sharp block-fitting ambient size. -/
noncomputable def sharpBlockLayerSize (p : ℕ) : ℕ :=
  ⌈(p : ℝ) ^ 3 * Real.log (p : ℝ)⌉₊

lemma sharp_block_layer_parameters (p : ℕ) (hp : 4 ≤ p) (hLog : 1 ≤ Real.log (p : ℝ)) :
    let m := p - 1
    let k := p ^ 2 - 1
    let r := sharpBlockLayerSize p
    1 ≤ m ∧ p ≤ k ∧ k / p = m ∧ 2 * (k + m) ≤ r ∧
      (p : ℝ) ^ 3 * Real.log (p : ℝ) ≤ r ∧
      (r : ℝ) ≤ 2 * (p : ℝ) ^ 3 * Real.log (p : ℝ) := by
  intro m k r
  have hpR : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hP2 : p ≤ p ^ 2 := by nlinarith
  have hP4 : 4 * p ^ 2 ≤ p ^ 3 := by
    calc
      _ ≤ p * p ^ 2 := Nat.mul_le_mul_right _ hp
      _ = _ := by ring
  have hR : (p : ℝ) ^ 3 * Real.log (p : ℝ) ≤ r := Nat.le_ceil _
  have hP3R : p ^ 3 ≤ r := by
    have hReal : (p : ℝ) ^ 3 ≤ r :=
      (le_mul_of_one_le_right (by positivity) hLog).trans hR
    exact_mod_cast hReal
  have hNat : k = m * p + m := by
    dsimp only [k, m]
    rw [Nat.sub_mul, one_mul, pow_two]
    have hmul : p ≤ p * p := by nlinarith
    omega
  have hDiv : k / p = m := by
    rw [hNat, mul_comm m p, Nat.mul_add_div (by omega : 0 < p),
      Nat.div_eq_of_lt (by dsimp only [m]; omega : m < p), add_zero]
  have hRup : (r : ℝ) ≤ 2 * (p : ℝ) ^ 3 * Real.log (p : ℝ) := by
    have hNonneg : 0 ≤ (p : ℝ) ^ 3 * Real.log (p : ℝ) :=
      mul_nonneg (by positivity) (by linarith only [hLog])
    have hCeil : (r : ℝ) < (p : ℝ) ^ 3 * Real.log (p : ℝ) + 1 := Nat.ceil_lt_add_one hNonneg
    have hOne : 1 ≤ (p : ℝ) ^ 3 * Real.log (p : ℝ) := by
      have hPow : 1 ≤ (p : ℝ) ^ 3 := one_le_pow₀ (by linarith only [hpR])
      exact (le_mul_of_one_le_right (by positivity) hLog).trans' hPow
    linarith only [hCeil, hOne]
  refine ⟨by dsimp only [m]; omega, ?_, hDiv, ?_, hR, hRup⟩
  · dsimp only [k]
    have hp2 : p + 1 ≤ p ^ 2 := by nlinarith
    omega
  · dsimp only [k, m]
    omega

lemma sharp_block_choose_errors (p : ℕ) (hp : 4 ≤ p) (hLog : 1 ≤ Real.log (p : ℝ)) :
    let m := p - 1
    let k := p ^ 2 - 1
    let r := sharpBlockLayerSize p
    1 - 2 / Real.log (p : ℝ) ≤ (Nat.choose (r - k) m : ℝ) / (Nat.choose r m : ℝ) ∧
      (↑(∑ i ∈ Finset.range (m + 1), Nat.choose r i) : ℝ) / (Nat.choose r m : ℝ) ≤
        1 + 2 / Real.log (p : ℝ) := by
  intro m k r
  obtain ⟨hm, hpk, _, hSize, hr, _⟩ := sharp_block_layer_parameters p hp hLog
  have hrPos : 0 < (r : ℝ) := by
    have : 0 < r := by omega
    exact_mod_cast this
  have hpR : 0 ≤ (p : ℝ) := Nat.cast_nonneg _
  have hLnPos : 0 < Real.log (p : ℝ) := by linarith only [hLog]
  have hmR : (m : ℝ) ≤ p := by exact_mod_cast (Nat.sub_le p 1)
  have hkR : (k : ℝ) ≤ (p : ℝ) ^ 2 := by exact_mod_cast (Nat.sub_le (p ^ 2) 1)
  have hmk : (m : ℝ) * (k : ℝ) ≤ (p : ℝ) ^ 3 := by
    calc
      _ ≤ (p : ℝ) * (p : ℝ) ^ 2 := mul_le_mul hmR hkR (Nat.cast_nonneg _) hpR
      _ = _ := by ring
  have hErrRemove : 2 * (m : ℝ) * (k : ℝ) / (r : ℝ) ≤ 2 / Real.log (p : ℝ) := by
    apply (div_le_div_iff₀ hrPos hLnPos).mpr
    calc
      _ = 2 * (((m : ℝ) * (k : ℝ)) * Real.log (p : ℝ)) := by ring
      _ ≤ 2 * ((p : ℝ) ^ 3 * Real.log (p : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmk hLnPos.le) (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left hr (by norm_num)
  have hErrSum : (m : ℝ) ^ 2 / ((r : ℝ) - (m : ℝ) + 1) ≤ 2 / Real.log (p : ℝ) := by
    have hDenomNat : 2 * m ≤ r := by omega
    have hDenomR : 2 * (m : ℝ) ≤ r := by exact_mod_cast hDenomNat
    have hDenom : 0 < (r : ℝ) - (m : ℝ) + 1 := by linarith only [hDenomR, hrPos]
    have hm2 : (m : ℝ) ^ 2 ≤ (p : ℝ) ^ 3 := by
      have hPow : (m : ℝ) ^ 2 ≤ (p : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hmR 2
      have hOne : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
      exact hPow.trans (by rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hOne)
    apply (div_le_div_iff₀ hDenom hLnPos).mpr
    exact ((mul_le_mul_of_nonneg_right hm2 hLnPos.le).trans hr).trans
      (by linarith only [hDenomR])
  constructor
  · exact (sub_le_sub_left hErrRemove 1).trans
      (choose_remove_div_choose_ge r k m (by exact_mod_cast hrPos) hSize)
  · exact (sum_choose_div_choose_le r m hm (by omega)).trans (add_le_add_right hErrSum 1)

lemma sharp_block_rank_infima_bounds (hHA : HaemersAlonBounds) (p : ℕ) [Fact p.Prime]
    (hp : 4 ≤ p) (hLog : 1 ≤ Real.log (p : ℝ)) :
    let m := p - 1
    let k := p ^ 2 - 1
    let r := sharpBlockLayerSize p
    let graphLower := (Nat.choose (r - k + p - 1) m : ℝ)
    let lower := (Nat.choose (r - k) m : ℝ)
    let base := (Nat.choose r m : ℝ)
    let upper := (↑(∑ i ∈ Finset.range (m + 1), Nat.choose r i) : ℝ)
    graphLower ≤ sInf (graphBlockRanks r k p) ∧ sInf (graphBlockRanks r k p) ≤ base ∧
      lower ≤ sInf (complementInvariantBlockRanks r k p) ∧
      sInf (complementInvariantBlockRanks r k p) ≤ upper := by
  intro m k r graphLower lower base upper
  obtain ⟨hm, hpk, hDiv, hSize, _, _⟩ := sharp_block_layer_parameters p hp hLog
  have hR : 2 * k ≤ r := by omega
  have hmDef : m = p - 1 := rfl
  have hLowerG : ∀ x ∈ graphBlockRanks r k p, graphLower ≤ x := by
    rintro x ⟨F, hF, b, hb, M, hFit, rfl⟩
    let : Field F := hF
    have hChoose : Nat.choose (r - k + p - 1) m ≤ indepNumber (modIntGraph r k p) := by
      rw [hmDef]
      exact indepNumber_modIntGraph_ge_choose r k p (by omega) hpk hR
    have hChooseR : graphLower ≤ (indepNumber (modIntGraph r k p) : ℝ) := by
      dsimp only [graphLower]
      exact_mod_cast hChoose
    exact hChooseR.trans
      ((le_shannonCapacity _).trans (hHA.shannon_le_block_rank F _ b hb M hFit))
  have hLowerC : ∀ x ∈ complementInvariantBlockRanks r k p, lower ≤ x := by
    rintro x ⟨F, hF, b, hb, M, hFit, hInv, rfl⟩
    let : Field F := hF
    have hRank := intersection_invariant_block_rank_normalized r k p b
      (by omega) (by omega) hR hb M hFit hInv
    rw [hDiv] at hRank
    exact hRank
  obtain ⟨A, hAfit, hArank⟩ := prime_scalar_block_certificate r p
  obtain ⟨B, hBfit, hBinv, hBrank⟩ := rational_scalar_complement_certificate r k p m (by omega) hDiv
  have hA : (A.rank : ℝ) ∈ graphBlockRanks r k p :=
    ⟨ZMod p, inferInstance, 1, le_rfl, A, hAfit, by simp⟩
  have hB : (B.rank : ℝ) ∈ complementInvariantBlockRanks r k p :=
    ⟨ℚ, inferInstance, 1, le_rfl, B, hBfit, hBinv, by simp⟩
  have hArankR : (A.rank : ℝ) ≤ base := by
    dsimp only [base, m]
    exact_mod_cast hArank
  have hBrankR : (B.rank : ℝ) ≤ upper := by
    dsimp only [upper]
    exact_mod_cast hBrank
  exact ⟨le_csInf ⟨_, hA⟩ hLowerG, (csInf_le ⟨graphLower, hLowerG⟩ hA).trans hArankR,
    le_csInf ⟨_, hB⟩ hLowerC, (csInf_le ⟨lower, hLowerC⟩ hB).trans hBrankR⟩

/-- Both normalized-rank infima are asymptotic to the same binomial coefficient
along any unbounded sequence of primes. -/
theorem sharp_block_rank_infima (hHA : HaemersAlonBounds) (p : ℕ → ℕ)
    (hPrime : ∀ n, (p n).Prime) (hInf : Filter.Tendsto p Filter.atTop Filter.atTop) :
    let r := fun n => sharpBlockLayerSize (p n)
    let k := fun n => (p n) ^ 2 - 1
    let base := fun n => (Nat.choose (r n) (p n - 1) : ℝ)
    Filter.Tendsto (fun n => sInf (graphBlockRanks (r n) (k n) (p n)) / base n) Filter.atTop (nhds 1) ∧
      Filter.Tendsto (fun n =>
        sInf (complementInvariantBlockRanks (r n) (k n) (p n)) / base n) Filter.atTop (nhds 1) := by
  intro r k base
  have hP : Filter.Tendsto (fun n => (p n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hInf
  have hLog := Real.tendsto_log_atTop.comp hP
  have hError : Filter.Tendsto (fun n => 2 / Real.log (p n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hLog
  have hOne : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 1) :=
    tendsto_const_nhds
  have hLeft : Filter.Tendsto (fun n => 1 - 2 / Real.log (p n : ℝ)) Filter.atTop (nhds 1) := by
    simpa using hOne.sub hError
  have hRight : Filter.Tendsto (fun n => 1 + 2 / Real.log (p n : ℝ)) Filter.atTop (nhds 1) := by
    simpa using hOne.add hError
  have hSandwich : ∀ᶠ n in Filter.atTop,
      let low := 1 - 2 / Real.log (p n : ℝ)
      let high := 1 + 2 / Real.log (p n : ℝ)
      let R := sInf (graphBlockRanks (r n) (k n) (p n)) / base n
      let Q := sInf (complementInvariantBlockRanks (r n) (k n) (p n)) / base n
      (low ≤ R ∧ R ≤ high) ∧ (low ≤ Q ∧ Q ≤ high) := by
    filter_upwards [hInf.eventually (Filter.eventually_ge_atTop 4),
      hLog.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with n hpn hlog
    change 1 ≤ Real.log (p n : ℝ) at hlog
    let : Fact (p n).Prime := ⟨hPrime n⟩
    obtain ⟨hm, hpk, hDiv, hSize, _, _⟩ := sharp_block_layer_parameters (p n) hpn hlog
    obtain ⟨hLowerR, hUpperR, hLowerQ, hUpperQ⟩ :=
      sharp_block_rank_infima_bounds hHA (p n) hpn hlog
    obtain ⟨hErrL, hErrU⟩ := sharp_block_choose_errors (p n) hpn hlog
    have hmLe : p n - 1 ≤ sharpBlockLayerSize (p n) := by omega
    have hBase : 0 < base n := Nat.cast_pos.mpr (Nat.choose_pos hmLe)
    have hErrorNN : 0 ≤ 2 / Real.log (p n : ℝ) := div_nonneg (by norm_num) (by linarith only [hlog])
    have hSub : (Nat.choose (r n - k n) (p n - 1) : ℝ) ≤
        (Nat.choose (r n - k n + p n - 1) (p n - 1) : ℝ) := by
      exact_mod_cast Nat.choose_le_choose (p n - 1)
        (by omega : r n - k n ≤ r n - k n + p n - 1)
    refine ⟨⟨hErrL.trans (div_le_div_of_nonneg_right (hSub.trans hLowerR) hBase.le), ?_⟩,
      ⟨hErrL.trans (div_le_div_of_nonneg_right hLowerQ hBase.le),
        (div_le_div_of_nonneg_right hUpperQ hBase.le).trans hErrU⟩⟩
    exact (div_le_one hBase).mpr hUpperR |>.trans (le_add_of_nonneg_right hErrorNN)
  exact ⟨hLeft.squeeze' hRight (hSandwich.mono fun _ h => h.1.1)
      (hSandwich.mono fun _ h => h.1.2),
    hLeft.squeeze' hRight (hSandwich.mono fun _ h => h.2.1)
      (hSandwich.mono fun _ h => h.2.2)⟩

/-- The prime index used in the sharp family admits an unbounded sequence. -/
theorem exists_sharp_prime_sequence :
    ∃ p : ℕ → ℕ, (∀ n, (p n).Prime) ∧ Filter.Tendsto p Filter.atTop Filter.atTop := by
  choose p hp hprime using Nat.exists_infinite_primes
  exact ⟨p, hprime, Filter.tendsto_atTop_mono hp Filter.tendsto_id⟩

end InfoTheory.PaperProofs.ShannonCapacityComplementProduct

open Lean InfoTheory.PaperProofs.ShannonCapacityComplementProduct in
run_cmd do
  for decl in #[``sharp_block_rank_infima_bounds, ``sharp_block_rank_infima, ``exists_sharp_prime_sequence] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
