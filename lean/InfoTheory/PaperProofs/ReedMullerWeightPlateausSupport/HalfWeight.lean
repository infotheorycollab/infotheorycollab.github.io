import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.TemplateCoefficients
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.MonomialBasis
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.MinimumDistance
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.DirectionalEnumerator
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Exact and cumulative fixed-degree counts at the half-weight endpoint. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open InfoTheory.Problems.ReedMullerCapacityGeneralDmc ReedMullerGeneralDmc
open Asymptotics Filter Finset

private abbrev Point (m : ℕ) := Fin m → ZMod 2
private abbrev Word (m : ℕ) := Point m → ZMod 2

private def initPoint (m : ℕ) : Point (m+1) →ₗ[ZMod 2] Point m where
  toFun := Fin.init
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def balancedExtension {m : ℕ} (f : Word m) : Word (m+1) :=
  fun x => f (Fin.init x) + x (Fin.last m)

private theorem balancedExtension_mem {m d : ℕ} (hd : 1 ≤ d) {f : Word m}
    (hf : f ∈ reedMullerCode m d) : balancedExtension f ∈ reedMullerCode (m+1) d := by
  change (fun x => f ((initPoint m) x)) + (fun x => x (Fin.last m)) ∈ reedMullerCode (m+1) d
  apply Submodule.add_mem _ (reedMullerCode_comp_linear_dimensions hf (initPoint m))
  apply Submodule.subset_span
  exact ⟨{Fin.last m}, by simpa using hd, by ext x; simp [rmMonomial]⟩

private theorem balancedExtension_weight {m : ℕ} (f : Word m) :
    rmWordWeight (balancedExtension f) = 2^m := by
  classical
  have hflip : ∀ a : ZMod 2, a+1=1 ↔ a≠1 := by decide
  rw [rmWordWeight_snoc]
  have h₀ : (fun z : Point m => balancedExtension f (Fin.snoc z 0)) = f := by
    funext z
    simp [balancedExtension]
  have h₁ : (fun z : Point m => balancedExtension f (Fin.snoc z 1)) = fun z => f z + 1 := by
    funext z
    simp [balancedExtension]
  rw [h₀,h₁]
  unfold rmWordWeight
  simp_rw [hflip]
  rw [Finset.card_filter_add_card_filter_not, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, ZMod.card]

/-- Choosing the new coordinate to have coefficient one gives an
injection from the smaller Reed–Muller space to the exact middle shell. -/
theorem halfWeight_count_lower (m d : ℕ) (hd : 1 ≤ d) :
    Nat.card (reedMullerCode m d) ≤
      Nat.card {g : reedMullerCode (m+1) d // rmWordWeight g.val = 2^m} := by
  let extn (f : reedMullerCode m d) : {g : reedMullerCode (m+1) d // rmWordWeight g.val = 2^m} :=
    ⟨⟨balancedExtension f.val, balancedExtension_mem hd f.property⟩, balancedExtension_weight f.val⟩
  apply Nat.card_le_card_of_injective extn
  intro f g he
  apply Subtype.ext
  funext x
  have e := congrArg (fun h : {g : reedMullerCode (m+1) d // rmWordWeight g.val = 2^m} =>
    h.val.val (Fin.snoc x 0)) he
  simpa [extn,balancedExtension] using e

private theorem reedMuller_card_pow (m d : ℕ) :
    Nat.card (reedMullerCode m d) = 2^(∑ i ∈ range (d+1), m.choose i) := by
  classical
  letI : Fintype (reedMullerCode m d) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2),
    ZMod.card, reedMuller_finrank_eq_binomial_sum]

/-- Both exact and cumulative half-weight counts lie between the code
sizes in dimensions m-1 and m, with the exact finite endpoints. -/
theorem halfWeight_enumerators_sandwich (m d : ℕ) (hd : 1 ≤ d) :
    2^(∑ i ∈ range (d+1), m.choose i) ≤
      Nat.card {g : reedMullerCode (m+1) d // rmWordWeight g.val = 2^m} ∧
    Nat.card {g : reedMullerCode (m+1) d // rmWordWeight g.val = 2^m} ≤
      rmLowWeightCount (m+1) d (2^m) ∧
    rmLowWeightCount (m+1) d (2^m) ≤
      2^(∑ i ∈ range (d+1), (m+1).choose i) := by
  refine ⟨reedMuller_card_pow m d ▸ halfWeight_count_lower m d hd, ?_, ?_⟩
  · unfold rmLowWeightCount
    let inc : {g : reedMullerCode (m+1) d // rmWordWeight g.val = 2^m} →
        {g : reedMullerCode (m+1) d // rmWordWeight g.val ≤ 2^m} := fun g => ⟨g.val, g.property.le⟩
    exact Nat.card_le_card_of_injective inc (fun _ _ h => Subtype.ext (Subtype.mk.inj h))
  · rw [← reedMuller_card_pow (m+1) d]
    unfold rmLowWeightCount
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

theorem halfWeight_log_count_asymptotic {d : ℕ} (hd : 1 ≤ d) :
    ((fun m : ℕ => Real.logb 2 (Nat.card {g : reedMullerCode m d // rmWordWeight g.val = 2^(m-1)}:ℝ) -
      (m.choose d:ℝ)) =O[atTop] (fun m => (m:ℝ)^(d-1))) ∧
    ((fun m : ℕ => Real.logb 2 (rmLowWeightCount m d (2^(m-1)):ℝ) -
      (m.choose d:ℝ)) =O[atTop] (fun m => (m:ℝ)^(d-1))) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k+1 := ⟨d-1,by omega⟩
  simp only [Nat.add_sub_cancel]
  let A (m : ℕ) := Nat.card {g : reedMullerCode m (k+1) // rmWordWeight g.val = 2^(m-1)}
  let B (m : ℕ) := rmLowWeightCount m (k+1) (2^(m-1))
  have hb : ∀ᶠ m in atTop, 2^(∑ i ∈ range (k+2), (m-1).choose i) ≤ A m ∧
      A m ≤ B m ∧ B m ≤ 2^(∑ i ∈ range (k+2), m.choose i) := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    cases m with
    | zero => omega
    | succ m => simpa [A,B,Nat.succ_eq_add_one] using halfWeight_enumerators_sandwich m (k+1) hd
  have hlog (F : ℕ → ℕ)
      (hF : ∀ᶠ m in atTop, 2^(∑ i ∈ range (k+2), (m-1).choose i) ≤ F m ∧
        F m ≤ 2^(∑ i ∈ range (k+2), m.choose i)) :
      (fun m => Real.logb 2 (F m:ℝ) - (m.choose (k+1):ℝ)) =O[atTop] (fun m => (m:ℝ)^k) := by
    refine isBigO_iff.2 ⟨(k:ℝ)+2, ?_⟩
    filter_upwards [hF,eventually_ge_atTop 1] with m h hm
    have hl : (2:ℝ)^(∑ i ∈ range (k+2), (m-1).choose i) ≤ (F m:ℝ) := by exact_mod_cast h.1
    have hu : (F m:ℝ) ≤ (2:ℝ)^(∑ i ∈ range (k+2), m.choose i) := by exact_mod_cast h.2
    have hp : 0 < (F m:ℝ) := (by positivity : 0 < (2:ℝ)^(∑ i ∈ range (k+2), (m-1).choose i)).trans_le hl
    have hl' := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) hl
    have hu' := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) hp hu
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1:ℝ)<2), mul_one] at hl' hu'
    push_cast at hl' hu'
    have hlo := (abs_le.1 (choose_sum_fixed_offset_bound m 1 k hm)).1
    have hhi := (abs_le.1 (choose_sum_fixed_offset_bound m 0 k hm)).2
    simp only [Nat.sub_zero] at hhi
    push_cast at hlo hhi
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (m:ℝ)^k), abs_le]
    exact ⟨by linarith, by nlinarith⟩
  exact ⟨hlog A (hb.mono fun _ h => ⟨h.1,h.2.1.trans h.2.2⟩),
    hlog B (hb.mono fun _ h => ⟨h.1.trans h.2.1,h.2.2⟩)⟩

open Lean in
run_cmd do
  for name in #[``halfWeight_count_lower, ``halfWeight_enumerators_sandwich,
      ``halfWeight_log_count_asymptotic] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
