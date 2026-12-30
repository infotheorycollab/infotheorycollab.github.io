import InfoTheory.Known.Certificates.TwoObserverDmcCapacity
import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.Cut

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

open InfoTheory.Problems.TwoObserverDmcCapacity Known.Certificates.TwoObserverDmcCapacity
private lemma log2_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : log2 a ≤ log2 b := by
  unfold log2
  exact div_le_div_of_nonneg_right (Real.log_le_log ha hab) (Real.log_pos one_lt_two).le

private lemma log2_two_rpow (t : ℝ) : log2 ((2 : ℝ) ^ t) = t := by
  unfold log2
  rw [Real.log_rpow (by norm_num)]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp

private lemma log2_four_mul {x : ℝ} (hx : 0 < x) : log2 (4 * x) = 2 + log2 x := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hlog4 : log2 4 = 2 := by
    unfold log2
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    push_cast
    field_simp
  unfold log2 at hlog4 ⊢
  rw [Real.log_mul (by norm_num) hx.ne', add_div]
  linarith

private lemma floor_two_rpow_ge_half (t : ℝ) :
    (2 : ℝ) ^ t / 2 ≤ (Nat.max 1 (Nat.floor ((2 : ℝ) ^ t)) : ℝ) := by
  have hfl : (2 : ℝ) ^ t - 1 < (Nat.floor ((2 : ℝ) ^ t) : ℝ) := Nat.sub_one_lt_floor _
  have hfl_le : (Nat.floor ((2 : ℝ) ^ t) : ℝ) ≤ (Nat.max 1 (Nat.floor ((2 : ℝ) ^ t)) : ℝ) := by
    exact_mod_cast le_max_right 1 _
  have h1_le : (1 : ℝ) ≤ (Nat.max 1 (Nat.floor ((2 : ℝ) ^ t)) : ℝ) := by
    exact_mod_cast le_max_left 1 _
  by_cases h2 : (2 : ℝ) ^ t ≤ 2 <;> linarith

private lemma max_one_floor_le_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    (Nat.max 1 (Nat.floor x) : ℝ) ≤ x := by
  have hfl : (Nat.floor x : ℝ) ≤ x := Nat.floor_le (by linarith)
  unfold Nat.max
  rw [Nat.cast_max]
  exact max_le (by exact_mod_cast hx) hfl

def labels (a : ℝ) := Nat.max 1 (Nat.floor ((2:ℝ) ^ a))

lemma labels_size {a : ℝ} (ha : 0 ≤ a) :
    a - 2 ≤ log2 (labels a) ∧ log2 (labels a) ≤ a := by
  have hp : 0 < (labels a : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 _)
  have he := log2_mono hp (max_one_floor_le_of_one_le
    (Real.one_le_rpow one_le_two ha))
  rw [log2_two_rpow] at he
  have hf : (2:ℝ)^a ≤ 4 * labels a := by
    unfold labels at *
    linarith [floor_two_rpow_ge_half a]
  have hl := log2_mono (by positivity) hf
  rw [log2_two_rpow, log2_four_mul hp] at hl
  exact ⟨by linarith,he⟩

private theorem limit_bound {r v : ℝ} (hr : 0 ≤ r)
    (h : ∀ ε > (0:ℝ), ∃ N : ℕ, ∀ n ≥ N,
      n*r - 3 - ε*(n*r) ≤ n*(v+ε)) : r ≤ v := by
  by_contra! hrv
  let ε := (r-v)/(2*(r+1))
  have he : 0 < ε := div_pos (by linarith) (by linarith)
  obtain ⟨N,hN⟩ := h ε he
  obtain ⟨n,hn⟩ := exists_nat_gt (max (N:ℝ) (6/(r-v)))
  have hk : N ≤ n := by exact_mod_cast (le_max_left _ _).trans hn.le
  have ha := (div_lt_iff₀ (sub_pos.mpr hrv)).mp ((le_max_right _ _).trans_lt hn)
  have hb : ε * (2*(r+1)) = r-v := div_mul_cancel₀ _ (by linarith)
  linarith [hN n hk, congrArg (fun a : ℝ => (n:ℝ)*a) hb]

theorem cut_set {G : Type} [Fintype G] [AddCommGroup G] (ν : ProbDist G)
    {R₁ R₂ : ℝ} (h₁ : 0 ≤ R₁) (h₂ : 0 ≤ R₂) :
    twoObserverCapacity (km ν) R₁ R₂ ≤ min (log2 (Fintype.card G))
      (min R₂ (log2 (Fintype.card G) - shannonEntropy ν + R₁)) := by
  apply le_min (twoObserverCapacity_le_log_card_input _ _ _)
  refine csSup_le ⟨0, isTwoObserverAchievable_zero _ _ _⟩ ?_
  intro r hr
  change IsTwoObserverAchievable (km ν) R₁ R₂ r at hr
  apply limit_bound hr.1
  intro ε he
  obtain ⟨N,hN⟩ := hr.2 ε he
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨enc,o,p,d,hd⟩ := hN n hn
  let M := labels (n*r)
  let K := labels (n*(R₁+ε))
  let L := labels (n*(R₂+ε))
  have hn' (a : ℝ) : NeZero (labels a) :=
    ⟨(lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 _)).ne'⟩
  letI : NeZero M := hn' _
  letI : NeZero K := hn' _
  letI : NeZero L := hn' _
  have hc := finite_cut (M := M) (K := K) (L := L) ν enc o p d
  have hm := labels_size (mul_nonneg (Nat.cast_nonneg n) hr.1)
  have hk := labels_size (mul_nonneg (Nat.cast_nonneg n) (add_nonneg h₁ he.le))
  have hl := labels_size (mul_nonneg (Nat.cast_nonneg n) (add_nonneg h₂ he.le))
  change twoObserverAvgError (km ν) n M K L enc o p d ≤ ε at hd
  have hh := mul_le_mul hd hm.2 (show 0 ≤ log2 M by
    unfold log2
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne M) : 1 ≤ M))) (Real.log_pos one_lt_two).le) he.le
  have hc₁ := hc.trans (min_le_left _ _)
  have hc₂ := hc.trans (min_le_right _ _)
  rcases le_total R₂ (log2 (Fintype.card G) - shannonEntropy ν + R₁) with h | h
  · rw [min_eq_left h]
    linarith only [hc₁, hm.1, hl.2, hh]
  · rw [min_eq_right h]
    linarith only [hc₂, hm.1, hk.2, hh]

open Lean in
run_cmd do
  for n in #[``cut_set] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
