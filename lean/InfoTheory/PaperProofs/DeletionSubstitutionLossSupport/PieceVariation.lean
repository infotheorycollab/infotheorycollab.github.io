import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.InteriorVariation

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real
open InfoTheory
variable {n m k : ℕ} {q : ℝ} (hq : q ∈ Interior)

theorem extract_variation (L : ℕ) (x u : Word n) (z v : Word m) :
    variation L (extract (Fin.append u v) (Fin.append x z)) ≤
      variation L (extract u x) + L + variation L (extract v z) := by
  have he : List.ofFn (extract (Fin.append u v) (Fin.append x z)) =
      List.ofFn (Fin.append (extract u x) (extract v z)) := by
    rw [ofFn_extract,ofFn_append,ofFn_extract,ofFn_extract,survivors_append]
  have aux {a b : ℕ} (w : Word a) (r : Word b) (h : List.ofFn w = List.ofFn r) :
      variation L w = variation L r := by
    have hh : a = b := by simpa using congrArg List.length h
    subst b
    rw [List.ofFn_injective h]
  rw [aux _ _ he]
  exact variation_append _ _ _

theorem avg_le (L : ℕ) (x : Word n) : avgVariation hq L x ≤ n*q := by
  rw [← count_mean hq n]
  exact Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left
    (by exact_mod_cast variation_le (extract u x) L) ((masks hq n).nonneg u)

theorem avg_append (L : ℕ) (x : Word n) (z : Word m) :
    avgVariation hq L (Fin.append x z) ≤ avgVariation hq L x + L + avgVariation hq L z := by
  unfold avgVariation
  rw [word_sum]
  calc
    _ ≤ ∑ u, (masks hq n).pmf u * ∑ v, (masks hq m).pmf v *
        ((variation L (extract u x):ℝ) + L + variation L (extract v z)) := by
      apply Finset.sum_le_sum
      intro u _
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro v _
      rw [append_masks,← mul_assoc]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast extract_variation L x u z v)
        (mul_nonneg ((masks hq n).nonneg _) ((masks hq m).nonneg _))
    _ = _ := by
      simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,ProbDist.sum_one,one_mul]

noncomputable def segmentVariation (P : ProbDist (Word n)) (L a k : ℕ) :=
  ∑ x, P.pmf x * avgVariation hq L (segment a k x)

theorem piece_variation (P : ProbDist (Word n)) (L a k : ℕ) :
    segmentVariation hq P L a k ≤ k*q := by
  apply le_trans (b := ∑ x, P.pmf x * ((k:ℝ)*q))
    (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (avg_le hq L _) (P.nonneg _))
  rw [← Finset.sum_mul,P.sum_one,one_mul]

theorem piece_cut (P : ProbDist (Word n)) (L a k m : ℕ) :
    segmentVariation hq P L a (k+m) ≤
      segmentVariation hq P L a k + L + segmentVariation hq P L (a+k) m := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun x _ =>
    mul_le_mul_of_nonneg_left (avg_append hq L (segment a k x) (segment (a+k) m x)) (P.nonneg x)
  simp only [← segment_append, mul_add,Finset.sum_add_distrib,← Finset.sum_mul,P.sum_one,one_mul] at h
  exact h

theorem piece_sum (P : ProbDist (Word n)) (L p t : ℕ) (ht : (t+2)*p ≤ n) :
    segmentVariation hq P L 0 n ≤
      (p:ℝ)*q + L + (∑ i ∈ Finset.range t,
        (segmentVariation hq P L ((i+1)*p) p + L)) + ((n-(t+1)*p:ℕ):ℝ)*q := by
  let F (i : ℕ) := segmentVariation hq P L ((i+1)*p) (n-(i+1)*p)
  have he (i : ℕ) (hi : i ∈ Finset.range t) :
      F i - F (i+1) ≤ segmentVariation hq P L ((i+1)*p) p + L := by
    have h := (Nat.mul_le_mul_right p (show i+1+1 ≤ t+2 by
      have := Finset.mem_range.mp hi; omega)).trans ht
    rw [Nat.succ_mul (i+1)] at h
    have hh := piece_cut hq P L ((i+1)*p) p (n-((i+1)*p+p))
    rw [show p + (n-((i+1)*p+p)) = n-(i+1)*p by omega] at hh
    unfold F
    rw [Nat.succ_mul (i+1)]
    exact sub_le_iff_le_add.mpr hh
  have hsum := Finset.sum_le_sum he
  rw [Finset.sum_range_sub'] at hsum
  have hp : p ≤ n := le_trans (by nlinarith : p ≤ (t+2)*p) ht
  have h0 := piece_cut hq P L 0 p (n-p)
  rw [Nat.add_sub_of_le hp,Nat.zero_add] at h0
  have h1 : F 0 = segmentVariation hq P L p (n-p) := by simp [F]
  rw [h1] at hsum
  have h2 : F t ≤ ((n-(t+1)*p:ℕ):ℝ)*q := piece_variation hq P L _ _
  linarith [piece_variation hq P L 0 p]

run_cmd do
  for result in #[``extract_variation, ``avg_le, ``avg_append, ``piece_variation, ``piece_cut, ``piece_sum] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
