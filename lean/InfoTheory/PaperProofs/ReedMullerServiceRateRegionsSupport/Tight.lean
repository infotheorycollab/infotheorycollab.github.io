module

public import InfoTheory.PaperProofs.ReedMullerServiceRateRegionsSupport.PairBounds
import Mathlib.Tactic.Linarith

/-!
# Equality on a two-object supporting line

An allocating pair attaining a strictly positive server price bound
uses every server to capacity and assigns mass only to tight routes.
-/

@[expose] public section
open Finset
namespace InfoTheory.PaperProofs.ReedMullerServiceRateRegions

theorem equal_summands {X : Type} [Fintype X] {f g : X → ℝ} (h : ∀ x, f x ≤ g x)
    (he : ∑ x, f x = ∑ x, g x) (x : X) : f x = g x := by
  by_contra hn
  exact (sum_lt_sum (fun x _ => h x) ⟨x,mem_univ _,lt_of_le_of_ne (h x) hn⟩).ne he

variable {m r : ℕ}

noncomputable def usage (f : Finset (Cube m) → ℝ) (x : Cube m) :=
  ∑ R, if x ∈ R then f R else 0

def Valid (I : Object r m) (f : Finset (Cube m) → ℝ) :=
  (∀ R, 0 ≤ f R) ∧ (∀ R, f R ≠ 0 → Recover (monomial r m) I R)

theorem Valid.usage_nonneg {I : Object r m} {f : Finset (Cube m) → ℝ} (hf : Valid I f)
    (x : Cube m) : 0 ≤ usage f x :=
  sum_nonneg fun _ _ => by split <;> first | exact hf.1 _ | exact le_rfl

theorem Valid.charged {I : Object r m} {f : Finset (Cube m) → ℝ} (hf : Valid I f)
    {w : Cube m → ℝ} {a : ℝ} (hi : ∀ R, Recover (monomial r m) I R → a ≤ ∑ x ∈ R, w x) :
    a * ∑ R, f R ≤ ∑ x, w x * usage f x ∧
    (a * ∑ R, f R = ∑ x, w x * usage f x → ∀ R, f R ≠ 0 → a = ∑ x ∈ R, w x) := by
  have hstep (R) : a * f R ≤ (∑ x ∈ R, w x) * f R := by
    by_cases he : f R = 0
    · simp [he]
    exact mul_le_mul_of_nonneg_right (hi R (hf.2 _ he)) (hf.1 _)
  have he : ∑ x, w x * usage f x = ∑ R, (∑ x ∈ R, w x) * f R := by
    unfold usage
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun R _ => ?_
    simp_rw [mul_ite,mul_zero]
    rw [← sum_filter,show univ.filter (fun x => x ∈ R) = R by ext; simp,sum_mul]
  rw [he,mul_sum]
  exact ⟨sum_le_sum (fun R _ => hstep R),fun he R hn =>
    mul_right_cancel₀ hn (equal_summands hstep he R)⟩

theorem tight_pair {I J : Object r m} (h : I ≠ J) {u v a b : ℝ}
    (hp : PairProjection I J u v) (w : Cube m → ℝ) (hw : ∀ x, 0 < w x)
    (hi : ∀ R, Recover (monomial r m) I R → a ≤ ∑ x ∈ R, w x)
    (hj : ∀ R, Recover (monomial r m) J R → b ≤ ∑ x ∈ R, w x)
    (he : a * u + b * v = ∑ x, w x) :
    ∃ f g, Valid I f ∧ Valid J g ∧ (∑ R, f R) = u ∧ (∑ R, g R) = v ∧
      (∀ x, usage f x + usage g x = 1) ∧ (∀ R, f R ≠ 0 → a = ∑ x ∈ R, w x) ∧
      (∀ R, g R ≠ 0 → b = ∑ x ∈ R, w x) := by
  obtain ⟨F,hn,hz,hd,hc⟩ := ((pair_iff _ _ _ _).mp hp).2
  have valid (K) : Valid K (F K) := ⟨hn K,fun R he => by
    by_contra hR
    exact he (hz K R hR)⟩
  have hi' := (valid I).charged hi
  have hj' := (valid J).charged hj
  have hcap (x) : usage (F I) x + usage (F J) x ≤ 1 := by
    apply le_trans _ (hc x)
    have hh := sum_le_sum_of_subset_of_nonneg (subset_univ ({I,J} : Finset _))
      (f := fun K => usage (F K) x) (fun K _ _ => (valid K).usage_nonneg _)
    simpa [h,usage,Load] using hh
  have hwc (x) : w x * (usage (F I) x + usage (F J) x) ≤ w x :=
    mul_le_of_le_one_right (hw x).le (hcap x)
  have hdI : ∑ R, F I R = u := by simp [hd,pairDemand]
  have hdJ : ∑ R, F J R = v := by simp [hd,pairDemand,h.symm]
  rw [← hdI,← hdJ] at he
  have hsum := sum_le_sum (s := univ) (fun x _ => hwc x)
  simp_rw [mul_add,sum_add_distrib] at hsum
  have e₁ := hi'.1
  have e₂ := hj'.1
  refine ⟨_,_,valid I,valid J,hdI,hdJ,?_,hi'.2 (by linarith),hj'.2 (by linarith)⟩
  intro x
  have eq := equal_summands hwc (by simp_rw [mul_add,sum_add_distrib]; linarith) x
  apply mul_left_cancel₀ (hw x).ne'
  rwa [mul_one]


def Alternate (I : Object r m) (R : Finset (Cube m)) :=
  Disjoint R I.val.powerset ∧ (R ∪ I.val.powerset).card = 2^(r+1) ∧
  Degree (m-r-1) (bits (R ∪ I.val.powerset))

theorem tight_distance (hr : r < m) {I : Object r m} {R : Finset (Cube m)}
    (hR : Recover (monomial r m) I R) {b : ℝ} (hb : 0 ≤ b)
    (he : 2^(r+1) - (2:ℝ)^I.val.card = ∑ x ∈ R, (1 + if x = ∅ then b else 0)) :
    (R = I.val.powerset ∧ b = 2^(r+1) - 2 * 2^I.val.card) ∨ Alternate I R := by
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,sum_ite_eq'] at he
  by_cases h : R = I.val.powerset
  · left
    refine ⟨h,?_⟩
    rw [h,card_powerset,Nat.cast_pow,Nat.cast_ofNat,ite_eq_left (by simp)] at he
    linarith
  right
  have hle : R.card + 2^I.val.card ≤ 2^(r+1) := by
    have hh : (R.card : ℝ) + 2^I.val.card ≤ 2^(r+1) := by split at he <;> linarith
    exact_mod_cast hh
  have hc := (coset I hr).mp hR
  let D := univ.filter fun x => bits R x + bits I.val.powerset x ≠ 0
  have hd : 2^(r+1) ≤ D.card := by
    have hh := min_weight hc (bits_ne h)
    rwa [show m - (m-r-1) = r+1 by omega] at hh
  have hsub : D ⊆ R ∪ I.val.powerset := by
    intro x hx
    by_contra he
    have h₁ : x ∉ R := fun hh => he (mem_union_left _ hh)
    have h₂ : x ∉ I.val.powerset := fun hh => he (mem_union_right _ hh)
    exact (mem_filter.mp hx).2 (by simp [bits,h₁,h₂])
  have hge := hd.trans (card_le_card hsub)
  rw [← card_powerset] at hle
  have hi := card_union_add_card_inter R I.val.powerset
  have hdis : Disjoint R I.val.powerset := disjoint_iff_inter_eq_empty.mpr
    (card_eq_zero.mp (by omega))
  refine ⟨hdis,by omega,?_⟩
  have hf : bits (R ∪ I.val.powerset) = fun x => bits R x + bits I.val.powerset x := by
    funext x
    by_cases hx : x ∈ R
    · simp [bits,hx,disjoint_left.mp hdis hx]
    simp [bits,hx]
  rw [hf]
  exact hc

end InfoTheory.PaperProofs.ReedMullerServiceRateRegions
