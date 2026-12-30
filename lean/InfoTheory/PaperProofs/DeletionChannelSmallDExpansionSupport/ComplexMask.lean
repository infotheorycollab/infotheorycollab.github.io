import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Bernoulli

/-! Complex Bernoulli marginals and the polynomial expected log embedding count. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Mask

variable {n : ℕ}

def weightC (z : ℂ) (D : Word n) := ∏ i, if D i then z else 1-z

theorem weightC_append {m : ℕ} (D : Word m) (E : Word n) (d : ℂ) :
    weightC d (Fin.append D E) = weightC d D * weightC d E := by
  rw [weightC,Fin.prod_univ_add]
  simp [weightC,Fin.append_left,Fin.append_right]

theorem totalC (n : ℕ) (d : ℂ) : ∑ D : Word n, weightC d D = 1 := by
  induction n with
  | zero => simp [weightC,Word]
  | succ n ih =>
    let e : Bool × Word n ≃ Word (n+1) := Fin.consEquiv (fun _ => Bool)
    rw [← Equiv.sum_comp e,Fintype.sum_prod_type,Fintype.sum_bool]
    unfold weightC at *
    simp [e,Fin.prod_univ_succ,← mul_sum,ih]

theorem marginalC {m : ℕ} (d : ℂ) (f : Word m → ℂ) (a N : ℕ) (h : a+m ≤ N) :
    (∑ D : Word N, weightC d D * f (slice (padded D) a m)) =
      ∑ D : Word m, weightC d D * f D := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_assoc,← Equiv.sum_comp (joinEquiv a (m+b)),Fintype.sum_prod_type]
  have hh (x : Word a) (z : Word (m+b)) :
      slice (padded (Fin.append x z)) a m = slice (padded z) 0 m := by
    simpa using slice_right (r := m) x z 0
  simp only [joinEquiv,Equiv.coe_fn_mk,weightC_append,hh,mul_assoc,← mul_sum,← sum_mul,
    totalC,one_mul]
  rw [← Equiv.sum_comp (joinEquiv m b),Fintype.sum_prod_type]
  simp only [joinEquiv,Equiv.coe_fn_mk,weightC_append,slice_left,← sum_mul,← mul_sum,
    totalC,mul_one]

theorem weightC_pow (d : ℂ) (D : Word n) :
    weightC d D = d^(deleted D).card * (1-d)^(n-(deleted D).card) := by
  rw [weightC,prod_ite,prod_const,prod_const]
  have hh := card_filter_add_card_filter_not (s := univ) (fun i => D i = true)
  rw [card_univ,Fintype.card_fin] at hh
  unfold deleted
  rw [show (univ.filter (fun i => ¬ D i = true)).card =
      n - (univ.filter (fun i => D i = true)).card by omega]

def score (x D : Word n) : ℂ :=
  (log (subseqCount (List.ofFn x) (read x D) : ℝ) : ℂ)

def average (z : ℂ) (x : Word n) := ∑ D : Word n, weightC z D * score x D

theorem mean_score (z : ℂ) (x : Word n) (a m : ℕ) (h : a+m ≤ n) :
    average z (slice (padded x) a m) =
      ∑ D : Word n, weightC z D * score (slice (padded x) a m) (slice (padded D) a m) :=
  (marginalC z (score (slice (padded x) a m)) a n h).symm

theorem reward_average (z : ℂ) (x : Word n) (m : ℕ) (h : m ≤ n) :
    rawReward x (places n m) z = average z x - average z (slice (padded x) 0 m) := by
  have hh : (univ : Finset (Fin n)).powerset = univ := by ext; simp
  have ht : places n n = univ := by ext; simp [places]
  rw [rawReward,hh,← Equiv.sum_comp (deletionEquiv n),mean_score z x 0 m (by omega),average,
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro D _
  change z^(deleted D).card * (1-z)^(n-(deleted D).card) *
    (reward x (places n m) (deleted D) : ℂ) = _
  rw [← weightC_pow,← mul_sub,reward,← ht,log_prefix (le_refl n),slice_all,slice_all,
    log_prefix h,Complex.ofReal_sub]
  rfl

open Lean in
run_cmd do
  for nm in #[``weightC_append,``totalC,``marginalC,``weightC_pow,``mean_score,``reward_average] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Mask
end
