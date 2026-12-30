module
public import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Signs
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Tactic.FieldSimp
/-! # Enumerating exchangeable sign vectors with prescribed sums -/
@[expose] public section
noncomputable section
open Finset
namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Signs
variable {ι κ : Type} [Fintype ι] [Fintype κ] {m n : ℕ}
def avg (f : ι → ℝ) := (∑ i, f i)/(Fintype.card ι:ℝ)
abbrev Perms (m n : ℕ) := Fin m → Equiv.Perm (Fin n)
def prodAvg (v : Fin m → Fin n → ℝ) (i j : Fin m) (x y : Fin n) :=
  avg fun p : Perms m n => v i (p i x)*v j (p j y)

theorem avg_const [Nonempty ι] (c : ℝ) : avg (fun _ : ι => c) = c := by
  simp only [avg,sum_const,card_univ,nsmul_eq_mul]
  have h : (0:ℝ) < Fintype.card ι := by positivity
  field_simp

theorem avg_mul (f : ι → ℝ) (c : ℝ) : avg (fun i => f i * c) = avg f * c := by
  unfold avg;rw [← sum_mul];ring
theorem mul_avg (f : ι → ℝ) (c : ℝ) : avg (fun i => c * f i) = c * avg f := by
  unfold avg;rw [← mul_sum];ring
theorem avg_mul_card (f : ι → ℝ) [Nonempty ι] :
    avg f * Fintype.card ι = ∑ i, f i := div_mul_cancel₀ _ (by positivity)
theorem avg_prod (f : ι × κ → ℝ) :
    avg f = avg (fun i => avg fun j => f (i,j)) := by
  simp only [avg,Fintype.sum_prod_type,div_eq_mul_inv,← sum_mul,Fintype.card_prod,Nat.cast_mul,
    mul_inv_rev]; ring
theorem sum_avg (f : ι → κ → ℝ) :
    (∑ i, avg (f i)) = avg (fun k => ∑ i, f i k) := by
  unfold avg;rw [sum_comm]; simp only [div_eq_mul_inv,← sum_mul]

theorem row_mean {v : Fin m → Fin n → ℝ} {s : Fin m → ℝ} (hn : 1 < n)
    (hs : ∀ i, ∑ x, v i x = s i) (i : Fin m) (x : Fin n) :
    avg (fun p : Perms m n => v i (p i x)) = s i/n := by
  let f (y : Fin n) (p : Perms m n) := v i (p i y)
  have he (y : Fin n) : avg (f y) = avg (f x) := by
    let e : Perms m n := fun _ => Equiv.swap x y
    unfold avg
    congr 1
    simpa [f,e,Equiv.coe_mulRight] using Equiv.sum_comp (Equiv.mulRight e) (f x)
  have hh := sum_avg f
  have he' (p : Perms m n) : ∑ y, f y p = s i := (Equiv.sum_comp (p i) (v i)).trans (hs i)
  simp only [he,he',avg_const,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  rw [eq_div_iff (by exact_mod_cast (show n ≠ 0 by omega)),mul_comm]
  exact hh

theorem exchangeable {v : Fin m → Fin n → ℝ} {s : Fin m → ℝ} (hn : 1 < n)
    (hv : ∀ i x, Sign (v i x)) (hs : ∀ i, ∑ x, v i x = s i)
    (i j : Fin m) (x y : Fin n) (hd : i=j → x ≠ y) :
    n * prodAvg v i j x y = if i=j then (s i * s j - n)/(n-1:ℝ) else s i * s j/n := by
  let f (z : Fin n) (p : Perms m n) := v i (p i x) * v j (p j z)
  have he (z : Fin n) (hz : i=j → x ≠ z) : avg (f z) = avg (f y) := by
    let e : Perms m n := fun k => if k=j then Equiv.swap y z else 1
    have hi : e i x = x := by
      by_cases h : i=j
      · simp only [e,ite_eq_left h,Equiv.swap_apply_of_ne_of_ne (hd h) (hz h)]
      · simp [e,h]
    have hj : e j y = z := by simp [e]
    unfold avg
    congr 1
    simpa only [f,Equiv.coe_mulRight,Pi.mul_apply,Equiv.Perm.mul_apply,hi,hj] using
      Equiv.sum_comp (Equiv.mulRight e) (f y)
  have hh := sum_avg f
  have he' (p : Perms m n) : ∑ z, f z p = v i (p i x)*s j := by
    unfold f;rw [← mul_sum,Equiv.sum_comp (p j) (v j),hs]
  simp only [he',avg_mul,row_mean hn hs] at hh
  change n * avg (f y) = _
  have hp : (1:ℝ) < n := by exact_mod_cast hn
  split
  · rename_i hij
    have hf (z : Fin n) : avg (f z) = (if x=z then 1-avg (f y) else 0) + avg (f y) := by
      split
      · subst z
        have hforall : f x = fun _ => 1 := by
          funext p;unfold f;rw [hij,(hv _ _).sq]
        rw [hforall,avg_const];ring
      · rw [zero_add];exact he z (fun _ => ‹_›)
    rw [sum_congr rfl (fun z _ => hf z)] at hh
    simp only [sum_add_distrib,sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul] at hh
    rw [eq_div_iff (by linarith)]
    field_simp at hh
    linarith
  · rename_i hij
    simp only [fun z => he z (fun h => (hij h).elim),sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul] at hh
    rw [hh];ring
