import Mathlib.Data.Finset.Max
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.RationalExponential
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The finite candidate set uses arbitrary leftover positions.
For a given cost, placing the leftover at a minimum-cost symbol ensures
the expected cost cannot increase. -/

open Finset
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

variable {I : Type} [Fintype I] [DecidableEq I]

def simplexFill (D : ℕ) (v : I → Fin (D+1)) (j : I) (i : I) : ℚ :=
  (v i).val / (D:ℚ) + if i = j then 1 - ∑ k, (v k).val / (D:ℚ) else 0

def simplexGrid (I : Type) [Fintype I] [DecidableEq I] (D : ℕ) : Finset (I → ℚ) :=
  (univ : Finset ((I → Fin (D+1)) × I)).image (fun a => simplexFill D a.1 a.2)
    |>.filter (fun q => (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1)

theorem simplexGrid_valid {D : ℕ} {q : I → ℚ} (hq : q ∈ simplexGrid I D) :
    (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 :=
  (mem_filter.mp hq).2

private theorem simplex_floor {D : ℕ} (hD : 0 < D) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ∃ v : Fin (D+1), (v.val:ℝ)/D ≤ p ∧ p - (v.val:ℝ)/D ≤ 1/(D:ℝ) := by
  have hd : 0 < (D:ℝ) := by exact_mod_cast hD
  have h : p*D ≤ D := mul_le_of_le_one_left hd.le hp'
  have ha := Nat.floor_le (show 0 ≤ p*D by positivity)
  have hv : ⌊p*D⌋₊ ≤ D := by exact_mod_cast ha.trans h
  refine ⟨⟨_,Nat.lt_succ_of_le hv⟩,(div_le_iff₀ hd).mpr ha,?_⟩
  rw [sub_le_iff_le_add,← add_div,le_div_iff₀ hd,add_comm]
  exact (Nat.lt_floor_add_one _).le

theorem simplexGrid_round {D : ℕ} (hD : 0 < D)
    {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (hp' : ∑ i, p i = 1) (c : I → ℝ) :
    ∃ q ∈ simplexGrid I D, (∑ i, (q i:ℝ)*c i) ≤ ∑ i, p i*c i ∧
      ∑ i, |p i-(q i:ℝ)| ≤ 2*Fintype.card I/(D:ℝ) := by
  have hu : univ.Nonempty (α := I) := by
    by_contra! h
    simp [h] at hp'
  obtain ⟨j,_,hj⟩ := exists_min_image univ c hu
  choose v hv hv' using fun i => simplex_floor hD (hp i)
    (show p i ≤ 1 by rw [← hp']; exact single_le_sum (fun k _ => hp k) (mem_univ i))
  let f := fun i => (v i).val/(D:ℝ)
  let r := 1 - ∑ i, f i
  have hr : ∑ i, (p i-f i) = r := by rw [sum_sub_distrib,hp']
  have hn : 0 ≤ r := hr ▸ sum_nonneg (fun i _ => sub_nonneg.mpr (hv i))
  have hu' : r ≤ (Fintype.card I:ℝ)/D := by
    rw [← hr]
    simpa only [sum_const,card_univ,nsmul_eq_mul,← mul_div_assoc,mul_one] using
      sum_le_sum (s := univ) (fun i _ => hv' i)
  let q := simplexFill D v j
  have he (i) : (q i:ℝ) = f i + if i = j then r else 0 := by
    by_cases h : i = j <;> simp [q,simplexFill,f,r,h]
  refine ⟨q,mem_filter.mpr ⟨mem_image.mpr ⟨(v,j),mem_univ _,rfl⟩,?_,?_⟩,?_,?_⟩
  · intro i
    have ht : (0:ℝ) ≤ q i := by rw [he]; unfold f; split <;> positivity
    exact_mod_cast ht
  · have ht : ∑ i, (q i:ℝ) = 1 := by simp_rw [he]; rw [sum_add_distrib]; simp [r]
    exact_mod_cast ht
  · simp_rw [he,add_mul,ite_mul,zero_mul]
    rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ j),← hr,sum_mul,
      ← le_sub_iff_add_le',← sum_sub_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [← sub_mul]
    exact mul_le_mul_of_nonneg_left (hj i hi) (sub_nonneg.mpr (hv i))
  · calc
      _ ≤ ∑ i, ((p i-f i) + if i = j then r else 0) := by
        refine sum_le_sum fun i _ => ?_
        rw [he,← sub_sub]
        have h := abs_sub (p i-f i) (if i = j then r else 0)
        rwa [abs_of_nonneg (sub_nonneg.mpr (show f i ≤ p i from hv i)),
          abs_of_nonneg (show 0 ≤ if i = j then r else 0 by split <;> positivity)] at h
      _ ≤ _ := by
        rw [sum_add_distrib,hr,sum_ite_eq',ite_eq_left (mem_univ j),← two_mul,mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hu' (by norm_num)

open Lean in
run_cmd do
  for decl in [``simplexFill,``simplexGrid,``simplexGrid_valid,``simplexGrid_round] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
