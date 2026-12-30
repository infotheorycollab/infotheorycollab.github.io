module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Scalar

/-! Explicit normalized fourth moments. The X and Y positive semidefinite
constraints are written as quadratic-form tests. All pointwise unimodular
identities between entries, including permutations and cancellations,
are imposed. The lower bounds use only the permutation entries. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
open Finset MeasureTheory MeasureTheory.Measure
open scoped ComplexConjugate Classical

variable {m K N : ℕ}
abbrev PairIndex (m : ℕ) := Fin 2 → Fin m

def rankMoment (z : Fin m → Circle) : Moment 2 m :=
  fun x y => word x z * conj (word y z)

def reshuffle (R : Moment 2 m) : Moment 2 m := fun x y =>
  R (pairWord (x 0) (y 1)) (pairWord (y 0) (x 1))

def positiveGram (R : Moment 2 m) : Prop :=
  ∀ c : PairIndex m → ℂ, 0 ≤ (∑ x, ∑ y, c x * conj (c y) * R x y).re

structure Fourth (R : Moment 2 m) : Prop where
  normalized : ∀ x y, Same x y → R x y = 1
  entries : ∀ x y u v, (∀ z, rankMoment z x y = rankMoment z u v) → R x y = R u v
  posY : positiveGram R
  posX : positiveGram (reshuffle R)

variable (μ : Measure Circle) [IsProbabilityMeasure μ] [IsMulLeftInvariant μ]

omit [IsMulLeftInvariant μ] in
theorem gram_expectation (g : PairIndex m → (Fin m → Circle) → ℂ)
    (hc : ∀ x, Continuous (g x)) :
    positiveGram (fun x y => ∫ z, g x z * conj (g y z) ∂iid m μ) := by
  intro c
  let A := fun x y z => (c x * conj (c y)) * (g x z * conj (g y z))
  have hi (x y) : Integrable (A x y) (iid m μ) := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    unfold A
    fun_prop
  have he (z) : (∑ x, ∑ y, A x y z) = ((‖∑ x, c x*g x z‖^2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow,← Complex.mul_conj',_root_.map_sum,sum_mul]
    simp_rw [mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by unfold A;rw [map_mul];ring
  have hh : (∑ x, ∑ y, c x * conj (c y) * ∫ z, g x z * conj (g y z) ∂iid m μ) =
      ↑(∫ z, ‖∑ x, c x*g x z‖^2 ∂iid m μ) := by
    rw [← integral_complex_ofReal]
    simp_rw [← he]
    rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ fun y _ => hi x y)]
    simp_rw [integral_finsetSum _ (fun y _ => hi _ y),A,integral_const_mul]
  rw [hh,Complex.ofReal_re]
  exact integral_nonneg fun _ => sq_nonneg _

theorem fourth_feasible (m : ℕ) : Fourth (iidMoment μ 2 m) := by
  refine ⟨fun x y h => by simp [iidMoment,word_integral,h],?_,?_,?_⟩
  · intro x y u v h
    exact integral_congr_ae (ae_of_all _ h)
  · exact gram_expectation μ word (fun x => by unfold word;fun_prop)
  let g := fun (x : PairIndex m) (z : Fin m → Circle) => (z (x 0) : ℂ) * conj (z (x 1) : ℂ)
  have he : reshuffle (iidMoment μ 2 m) =
      fun x y => ∫ z, g x z * conj (g y z) ∂iid m μ := by
    funext x y
    apply integral_congr_ae
    filter_upwards with z
    simp only [word,Fin.prod_univ_two,pairWord,Matrix.cons_val_zero,Matrix.cons_val_one,
      g,map_mul,starRingEnd_self_apply]
    ring
  rw [he]
  exact gram_expectation μ g (fun x => by unfold g;fun_prop)

variable [NeZero N]

def scalarRelaxation (K N : ℕ) [NeZero N] :=
  {B : ℝ | ∃ R : Moment 2 (K*N), Fourth R ∧
    ∀ (i j : Fin K) (t : ℤ) (v : ZMod N), t.natAbs < N →
    ¬ (i = j ∧ t = 0 ∧ v = 0) → (scalar i j t v R).re ≤ B}

include μ
theorem scalar_optimum [NeZero K] (hN : 2 ≤ N) :
    IsLeast (scalarRelaxation K N) (if K = 1 then (N : ℝ)-1 else N) := by
  have hp : 1 ≤ (N:ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  constructor
  · refine ⟨_,fourth_feasible μ _,?_⟩
    intro i j t v ht h
    rw [iid_scalar]
    by_cases hz : i = j ∧ t = 0
    · obtain ⟨rfl,rfl⟩ := hz
      rw [iid_spike μ i v (by simp at h; exact h)]
      split <;> linarith
    rw [iid_energy μ i j t v hz,Nat.cast_sub ht.le]
    split_ifs with hk
    · have he : i = j := Fin.ext (by omega)
      have ht' : 1 ≤ (t.natAbs : ℝ) := by
        have hh : t ≠ 0 := fun h => hz ⟨he,h⟩
        exact_mod_cast (by omega : 1 ≤ t.natAbs)
      linarith
    exact sub_le_self _ (by positivity)
  rintro B ⟨R,hR,h⟩
  split_ifs with hk
  · have hf := scalar_floor (N := N) (0 : Fin K) 0 1 R hR.normalized
      (fun v => h _ _ 1 v (by omega) (by simp))
    simpa [Nat.cast_sub (by omega : 1 ≤ N)] using hf
  have hK := NeZero.ne K
  let j : Fin K := ⟨1,by omega⟩
  have hj : (0 : Fin K) ≠ j := by simp [j,Fin.ext_iff]
  simpa using scalar_floor (N := N) 0 j 0 R hR.normalized
    (fun v => h _ _ 0 v (by omega) (by simp [hj]))

theorem energy_optimum {L : ℕ} (w : Fin L → ℝ) :
    IsLeast {B | ∃ R : Moment 2 (K*N), Fourth R ∧ B = momentEnergy K N R w}
      ((K:ℝ)^2*N^2*weighted w N (P 2)) := by
  rw [← product_energy μ]
  refine ⟨⟨_,fourth_feasible μ _,rfl⟩,?_⟩
  rintro B ⟨R,hR,rfl⟩
  exact energy_minimum μ R w hR.normalized

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
