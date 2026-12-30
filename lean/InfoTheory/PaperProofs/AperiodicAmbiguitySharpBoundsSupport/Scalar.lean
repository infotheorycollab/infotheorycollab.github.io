module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Product

/-! Parseval for formal moments. Only the permutation entries matter, so
even dropping positive semidefiniteness does not lower the scalar optimum. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
open Finset AddChar MeasureTheory MeasureTheory.Measure
open scoped ComplexConjugate Classical
variable {K N : ℕ} [NeZero N]

def scalar (i j : Fin K) (t : ℤ) (v : ZMod N) (R : Moment 2 (K*N)) : ℂ :=
  let l := fun x => finProdFinEquiv (i,left (N := N) t x)
  let r := fun x => finProdFinEquiv (j,right (N := N) t x)
  let p := fun x => ZMod.finEquiv N (left (N := N) t x)
  ∑ x, ∑ y, R (pairWord (l x) (r y)) (pairWord (l y) (r x)) *
    ZMod.stdAddChar ((p y - p x)*v)

theorem scalar_floor (i j : Fin K) (t : ℤ) (R : Moment 2 (K*N))
    (hR : ∀ x y, Same x y → R x y = 1)
    {B : ℝ} (h : ∀ v : ZMod N, (scalar i j t v R).re ≤ B) :
    ((N-t.natAbs : ℕ) : ℝ) ≤ B := by
  have ortho (z : ZMod N) :
      ∑ v, ZMod.stdAddChar (z*v) = if z = 0 then (N : ℂ) else 0 := by
    split_ifs with hh
    · simp [hh, map_zero_eq_one, ZMod.card]
    · exact sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N hh)
  have hp : Function.Injective (fun x => ZMod.finEquiv N (left (N := N) t x)) := by
    intro x y hxy
    exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val ((ZMod.finEquiv N).injective hxy)))
  have hd (x) : R x x = 1 := hR x x ⟨Equiv.refl _,rfl⟩
  have he : (∑ v : ZMod N, scalar i j t v R) = (N : ℂ) * ↑(N-t.natAbs) := by
    unfold scalar
    dsimp only
    rw [← sum_comm_cycle]
    simp only [← mul_sum,ortho,sub_eq_zero,hp.eq_iff,mul_ite,mul_zero,
      sum_ite_eq',mem_univ,ite_true,hd,one_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  have hh := sum_le_sum (s := univ) (fun v _ => h v)
  rw [← Complex.re_sum,he] at hh
  apply le_of_mul_le_mul_left _ (show 0 < (N : ℝ) by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
  simpa [ZMod.card] using hh

variable (μ : Measure Circle) [IsProbabilityMeasure μ]

theorem iid_scalar (i j : Fin K) (t : ℤ) (v : ZMod N) :
    (scalar i j t v (iidMoment μ 2 (K*N))).re =
      ∫ z, ‖row (iidSignal z i) (iidSignal z j) t v‖ ^ 2 ∂(iid (K*N) μ) := by
  let D := Fin (N-t.natAbs)
  let l := fun x : D => finProdFinEquiv (i,left (N := N) t x)
  let r := fun x : D => finProdFinEquiv (j,right (N := N) t x)
  let p := fun x : D => ZMod.finEquiv N (left (N := N) t x)
  let g := fun (x : D) (z : Fin (K*N) → Circle) =>
    (z (l x) : ℂ) * conj (z (r x) : ℂ) * ZMod.stdAddChar (-(p x*v))
  have hi (x y : D) : Integrable (fun z => g x z * conj (g y z)) (iid (K*N) μ) := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    unfold g
    fun_prop
  have he (z) :
      ((‖row (iidSignal z i) (iidSignal z j) t v‖ ^ 2 : ℝ) : ℂ) =
        ∑ x : D, ∑ y : D, g x z * conj (g y z) := by
    change ((‖∑ x : D, g x z‖ ^ 2 : ℝ) : ℂ) = _
    rw [Complex.ofReal_pow,← Complex.mul_conj',_root_.map_sum,sum_mul]
    simp_rw [mul_sum]
  suffices hh : scalar i j t v (iidMoment μ 2 (K*N)) =
      ↑(∫ z, ‖row (iidSignal z i) (iidSignal z j) t v‖ ^ 2 ∂(iid (K*N) μ)) by rw [hh]; rfl
  rw [← integral_complex_ofReal]
  simp_rw [he]
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ fun y _ => hi x y)]
  simp_rw [integral_finsetSum _ (fun y _ => hi _ y)]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  change iidMoment μ 2 _ (pairWord (l x) (r y)) (pairWord (l y) (r x)) *
    ZMod.stdAddChar ((p y - p x)*v) = _
  rw [iidMoment,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with z
  simp only [word,Fin.prod_univ_two,pairWord, Matrix.cons_val_zero,Matrix.cons_val_one,
    g,map_mul,starRingEnd_self_apply]
  rw [← AddChar.map_neg_eq_conj,neg_neg,sub_mul,sub_eq_add_neg,map_add_eq_mul]
  ring

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
