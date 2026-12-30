import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Model
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Group.Fin.Basic
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

variable {n : ℕ} [NeZero n]

abbrev Key (n : ℕ) := Fin n × Fin n

def root (n : ℕ) := Complex.exp (2 * Real.pi * Complex.I / n)

lemma root_primitive (n : ℕ) [NeZero n] : IsPrimitiveRoot (root n) n :=
  Complex.isPrimitiveRoot_exp n (NeZero.ne _)

def phase (i j : Fin n) := (root n ^ i.val) ^ j.val

lemma phase_norm (i j : Fin n) : phase i j * conj (phase i j) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq,phase,norm_pow,norm_pow,
    (root_primitive n).norm'_eq_one (NeZero.ne _)]
  simp

lemma phase_sum (i j : Fin n) :
    (∑ k, phase i k * conj (phase j k)) = if i = j then (n : ℂ) else 0 := by
  by_cases h : i = j
  · simp [h,phase_norm]
  rw [ite_eq_right h]
  let z := root n ^ i.val * conj (root n ^ j.val)
  have hz : z ^ n = 1 := by
    unfold z
    rw [mul_pow,← map_pow,pow_right_comm,pow_right_comm _ j.val,
      (root_primitive n).pow_eq_one,one_pow,one_pow,map_one,mul_one]
  have hn : z ≠ 1 := by
    intro he
    have hh : root n ^ j.val * conj (root n ^ j.val) = 1 := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,
        (root_primitive n).norm'_eq_one (NeZero.ne _)]
      simp
    have hk : conj (root n ^ j.val) ≠ 0 := right_ne_zero_of_mul_eq_one hh
    exact h (Fin.ext ((root_primitive n).pow_inj i.isLt j.isLt
      (mul_right_cancel₀ hk (he.trans hh.symm))))
  have eq : (∑ k ∈ Finset.range n, z ^ k) = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr hn)
    rw [geom_sum_mul,hz,sub_self]
  rw [← Fin.sum_univ_eq_sum_range] at eq
  simpa [phase,z,mul_pow] using eq

def weyl (k : Key n) : Op (Fin n) :=
  Matrix.of fun i a => if i + k.1 = a then phase i k.2 else 0

lemma weyl_unit (k : Key n) : weyl k * (weyl k)ᴴ = 1 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  simp only [weyl,Matrix.of_apply,Matrix.conjTranspose_apply,Complex.star_def,
    ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  by_cases h : i = j
  · simp [h,phase_norm]
  simp [h,Ne.symm h]

lemma weyl_sum (i j a b : Fin n) :
    (∑ k : Key n, weyl k i a * conj (weyl k j b)) =
      if i = j ∧ a = b then (n:ℂ) else 0 := by
  have hs (k : Fin n) :
      (∑ l, weyl (k,l) i a * conj (weyl (k,l) j b)) =
      if i+k = a ∧ j+k = b then (if i = j then (n:ℂ) else 0) else 0 := by
    by_cases h : i+k = a <;> by_cases g : j+k = b <;> simp [weyl,h,g,phase_sum]
  rw [Fintype.sum_prod_type]
  simp_rw [hs]
  by_cases h : i = j
  · subst j
    by_cases g : a = b
    · subst b
      simp [← eq_sub_iff_add_eq', Finset.sum_ite_eq]
    have hf (k : Fin n) : ¬ (i+k = a ∧ i+k = b) := fun h => g (h.1.symm.trans h.2)
    simp [hf,g]
  simp [h]


open Lean in
run_cmd do
  for n in #[``Key, ``root, ``root_primitive, ``phase, ``phase_norm, ``phase_sum, ``weyl, ``weyl_unit, ``weyl_sum] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
