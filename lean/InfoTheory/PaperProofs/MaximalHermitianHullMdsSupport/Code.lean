module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Hull

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds
open Polynomial Finset
variable {F : Type*} [Field F] [Fintype F] {q t : ℕ}

theorem norm_fixed (hc : Fintype.card F = q*q) (x : F) : (x^(q+1))^q = x^(q+1) := by
  rw [pow_succ, mul_pow, ← pow_mul, ← hc, FiniteField.pow_card, mul_comm]

/-- Zero multipliers represent omitted coordinates, including infinity. -/
def ofGRS (p r : ℕ) [Fact p.Prime] [CharP F p] (hc : Fintype.card F = (p^r)*(p^r))
    (S : Finset F) (v : F → F) (z : F) (hv : ∀ x, v x ≠ 0 ↔ x ∈ S)
    (hs : t < S.card) : Data F (p^r) t where
  card := hc
  frob := iterateFrobenius F p r
  power := fun _ => rfl
  S := S
  w := fun x => (v x)^(p^r+1)
  a := z^(p^r+1)
  support := fun x => by simp [← hv]
  fixed := fun x => norm_fixed hc _
  infFixed := norm_fixed hc _
  size := hs

namespace Data
variable (D : Data F q t)

def pairing (f g : F[X]) : F :=
  (∑ x : F, D.w x * f.eval x * g.eval x ^ q) + D.a * f.coeff t * g.coeff t ^ q

theorem pairing_expand (f g : F[X]) (hg : g.natDegree ≤ t) :
    D.pairing f g = ∑ j ∈ range (t+1), (D.test f j) * g.coeff j ^ q := by
  simp only [test, add_mul, sum_mul, sum_add_distrib]
  rw [sum_comm, pairing]
  congr 1
  · apply sum_congr rfl
    intro x _
    rw [← D.power, eval_eq_sum_range' (Nat.lt_succ_of_le hg), map_sum, mul_sum]
    apply sum_congr rfl
    intro j _
    rw [map_mul, D.power, D.power]
    ring
  · rw [sum_eq_single_of_mem t (mem_range.mpr (Nat.lt_succ_self _))]
    · simp
    · intro i _ hi; simp [hi]

theorem hull_pairing {f : F[X]} (hf : f.natDegree ≤ t) :
    D.InHull f ↔ ∀ g : F[X], g.natDegree ≤ t → D.pairing f g = 0 := by
  constructor
  · intro h g hg
    rw [D.pairing_expand f g hg]
    exact sum_eq_zero fun j hj => by rw [h.2 j (Nat.le_of_lt_succ (mem_range.mp hj)), zero_mul]
  · intro h
    refine ⟨hf, fun j hj => ?_⟩
    have he := h (X^j) (by simpa using hj)
    rw [pairing] at he
    by_cases h' : j = t
    · simpa [test, h', coeff_X_pow] using he
    · simpa [test, h', Ne.symm h', coeff_X_pow, zero_pow D.pos.ne'] using he

/-- The full Hermitian dot product of the two actual evaluation vectors.
For an omitted coordinate the padded summand vanishes identically. -/
theorem code_hull {f : F[X]} (hf : f.natDegree ≤ t) (v : F → F) (z : F)
    (hv : ∀ x, D.w x = v x ^ (q+1)) (hz : D.a = z ^ (q+1)) :
    D.InHull f ↔ ∀ g : F[X], g.natDegree ≤ t →
      (∑ x : F, (v x * f.eval x) * (v x * g.eval x)^q) +
        (z * f.coeff t) * (z * g.coeff t)^q = 0 := by
  rw [D.hull_pairing hf]
  apply forall_congr'
  intro g
  apply forall_congr'
  intro _
  rw [pairing, hz]
  apply Iff.of_eq
  congr 2
  · apply sum_congr rfl
    intro x _
    rw [hv, pow_succ, mul_pow]; ring
  · rw [pow_succ, mul_pow]; ring

end Data
end InfoTheory.PaperProofs.MaximalHermitianHullMds
