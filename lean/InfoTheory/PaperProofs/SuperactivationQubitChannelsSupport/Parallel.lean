import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Simulation
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Capacity
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open scoped Kronecker
variable {A B C D X Y : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

def repeatMat (n : ℕ) (M : Matrix A B ℂ) : Matrix (Fin n → A) (Fin n → B) ℂ :=
  Matrix.of fun i j => ∏ a, M (i a) (j a)

lemma repeat_mul (n : ℕ) (M : Matrix A B ℂ) (L : Matrix B C ℂ) :
    repeatMat n M * repeatMat n L = repeatMat n (M*L) := by
  ext i j
  simp only [repeatMat,Matrix.mul_apply, Matrix.of_apply,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : Fin n => B)
    (fun a b => M (i a) b * L b (j a))).symm

lemma repeat_iso (n : ℕ) (M : Matrix A B ℂ) (h : Mᴴ * M = 1) :
    (repeatMat n M)ᴴ * repeatMat n M = 1 := by
  have he : (repeatMat n M)ᴴ = repeatMat n Mᴴ := by
    ext i j
    simp [repeatMat]
  rw [he,repeat_mul,h]
  ext i j
  simp only [repeatMat,Matrix.of_apply,Matrix.one_apply]
  by_cases k : i = j
  · simp [k]
  rw [ite_eq_right k]
  obtain ⟨a,ha⟩ := Function.ne_iff.mp k
  exact Finset.prod_eq_zero (Finset.mem_univ a) (ite_eq_right ha)

variable {N : Chan X A B} {L : Chan Y C D} {J : Matrix Y X ℂ}
    {P : Matrix C A ℂ} {Q : Matrix D B ℂ}

lemma Simulation.power (h : Simulation N L J P Q) (n : ℕ) :
    Simulation (N.power n) (L.power n) (repeatMat n J) (repeatMat n P) (repeatMat n Q) := by
  refine ⟨repeat_iso _ _ h.input,repeat_iso _ _ h.receiver,repeat_iso _ _ h.environment,?_⟩
  ext ⟨c,d⟩ x
  have hh (i : Fin n) := congrArg (fun M => M (c i,d i) (x i)) h.amplitudes
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,kronecker_apply] at hh
  simp only [Matrix.mul_apply, Chan.power, repeatMat, Matrix.of_apply,kronecker_apply,
    Fintype.sum_prod_type,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Y)
    (fun i y => L.V (c i,d i) y * J y (x i))]
  simp_rw [hh]
  let f (i : Fin n) (a : A) (b : B) := P (c i) a * Q (d i) b * N.V (a,b) (x i)
  have hs (a : Fin n → A) :
      (∑ b : Fin n → B, ∏ i, f i (a i) (b i)) = ∏ i, ∑ b, f i (a i) b :=
    (Fintype.prod_sum (κ := fun _ : Fin n => B) (fun i => f i (a i))).symm
  change _ = ∑ a : Fin n → A, ∑ b : Fin n → B, ∏ i, f i (a i) (b i)
  simp_rw [hs]
  exact Fintype.prod_sum (κ := fun _ : Fin n => A) (fun i a => ∑ b, f i a b)

lemma Simulation.Q1 [Nonempty X] (h : Simulation N L J P Q) : N.Q1 ≤ L.Q1 := by
  apply N.Q1_le
  intro ρ hρ
  rw [← h.ic]
  exact L.ic_le_Q1 (hρ.conj h.input)

lemma Simulation.capacity [Nonempty X] [Nonempty Y] (h : Simulation N L J P Q) : N.Q ≤ L.Q := by
  apply N.Q_le
  intro n hn
  exact (div_le_div_of_nonneg_right (h.power n).Q1 (Nat.cast_nonneg _)).trans (L.block_le_Q hn)


open Lean in
run_cmd do
  for n in #[``repeatMat, ``repeat_mul, ``repeat_iso, ``Simulation.power, ``Simulation.Q1, ``Simulation.capacity] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
