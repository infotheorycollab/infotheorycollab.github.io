import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.ShearerConverse
import InfoTheory.Bridge.ChannelCoding

/-! Disintegrating conditional entropy over finite side information. -/
noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Shearer
open Bridge

variable {Ω A B C D G : Type} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]
  [Fintype D] [Fintype G] {n : ℕ}

open scoped Classical

def slice (P : ProbDist Ω) (y : Ω → B) (b : B) : ProbDist Ω :=
  if h : 0 < (P.map y).pmf b then
    { pmf := fun w => (if y w = b then P.pmf w else 0) / (P.map y).pmf b
      nonneg := fun w => div_nonneg (by split <;> [exact P.nonneg w; exact le_rfl]) h.le
      sum_one := by
        rw [← Finset.sum_div]
        exact div_self h.ne' }
  else P

theorem slice_weight (P : ProbDist Ω) (y : Ω → B) (b : B) (w : Ω) :
    (P.map y).pmf b * (slice P y b).pmf w = if y w = b then P.pmf w else 0 := by
  unfold slice
  split
  next h => exact mul_div_cancel₀ _ h.ne'
  next h =>
    have hn := (P.map y).nonneg b
    have hz : (P.map y).pmf b = 0 := le_antisymm (not_lt.mp h) hn
    rw [hz, zero_mul]
    have a : (if y w = b then P.pmf w else 0) ≤ (P.map y).pmf b :=
      Finset.single_le_sum (f := fun v => if y v = b then P.pmf v else 0)
        (fun v _ => by split <;> [exact P.nonneg v; exact le_rfl]) (Finset.mem_univ w)
    rw [hz] at a
    exact le_antisymm (by split <;> [exact P.nonneg w; exact le_rfl]) a

theorem slice_map (P : ProbDist Ω) (x : Ω → A) (y : Ω → B) (a : A) (b : B) :
    (P.map (pair x y)).pmf (a,b) = (P.map y).pmf b * ((slice P y b).map x).pmf a := by
  simp only [ProbDist.map, pair, Prod.mk.injEq]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  have t := slice_weight P y b w
  simp only [ProbDist.map] at t
  rw [mul_ite, t]
  simp [ite_and]

theorem disintegrate (P : ProbDist Ω) (x : Ω → A) (y : Ω → B) :
    given P x y = ∑ b, (P.map y).pmf b * H (slice P y b) x := by
  unfold given H shannonEntropy
  rw [Fintype.sum_prod_type_right, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b _
  simp_rw [slice_map P x y, negPLogP_mul ((P.map y).nonneg b) (((slice P y b).map x).nonneg _)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    ProbDist.sum_one, one_mul, add_sub_cancel_right]

theorem side_info (P : ProbDist Ω) (x : Ω → A) (y : Ω → B) (z : Ω → C) :
    given P x (pair y z) = ∑ c, (P.map z).pmf c * given (slice P z c) x y := by
  have e : H P (pair x (pair y z)) = H P (pair (pair x y) z) := by
    apply H_eq
    simp [pair, and_assoc]
  calc
    _ = given P (pair x y) z - given P y z := by unfold given; rw [e]; ring
    _ = _ := by
      rw [disintegrate, disintegrate P y, ← Finset.sum_sub_distrib]
      simp only [given, mul_sub]

variable [Nonempty G]

def Balanced (L : Latin G) (p : StateLaw) (κ : ℝ) : Prop :=
  ∀ {Ω A : Type} [Fintype Ω] [Fintype A] {n : ℕ}, 0 < n →
    ∀ (P : ProbDist Ω) (m : Ω → A) (x y : Ω → Word G n),
      equivocation P m L x y p ≤ (n : ℝ) / 2 * log2 (Fintype.card G) +
        κ * (given P m x + given P m y)

theorem balanced_cond {L : Latin G} {p : StateLaw} {κ : ℝ} (h : Balanced L p κ)
    (hn : 0 < n) (P : ProbDist Ω) (m : Ω → A) (x y : Ω → Word G n) (z : Ω → C) :
    (∑ s, (iidDist p n).pmf s * given P m (pair (obs L x y s) z)) ≤
      (n : ℝ) / 2 * log2 (Fintype.card G) +
        κ * (given P m (pair x z) + given P m (pair y z)) := by
  simp_rw [side_info, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib, Finset.mul_sum,
    ← average_const (P.map z) ((n : ℝ) / 2 * log2 (Fintype.card G)), ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro c _
  have t := mul_le_mul_of_nonneg_left (h hn (slice P z c) m x y) ((P.map z).nonneg c)
  unfold equivocation at t
  rw [mul_add, Finset.mul_sum] at t
  simp only [mul_left_comm (a := (P.map z).pmf c), mul_add] at t ⊢
  exact t

run_cmd do
  for result in #[``slice_weight, ``slice_map, ``disintegrate, ``side_info, ``balanced_cond] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Shearer
