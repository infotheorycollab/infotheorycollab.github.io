import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Concatenate
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Parallel
import Mathlib.Analysis.Subadditive

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss
open InfoTheory InfoTheory.Bridge Real Filter Topology

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]

theorem post_MI (W : DMC A B) (U : DMC A C) (g : B → C)
    (h : ∀ x, dmcRow U x = (dmcRow W x).map g) (P : ProbDist A) :
    U.mutualInfo P ≤ W.mutualInfo P := by
  classical
  have he : U.joint P = (W.joint P).map (Prod.map id g) := by
    unfold DMC.joint ProbDist.map
    congr
    funext z
    obtain ⟨x,c⟩ := z
    dsimp
    have hh := congrArg (fun Q : ProbDist C => Q.pmf c) (h x)
    simp only [dmcRow,ProbDist.map] at hh
    rw [hh, Finset.mul_sum, Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.sum_eq_single x]
    · simp [Prod.map]
    · intro a _ ha
      simp [Prod.map,ha]
    · simp
  unfold DMC.mutualInfo
  rw [he]
  exact mutualInfo_map_right_le _ _

theorem pre_post_capacity [Nonempty A] (W : DMC B C) (U : DMC A D) (f : A → B) (g : C → D)
    (h : ∀ x, dmcRow U x = (dmcRow W (f x)).map g) :
    U.capacity ≤ W.capacity := by
  unfold DMC.capacity
  refine csSup_le ⟨_, ProbDist.uniform, rfl⟩ ?_
  rintro _ ⟨P,rfl⟩
  apply le_trans (post_MI (dmcPrecomp W f) U g h P)
  unfold DMC.mutualInfo
  rw [dmcPrecomp_mutualInfo_eq]
  exact dmc_mutualInfo_le_capacity _ _

variable {ρ q : ℝ} (hr : ρ ∈ Interior) (hq : q ∈ Interior) {m n : ℕ}

noncomputable def masks (hq : q ∈ Interior) (n : ℕ) :=
  iidDist (ProbDist.bernoulli q hq.1.le hq.2.le) n

theorem output_expectation (x : Word n) (g : Output n → ℝ) :
    ∑ y, (channel hr hq n).trans x y * g y =
      ∑ z, ((symm ρ ⟨hr.1.le,hr.2.le⟩).power n).trans x z *
        ∑ u, (masks hq n).pmf u * g (pack z u) := by
  simp_rw [fun z => sum_pmf_mul_comp (masks hq n) (pack z) g]
  change ∑ y, (∑ z, _ * (deletion hq n).trans z y) * g y = _
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  rfl

theorem word_sum (g : Word (m+n) → ℝ) :
    ∑ z, g z = ∑ x : Word m, ∑ y : Word n, g (Fin.append x y) := by
  rw [← Equiv.sum_comp (Fin.appendEquiv m n) g, Fintype.sum_prod_type]
  rfl

theorem append_masks (u : Word m) (v : Word n) :
    (masks hq (m+n)).pmf (Fin.append u v) = (masks hq m).pmf u * (masks hq n).pmf v := by
  simp only [masks, iidDist, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

theorem append_flips (W : DMC Bool Bool) (x u : Word m) (y v : Word n) :
    (W.power (m+n)).trans (Fin.append x y) (Fin.append u v) =
      (W.power m).trans x u * (W.power n).trans y v := by
  simp only [DMC.power, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

theorem split_expectation (x : Word m) (y : Word n) (g : Output (m+n) → ℝ) :
    ∑ z, (channel hr hq (m+n)).trans (Fin.append x y) z * g z =
      ∑ u, (channel hr hq m).trans x u *
        ∑ v, (channel hr hq n).trans y v * g (concatenate u v) := by
  rw [output_expectation, output_expectation]
  simp_rw [fun u => output_expectation hr hq y (fun v => g (concatenate u v))]
  rw [word_sum]
  apply Finset.sum_congr rfl
  intro a _
  conv_rhs =>
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [word_sum, append_flips]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  rw [append_masks, pack_append]
  ring

theorem split_row (x : Word m) (y : Word n) :
    dmcRow (channel hr hq (m+n)) (Fin.append x y) =
      (dmcRow (parallel (channel hr hq m) (channel hr hq n)) (x,y)).map
        (fun t => concatenate t.1 t.2) := by
  classical
  unfold dmcRow ProbDist.map parallel
  congr
  funext z
  dsimp only
  rw [Fintype.sum_prod_type]
  simpa only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.mul_sum, mul_assoc] using
    split_expectation hr hq x y (fun t => if t = z then 1 else 0)

theorem subadditive : Subadditive (fun n => (channel hr hq n).capacity) := by
  intro m n
  apply le_trans _ (parallel_le (channel hr hq m) (channel hr hq n))
  apply pre_post_capacity _ _ (Fin.appendEquiv m n).symm
    (fun t => concatenate t.1 t.2)
  intro z
  obtain ⟨⟨x,y⟩,rfl⟩ := (Fin.appendEquiv (α := Bool) m n).surjective z
  rw [Equiv.symm_apply_apply]
  exact split_row hr hq x y

include hr hq in
theorem capacity_limit : Tendsto (rate ρ q) atTop (𝓝 (capacity ρ q)) := by
  let u := fun n => (channel hr hq n).capacity * log 2 / q
  have hu : Subadditive u := by
    intro m n
    unfold u
    rw [← add_div, ← add_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (subadditive hr hq m n) (log_nonneg (by norm_num))) hq.1.le
  have he : (fun n : ℕ => u n / n) = rate ρ q := by
    funext n
    unfold u rate
    rw [dite_eq_left ⟨hr,hq⟩, div_div, mul_comm q]
  have hb : BddBelow (Set.range fun n : ℕ => u n / n) := by
    rw [he]
    refine ⟨0, ?_⟩
    rintro _ ⟨n,rfl⟩
    exact rate_nonneg _ _ _
  have ht := hu.tendsto_lim hb
  rw [Subadditive.lim, he, show Set.Ici (1:ℕ) = Set.Ioi 0 by ext; simp; omega] at ht
  exact ht

run_cmd do
  for result in #[``post_MI, ``pre_post_capacity, ``output_expectation, ``word_sum,
      ``append_masks, ``append_flips, ``split_expectation, ``split_row, ``subadditive,
      ``capacity_limit] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss
