import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.WalshKL

/-! Relative entropy of a projection onto a fixed set of coordinates. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset InfoTheory.Bridge InfoTheory.Known.Operational
noncomputable section
variable {T : ℕ} {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

theorem projected_walsh_KL (P : ProbDist (Words T)) (s : Finset (Fin T)) (read : Words T → B)
    (hs : ∀ x y, read x = read y ↔ ∀ i ∈ s, x i = y i)
    (hu : ∀ b, ((iidDist fairSeed T).map read).pmf b = 1/(2:ℝ)^s.card)
    (hQ : (iidDist fairSeed T).map read = (ProbDist.uniform (α := B))) :
    let W := walshWeight s (centeredCoef P)
    let D := Real.log 2 * klDivergence (P.map read) ProbDist.uniform
    D ≤ W 1 ∧ D ≤ W 1 / 2 + Real.sqrt (W 1) * W 3 / 2 := by
  intro W D
  let f := walshSeries s (centeredCoef P)
  let U := iidDist fairSeed T
  have hpos : ∀ b, 0 < (U.map read).pmf b := by
    intro b
    unfold U
    rw [hu]
    positivity
  have hden (a : Words T) : 1+f a = (P.map read).pmf (read a) / (U.map read).pmf (read a) := by
    unfold f U
    rw [walsh_density P s read hs,hu,one_div,div_inv_eq_mul,mul_comm]
  have hge (a : Words T) : -1 ≤ f a := by
    have hh := (hden a).trans_ge (div_nonneg ((P.map read).nonneg _) (hpos _).le)
    linarith
  obtain ⟨hm,hkl⟩ := kl_from_density (P.map read) U read hpos f hden
  unfold U at hkl
  rw [hQ] at hkl
  unfold D W
  rw [hkl,← walsh_parseval s (centeredCoef P)]
  exact ⟨centered_chisq U f hge hm, (centered_cubic U f hge hm).trans
    (add_le_add le_rfl (div_le_div_of_nonneg_right (by
      rw [walsh_parseval]
      exact walsh_third s (centeredCoef P)) (by norm_num)))⟩

theorem full_walsh_KL (P : ProbDist (Words T)) :
    let W := walshWeight univ (centeredCoef P)
    let D := Real.log 2 * klDivergence P ProbDist.uniform
    D ≤ W 1 ∧ D ≤ W 1 / 2 + Real.sqrt (W 1) * W 3 / 2 := by
  have hi (Q : ProbDist (Words T)) : Q.map id = Q := by
    apply av_ext
    intro f
    unfold av
    rw [← sum_pmf_mul_comp]
    rfl
  have hu (b : Words T) :
      ((iidDist fairSeed T).map id).pmf b = 1/(2:ℝ)^(univ : Finset (Fin T)).card := by
    rw [hi]
    simp [iidDist,fairSeed,ProbDist.uniform]
  have hQ : (iidDist fairSeed T).map id = ProbDist.uniform := by
    apply probDist_eq_of_pmf
    intro b
    rw [hu]
    simp [ProbDist.uniform]
  have hs : ∀ x y : Words T, id x = id y ↔ ∀ i ∈ (univ : Finset (Fin T)), x i = y i := by
    intro x y
    simp [funext_iff]
  simpa only [hi P] using projected_walsh_KL P univ id hs hu hQ

def keptMask (m : Words T) : Finset (Fin T) := univ.filter (fun i => m i = true)

lemma kept_card (m : Words T) : (keptMask m).card = Fintype.card (Kept m) := by
  simp [keptMask, Kept, Fintype.card_subtype]

theorem kept_kl_le (P : ProbDist (Words T)) (m : Words T) :
    Real.log 2 * klDivergence (P.map (retain m)) ProbDist.uniform ≤
      walshWeight (keptMask m) (centeredCoef P) 1 := by
  have hs : ∀ x y, retain m x = retain m y ↔ ∀ i ∈ keptMask m, x i = y i := by
    intro x y
    constructor
    · intro h i hi
      exact congrFun h ⟨i,(mem_filter.mp hi).2⟩
    · intro h
      funext i
      exact h i.val (mem_filter.mpr ⟨mem_univ _,i.property⟩)
  have hu (b : Kept m → Bool) : ((iidDist fairSeed T).map (retain m)).pmf b =
      1/(2:ℝ)^(keptMask m).card := by
    have he := product_read_pmf (fun _ : Fin T => fairSeed) (fun i : Kept m => i.val)
      Subtype.val_injective (retain m) id Function.injective_id (fun _ _ => rfl) b
    refine he.trans ?_
    simp [fairSeed,ProbDist.uniform,kept_card]
  have hQ : (iidDist fairSeed T).map (retain m) = ProbDist.uniform := by
    apply probDist_eq_of_pmf
    intro b
    rw [hu]
    simp [ProbDist.uniform,kept_card]
  exact (projected_walsh_KL P (keptMask m) (retain m) hs hu hQ).1

end
run_cmd do
  for result in #[``projected_walsh_KL, ``full_walsh_KL, ``kept_card, ``kept_kl_le] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
