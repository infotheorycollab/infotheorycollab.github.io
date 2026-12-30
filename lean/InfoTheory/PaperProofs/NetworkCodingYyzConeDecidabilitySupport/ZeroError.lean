import InfoTheory.PaperProofs.NetworkCodingCapacityWellPosed
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open InfoTheory.Problems.NetworkCodingCapacityDecidability
open InfoTheory.PaperProofs.NetworkCodingCapacityWellPosed

variable {V K : ℕ} (net : MultiSourceDAG V K)

/-- All sufficiently long codes must decode every demanded symbol on every input.
The edge and decoder locality conditions are the same as for vanishing error. -/
def IsZeroErrorAchievable (R : ℝ) : Prop :=
  0 ≤ R ∧ ∃ N : ℕ, 0 < N ∧ ∀ t : ℕ, N ≤ t →
      let M : ℕ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((t : ℝ) * R)))
      ∃ (edgeVal : (Fin K → Fin M) → Fin V → Fin V → Fin (2 ^ t))
        (dec : ∀ (v : Fin V) (i : Fin K), (Fin V → Fin (2 ^ t)) → (Fin K → Fin M) → Fin M),
        (∀ msg u v, ¬ (u.1 < v.1 ∧ net.adj u v = true) → (edgeVal msg u v).1 = 0) ∧
        (∀ msg₁ msg₂ u,
          (∀ w : Fin V, edgeVal msg₁ w u = edgeVal msg₂ w u) →
          (∀ i : Fin K, net.src i = u → msg₁ i = msg₂ i) →
          ∀ v : Fin V, edgeVal msg₁ u v = edgeVal msg₂ u v) ∧
        (∀ v i inc msg₁ msg₂,
          (∀ j : Fin K, net.src j = v → msg₁ j = msg₂ j) →
          dec v i inc msg₁ = dec v i inc msg₂) ∧
        ∀ msg v i, net.dem v i = true →
          dec v i (fun w => edgeVal msg w v) msg = msg i

def dagZeroErrorCapacity := sSup {R : ℝ | IsZeroErrorAchievable net R}

theorem zero_zeroError_achievable : IsZeroErrorAchievable net 0 := by
  refine ⟨le_rfl,1,one_pos,fun t _ => ?_⟩
  have hM : Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((t : ℝ) * 0))) = 1 := by simp
  dsimp only
  refine ⟨fun _ _ _ => ⟨0,Nat.two_pow_pos t⟩,
    fun _ _ _ _ => ⟨0,by rw [hM]; exact one_pos⟩,?_,?_,?_,?_⟩
  · intros; rfl
  · intros; rfl
  · intros; rfl
  · intro msg v i _
    apply Fin.ext
    have hm : (msg i).val < 1 := lt_of_lt_of_eq (msg i).isLt hM
    show 0 = (msg i).val
    omega

theorem zeroError_implies_asymp {R : ℝ} (hr : IsZeroErrorAchievable net R) :
    IsAsympAchievable net R := by
  obtain ⟨hR,N,hN,h⟩ := hr
  refine ⟨hR,fun ε hε => ⟨N,hN,fun t ht => ?_⟩⟩
  obtain ⟨enc,dec,ha,hb,hc,hd⟩ := h t ht
  refine ⟨enc,dec,ha,hb,hc,?_⟩
  rw [Finset.filter_false_of_mem]
  · simp only [Finset.card_empty,Nat.cast_zero,zero_div]
    exact hε.le
  · rintro msg _ ⟨v,i,hvi,hne⟩
    exact hne (hd msg v i hvi)

variable (h : ∃ v i, net.dem v i = true ∧ net.src i ≠ v)
include h

theorem dagZeroErrorCapacity_le_dagAsympCapacity :
    dagZeroErrorCapacity net ≤ dagAsympCapacity net :=
  csSup_le ⟨0,zero_zeroError_achievable net⟩ fun _ hR =>
    achievable_le_capacity net h (zeroError_implies_asymp net hR)

/-- Theorem 1, part 1. -/
theorem well_posed :
    IsZeroErrorAchievable net 0 ∧
    (∀ R, IsAsympAchievable net R → R ≤ V) ∧
    0 ≤ dagZeroErrorCapacity net ∧ dagZeroErrorCapacity net ≤ dagAsympCapacity net ∧
    dagAsympCapacity net ≤ V := by
  have bound : BddAbove {R | IsZeroErrorAchievable net R} :=
    (bddAbove_achievable net h).mono fun _ hR => zeroError_implies_asymp net hR
  exact ⟨zero_zeroError_achievable net,
    fun _ hR => (achievable_le_capacity net h hR).trans (capacity_le_card net h),
    le_csSup bound (zero_zeroError_achievable net),
    dagZeroErrorCapacity_le_dagAsympCapacity net h,capacity_le_card net h⟩

open Lean in
run_cmd do
  for n in #[``zero_zeroError_achievable, ``zeroError_implies_asymp,
      ``dagZeroErrorCapacity_le_dagAsympCapacity, ``well_posed] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
