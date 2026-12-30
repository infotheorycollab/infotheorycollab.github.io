import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.ReedSolomonDyadicAction
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.MultipoleLeafCircuits
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.MultipoleUpwardCircuit
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.MultiplyAddComposition
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Logic.Equiv.Fin.Basic

/-! The explicit leaf and upward stages retain moments at every Cauchy level. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

noncomputable def reedSolomonDyadicMoment {B D : ℕ} (hB : 0 < B)
    (j : ℕ) (a : Fin (dyadicLevelBoxes j)) (r : ℕ)
    (v : Fin (dyadicLevelBoxes D * B) → ℂ) : ℂ :=
  if hj : j ≤ D then dyadicSourceMoment hB hj reedSolomonGridSource
    (fun b => reedSolomonGridCharge b * v b) (dyadicCircleBoxCenter j) a r else 0

private theorem leaf_box_coordinates {B D : ℕ} (hB : 0 < B) (a : Fin (dyadicLevelBoxes D * B)) :
    dyadicLevelBoxOf hB le_rfl a = (finProdFinEquiv.symm a).1 := by
  apply Fin.ext
  change a.val / dyadicLevelWidth B D D = a.val / B
  simp [dyadicLevelWidth]

/-- The explicit leaf pass computes every truncated moment at the finest
    level using one multiply-add per source and retained degree. -/
theorem reedSolomonDyadic_leaf_circuit {B D : ℕ} (p : ℕ) (hB : 0 < B) :
    ∃ T, MultiplyAddSteps (multiplyAddInputs ℂ (Fin (dyadicLevelBoxes D * B)))
      ((dyadicLevelBoxes D * B) * p) T ∧
      ∀ i : Fin (dyadicLevelBoxes D), ∀ r : Fin p, reedSolomonDyadicMoment hB D i r.val ∈ T := by
  classical
  let I := Fin (dyadicLevelBoxes D * B)
  let E : Fin (dyadicLevelBoxes D) × Fin B ≃ I := finProdFinEquiv
  let S := multiplyAddInputs ℂ I
  let offset (z : Fin (dyadicLevelBoxes D) × Fin B) :=
    reedSolomonGridSource (E z) - dyadicCircleBoxCenter D z.1
  obtain ⟨T, hT, hM⟩ := multipole_leaf_moments_circuit (B := B) (p := p) S
    (fun z v => v (E z)) (fun z => reedSolomonGridCharge (E z)) offset (Set.mem_insert _ _)
    (fun z => Set.mem_insert_of_mem _ ⟨E z, rfl⟩)
  refine ⟨T, by simpa only [Fintype.card_fin, mul_right_comm] using hT, ?_⟩
  intro i r
  let e : Fin B ↪ I := ⟨fun b => E (i,b), fun b c h => congrArg Prod.snd (E.injective h)⟩
  have hFiber : Finset.univ.map e =
      Finset.univ.filter (fun b => dyadicLevelBoxOf hB le_rfl b = i) := by
    ext b
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, leaf_box_coordinates hB]
    constructor
    · rintro ⟨c, rfl⟩
      change (E.symm (E (i,c))).1 = i
      rw [Equiv.symm_apply_apply]
    · intro hb
      refine ⟨(E.symm b).2, ?_⟩
      change E (i, (E.symm b).2) = b
      rw [← (show (E.symm b).1 = i from hb)]
      exact E.apply_symm_apply b
  have hSignal : reedSolomonDyadicMoment hB D i r.val =
      fun v => ∑ j : Fin B, reedSolomonGridCharge (E (i,j)) * offset (i,j) ^ r.val * v (E (i,j)) := by
    funext v
    rw [reedSolomonDyadicMoment, dite_eq_left le_rfl, dyadicSourceMoment, ← hFiber, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro j _
    change reedSolomonGridCharge (E (i,j)) * v (E (i,j)) * offset (i,j) ^ r.val = _
    ring
  rw [hSignal]
  exact hM i r

private theorem reedSolomonDyadicMoment_layer {B D : ℕ} (p : ℕ) (hB : 0 < B) (j : ℕ) (hj : j < D)
    (S : Set ((Fin (dyadicLevelBoxes D * B) → ℂ) → ℂ)) (hZero : (fun _ => (0 : ℂ)) ∈ S)
    (hChild : ∀ i : Fin (dyadicLevelBoxes (j + 1)), ∀ r : Fin p,
      reedSolomonDyadicMoment hB (j + 1) i r.val ∈ S) :
    ∃ T, MultiplyAddSteps S (dyadicLevelBoxes j * (p * (p + 1))) T ∧
      ∀ i : Fin (dyadicLevelBoxes j), ∀ r : Fin p, reedSolomonDyadicMoment hB j i r.val ∈ T := by
  let shift (i : Fin (dyadicLevelBoxes j) × Bool) :=
    dyadicCircleBoxCenter (j + 1) (dyadicBoxChild i.1 i.2) - dyadicCircleBoxCenter j i.1
  obtain ⟨T, hT, hUp⟩ := multipole_upward_circuit (p := p) S shift
    (fun z => reedSolomonDyadicMoment hB (j + 1) (dyadicBoxChild z.1 z.2.1) z.2.2.val)
    hZero (fun z => hChild (dyadicBoxChild z.1 z.2.1) z.2.2)
  refine ⟨T, by simpa only [Fintype.card_fin] using hT, ?_⟩
  intro i r
  have he : reedSolomonDyadicMoment (D := D) hB j i r.val =
    (fun v : Fin (dyadicLevelBoxes D * B) → ℂ => ∑ b : Bool, ∑ s : Fin (r.val + 1),
      ((r.val.choose s.val : ℂ) * shift (i,b) ^ (r.val - s.val)) *
        reedSolomonDyadicMoment hB (j + 1) (dyadicBoxChild i b) s.val v) := by
    funext v
    simp only [reedSolomonDyadicMoment, dite_eq_left hj.le, dite_eq_left (show j + 1 ≤ D from hj), shift]
    exact dyadicSourceMoment_translate hB hj reedSolomonGridSource (fun a => reedSolomonGridCharge a * v a)
      (dyadicCircleBoxCenter j) (dyadicCircleBoxCenter (j + 1)) i r.val
  rw [he]
  exact hUp i r

/-- Combining the upward netlists retains every exact moment at its stated
    combined leaf and parent gate cost. -/
theorem reedSolomonDyadic_moment_circuit {B D : ℕ} (p : ℕ) (hB : 0 < B) :
    ∃ n ≤ (dyadicLevelBoxes D * B) * p +
      (∑ j ∈ Finset.range D, dyadicLevelBoxes j) * (p * (p + 1)),
      ∃ T, MultiplyAddSteps (multiplyAddInputs ℂ (Fin (dyadicLevelBoxes D * B))) n T ∧
        ∀ j ≤ D, ∀ i : Fin (dyadicLevelBoxes j), ∀ r : Fin p, reedSolomonDyadicMoment hB j i r.val ∈ T := by
  let I := Fin (dyadicLevelBoxes D * B)
  let layer (s : ℕ) : Set ((I → ℂ) → ℂ) := Set.range
    (fun z : Fin (dyadicLevelBoxes (D - (s + 1))) × Fin p =>
      reedSolomonDyadicMoment hB (D - (s + 1)) z.1 z.2.val)
  let cost (s : ℕ) := dyadicLevelBoxes (D - (s + 1)) * (p * (p + 1))
  obtain ⟨S,hS,hLeaf⟩ := reedSolomonDyadic_leaf_circuit (D := D) p hB
  have hLevel (s : ℕ) (hs : s < D) (U : Set ((I → ℂ) → ℂ)) (hRetain : S ⊆ U)
      (hEarlier : ∀ t < s, layer t ⊆ U) :
      ∃ n ≤ cost s, ∃ V, MultiplyAddSteps U n V ∧ layer s ⊆ V := by
    let j := D - (s + 1)
    have hj : j < D := by dsimp [j]; omega
    have he : j + 1 = D - s := by dsimp [j]; omega
    have hChild {q : ℕ} (hq : q = D - s) (i : Fin (dyadicLevelBoxes q)) (r : Fin p) :
        reedSolomonDyadicMoment hB q i r.val ∈ U := by
      subst q
      cases s with
      | zero => simpa only [Nat.sub_zero] using hRetain (hLeaf i r)
      | succ t =>
        exact hEarlier t (Nat.lt_succ_self _) ⟨(i,r),rfl⟩
    have hZero : (fun _ : I → ℂ => (0 : ℂ)) ∈ U := hRetain (hS.available (Set.mem_insert _ _))
    obtain ⟨V,hV,hNew⟩ := reedSolomonDyadicMoment_layer p hB j hj U hZero (hChild he)
    refine ⟨cost s, le_rfl, V, hV, ?_⟩
    rintro f ⟨⟨i,r⟩,rfl⟩
    exact hNew i r
  obtain ⟨n,hn,T,hT,hOut⟩ := MultiplyAddSteps.boundedLayers S layer cost D hLevel
  refine ⟨_, ?_, T, hS.append hT, ?_⟩
  · apply Nat.add_le_add_left
    apply hn.trans_eq
    unfold cost
    have hReflect := Finset.sum_range_reflect dyadicLevelBoxes D
    simp only [Nat.sub_sub, Nat.add_comm 1] at hReflect
    rw [← Finset.sum_mul, hReflect]
  · intro j hj i r
    rcases Nat.lt_or_eq_of_le hj with h | rfl
    · let s := D - (j + 1)
      have hs : s < D := by dsimp [s]; omega
      have he : D - (s + 1) = j := by dsimp [s]; omega
      have h' (q : ℕ) (e : q = D - (s + 1)) (i' : Fin (dyadicLevelBoxes q)) :
          reedSolomonDyadicMoment hB q i' r.val ∈ T := by
        subst q
        exact hOut s hs ⟨(i',r), rfl⟩
      exact h' j he.symm i
    · exact hT.available (hLeaf i r)

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
