import InfoTheory.Problems.QuantumLdpcRateDistance
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Sharpness of the `d ≥ 2` fixed-weight CSS rate ceiling (`prop:d2-tight`)

For every even `w ≥ 2` and every `t ≥ 1`, the `t`-fold direct sum of the `[[w, w - 2, 2]]`
CSS code (`Hx = Hz` with block-diagonal all-ones rows of length `w`) is a strict `w`-LDPC
binary CSS code of length `n = t * w`, dimension `k = t * (w - 2)`, exact row weight `w`,
exact column weight `1`, attaining `w * k + 2 * n = w * n` with equality.
- When `w ≥ 4`, there is a weight-`2` nontrivial `X`- and `Z`-logical, so exact distance is `2`.
- When `w = 2`, `k = 0` and every normalizer is a stabilizer (distance `∞`, vacuously `≥ 2`).
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.DistanceTwoTight

open InfoTheory.Problems.QuantumLdpcRateDistance

/-- Block-diagonal matrix with `t` rows, each the all-ones vector on a disjoint block of `w`
coordinates. -/
def blockAllOnes (t w : ℕ) : Matrix (Fin t) (Fin (t * w)) (ZMod 2) :=
  fun i j => if (finProdFinEquiv.symm j).1 = i then 1 else 0

theorem blockAllOnes_comm {t w : ℕ} (heven : Even w) (i i' : Fin t) :
    ∑ j : Fin (t * w), blockAllOnes t w i j * blockAllOnes t w i' j = 0 := by
  by_cases h : i = i'
  · subst h
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    have hsum : ∀ a : Fin t, ∑ b : Fin w,
        blockAllOnes t w i (finProdFinEquiv (a, b)) *
          blockAllOnes t w i (finProdFinEquiv (a, b)) =
        if a = i then (w : ZMod 2) else 0 := by
      intro a
      by_cases ha : a = i
      · subst ha; simp [blockAllOnes]
      · simp [blockAllOnes, ha]
    simp_rw [hsum, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    obtain ⟨r, rfl⟩ := heven
    have h2 : (2 : ZMod 2) = 0 := by decide
    push_cast
    rw [← two_mul, h2, zero_mul]
  · apply Finset.sum_eq_zero
    intro j _
    simp only [blockAllOnes]
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) h
    · simp
    · simp
    · simp

theorem blockAllOnes_row_weight {t w : ℕ} (i : Fin t) :
    binWeight (fun j => blockAllOnes t w i j) = w := by
  classical
  unfold binWeight
  have hbij : (Finset.univ.filter fun j : Fin (t * w) => blockAllOnes t w i j ≠ 0) =
      Finset.univ.image (fun b : Fin w => finProdFinEquiv (i, b)) := by
    ext j
    obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Finset.mem_image]
    have heval : blockAllOnes t w i (finProdFinEquiv (a, b)) = if a = i then 1 else 0 := by
      unfold blockAllOnes; rw [Equiv.symm_apply_apply]
    rw [heval]
    constructor
    · intro h
      refine ⟨b, ?_⟩
      by_cases ha : a = i
      · subst ha; rfl
      · simp [ha] at h
    · rintro ⟨b', hb'⟩
      have ha : a = i := (congrArg Prod.fst (finProdFinEquiv.injective hb')).symm
      simp [ha]
  rw [hbij, Finset.card_image_of_injective]
  · simp
  · intro b₁ b₂ h
    exact congrArg Prod.snd (finProdFinEquiv.injective h)

theorem blockAllOnes_col_weight {t w : ℕ} (j : Fin (t * w)) :
    binWeight (fun i => blockAllOnes t w i j) = 1 := by
  classical
  unfold binWeight
  rw [Finset.card_eq_one]
  refine ⟨(finProdFinEquiv.symm j).1, ?_⟩
  ext i
  simp [blockAllOnes, eq_comm]

theorem blockAllOnes_rows_linearIndependent {t w : ℕ} (hw : 0 < w) :
    LinearIndependent (ZMod 2) (fun i : Fin t => fun j : Fin (t * w) => blockAllOnes t w i j) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  let j0 : Fin (t * w) := finProdFinEquiv (i, ⟨0, hw⟩)
  have h := congrFun hc j0
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    blockAllOnes, j0, Equiv.symm_apply_apply] at h
  have : ∑ a : Fin t, c a * (if i = a then (1 : ZMod 2) else 0) = c i := by
    simp [Finset.sum_ite_eq]
  rw [this] at h
  exact h

theorem blockAllOnes_finrank_rowSpace {t w : ℕ} (hw : 0 < w) :
    Module.finrank (ZMod 2) (rowSpace (blockAllOnes t w)) = t := by
  have hli := blockAllOnes_rows_linearIndependent (t := t) hw
  have hspan : rowSpace (blockAllOnes t w) =
      Submodule.span (ZMod 2) (Set.range fun i : Fin t => fun j : Fin (t * w) =>
        blockAllOnes t w i j) := by
    unfold rowSpace
    congr 1
    ext r
    simp [eq_comm]
  rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]

theorem blockAllOnes_mem_rowSpace_iff {t w : ℕ} (hw : 0 < w) (v : Fin (t * w) → ZMod 2) :
    v ∈ rowSpace (blockAllOnes t w) ↔
      ∀ a : Fin t, ∀ b₁ b₂ : Fin w,
        v (finProdFinEquiv (a, b₁)) = v (finProdFinEquiv (a, b₂)) := by
  constructor
  · intro hv
    have hle : rowSpace (blockAllOnes t w) ≤
        { carrier := { u | ∀ a : Fin t, ∀ b₁ b₂ : Fin w,
            u (finProdFinEquiv (a, b₁)) = u (finProdFinEquiv (a, b₂)) }
          add_mem' := by
            intro x y hx hy a b₁ b₂
            simp [hx a b₁ b₂, hy a b₁ b₂]
          zero_mem' := by intro a b₁ b₂; rfl
          smul_mem' := by
            intro c x hx a b₁ b₂
            simp [hx a b₁ b₂] } := by
      rw [rowSpace, Submodule.span_le]
      rintro _ ⟨i, rfl⟩ a b₁ b₂
      simp [blockAllOnes]
    exact hle hv
  · intro hconst
    let c : Fin t → ZMod 2 := fun a => v (finProdFinEquiv (a, ⟨0, hw⟩))
    have hveq : v = ∑ a : Fin t, c a • (fun j : Fin (t * w) => blockAllOnes t w a j) := by
      funext j
      obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, blockAllOnes,
        Equiv.symm_apply_apply]
      have : ∑ x : Fin t, c x * (if a = x then (1 : ZMod 2) else 0) = c a := by
        simp [Finset.sum_ite_eq]
      rw [this]
      exact hconst a b ⟨0, hw⟩
    rw [hveq]
    refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨a, rfl⟩

theorem blockAllOnes_ker_zero_iff {t w : ℕ} (v : Fin (t * w) → ZMod 2) :
    (∀ i : Fin t, ∑ j : Fin (t * w), blockAllOnes t w i j * v j = 0) ↔
      ∀ i : Fin t, ∑ b : Fin w, v (finProdFinEquiv (i, b)) = 0 := by
  refine forall_congr' fun i => ?_
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  have hsum : ∀ a : Fin t, ∑ b : Fin w,
      blockAllOnes t w i (finProdFinEquiv (a, b)) * v (finProdFinEquiv (a, b)) =
      if a = i then ∑ b : Fin w, v (finProdFinEquiv (a, b)) else 0 := by
    intro a
    by_cases ha : a = i
    · subst ha; simp [blockAllOnes]
    · simp [blockAllOnes, ha]
  simp_rw [hsum, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem blockAllOnes_dist_ge_two {t w : ℕ} (_hw : 2 ≤ w) (v : Fin (t * w) → ZMod 2)
    (hker : ∀ i : Fin t, ∑ j : Fin (t * w), blockAllOnes t w i j * v j = 0)
    (hnot : v ∉ rowSpace (blockAllOnes t w)) :
    2 ≤ binWeight v := by
  have hvne : v ≠ 0 := fun h => hnot (h ▸ (rowSpace _).zero_mem)
  by_contra hlt
  have hpos : 0 < binWeight v := by
    unfold binWeight
    rw [Finset.card_pos]
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hvne
    funext j
    by_contra hj
    have hmem : j ∈ Finset.univ.filter fun j => v j ≠ 0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    simp [hempty] at hmem
  have hone : binWeight v = 1 := by omega
  obtain ⟨j0, hj0⟩ := Finset.card_eq_one.mp hone
  obtain ⟨⟨a0, b0⟩, rfl⟩ := finProdFinEquiv.surjective j0
  have hval : v (finProdFinEquiv (a0, b0)) ≠ 0 := by
    have : finProdFinEquiv (a0, b0) ∈ Finset.univ.filter fun j => v j ≠ 0 := by
      rw [hj0]; exact Finset.mem_singleton_self _
    exact (Finset.mem_filter.mp this).2
  have hother : ∀ j ≠ finProdFinEquiv (a0, b0), v j = 0 := by
    intro j hj
    by_contra hvj
    have hmem : j ∈ Finset.univ.filter fun j => v j ≠ 0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvj⟩
    rw [hj0, Finset.mem_singleton] at hmem
    exact hj hmem
  have hsum := (blockAllOnes_ker_zero_iff v).mp hker a0
  have : ∑ b : Fin w, v (finProdFinEquiv (a0, b)) = v (finProdFinEquiv (a0, b0)) := by
    refine Finset.sum_eq_single b0 ?_ (fun h => absurd (Finset.mem_univ _) h)
    intro b _ hb
    exact hother _ (fun he => hb (congrArg Prod.snd (finProdFinEquiv.injective he)))
  rw [this] at hsum
  exact hval hsum

theorem blockAllOnes_exists_weight_two_logical {t w : ℕ} (ht : 1 ≤ t) (hw : 4 ≤ w) :
    ∃ v : Fin (t * w) → ZMod 2,
      (∀ i : Fin t, ∑ j : Fin (t * w), blockAllOnes t w i j * v j = 0) ∧
      v ∉ rowSpace (blockAllOnes t w) ∧
      binWeight v = 2 := by
  let j0 : Fin (t * w) := finProdFinEquiv (⟨0, ht⟩, ⟨0, by omega⟩)
  let j1 : Fin (t * w) := finProdFinEquiv (⟨0, ht⟩, ⟨1, by omega⟩)
  let j2 : Fin (t * w) := finProdFinEquiv (⟨0, ht⟩, ⟨2, by omega⟩)
  have h01 : j0 ≠ j1 := by
    intro h
    have := congrArg (fun x => x.2.val) (finProdFinEquiv.injective h)
    simp at this
  have h02 : j0 ≠ j2 := by
    intro h
    have := congrArg (fun x => x.2.val) (finProdFinEquiv.injective h)
    simp at this
  have h12 : j1 ≠ j2 := by
    intro h
    have := congrArg (fun x => x.2.val) (finProdFinEquiv.injective h)
    simp at this
  let v : Fin (t * w) → ZMod 2 := fun j => if j = j0 ∨ j = j1 then 1 else 0
  refine ⟨v, ?_, ?_, ?_⟩
  · rw [blockAllOnes_ker_zero_iff]
    intro i
    by_cases hi : i = ⟨0, ht⟩
    · subst hi
      have hterm : ∀ b : Fin w,
          v (finProdFinEquiv (⟨0, ht⟩, b)) =
            if b = ⟨0, by omega⟩ ∨ b = ⟨1, by omega⟩ then (1 : ZMod 2) else 0 := by
        intro b
        simp only [v, j0, j1, Equiv.apply_eq_iff_eq, Prod.mk.injEq, true_and]
      simp_rw [hterm]
      have hdisj : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin w)).card = 2 := by
        rw [Finset.card_pair]
        intro h; have := congrArg Fin.val h; simp at this
      have : (∑ b : Fin w, if b = ⟨0, by omega⟩ ∨ b = ⟨1, by omega⟩ then (1 : ZMod 2) else 0) =
          (({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin w)).card : ZMod 2) := by
        rw [Finset.sum_boole]
        congr 2; ext b; simp
      rw [this, hdisj]
      decide
    · apply Finset.sum_eq_zero
      intro b _
      simp only [v, j0, j1, Equiv.apply_eq_iff_eq, Prod.mk.injEq, hi, false_and, or_self, ite_false]
  · intro hv
    have hconst := (blockAllOnes_mem_rowSpace_iff (by omega : 0 < w) v).mp hv
      ⟨0, ht⟩ ⟨0, by omega⟩ ⟨2, by omega⟩
    have hv0 : v j0 = 1 := by simp [v]
    have hv2 : v j2 = 0 := by simp [v, h02.symm, h12.symm]
    exact one_ne_zero (hv0.symm.trans (hconst.trans hv2))
  · classical
    unfold binWeight
    have hset : (Finset.univ.filter fun j : Fin (t * w) => v j ≠ 0) = {j0, j1} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, v, Finset.mem_insert,
        Finset.mem_singleton]
      split_ifs with h <;> simp [h]
    rw [hset, Finset.card_pair h01]

theorem blockAllOnes_w2_no_logical {t : ℕ} (v : Fin (t * 2) → ZMod 2)
    (hker : ∀ i : Fin t, ∑ j : Fin (t * 2), blockAllOnes t 2 i j * v j = 0) :
    v ∈ rowSpace (blockAllOnes t 2) := by
  rw [blockAllOnes_mem_rowSpace_iff (by decide : 0 < 2)]
  intro a b₁ b₂
  have hsum := (blockAllOnes_ker_zero_iff v).mp hker a
  rw [Fin.sum_univ_two] at hsum
  have heq : v (finProdFinEquiv (a, 0)) = v (finProdFinEquiv (a, 1)) := by
    have h1 := congrArg (· + v (finProdFinEquiv (a, 1))) hsum
    simp only [zero_add] at h1
    have h2 : v (finProdFinEquiv (a, 1)) + v (finProdFinEquiv (a, 1)) = 0 :=
      CharTwo.add_self_eq_zero _
    rw [add_assoc, h2, add_zero] at h1
    exact h1
  fin_cases b₁ <;> fin_cases b₂
  · rfl
  · exact heq
  · exact heq.symm
  · rfl

/-- **Proposition `prop:d2-tight` (Sharpness at `d = 2`).**
For every even `w ≥ 2` and every `t ≥ 1`, there is a strict `w`-LDPC binary CSS code
(with exact row weight `w` and exact column weight `1`) of length `n = t * w`,
dimension `k = t * (w - 2)`, satisfying `w * k + 2 * n = w * n`, with `d ≥ 2`:
- if `w ≥ 4`, there exists a weight-`2` nontrivial logical (so exact distance is `2`);
- if `w = 2`, `k = 0` and no nontrivial logical exists (distance `∞`). -/
theorem prop_d2_tight {w t : ℕ} (hw : 2 ≤ w) (heven : Even w) (ht : 1 ≤ t) :
    let n := t * w
    let k := t * (w - 2)
    let H := blockAllOnes t w
    (∀ i j, ∑ u, H i u * H j u = 0) ∧
    (∀ i, binWeight (fun u => H i u) = w) ∧
    (∀ u, binWeight (fun i => H i u) = 1) ∧
    k + Module.finrank (ZMod 2) (rowSpace H) + Module.finrank (ZMod 2) (rowSpace H) = n ∧
    w * k + 2 * n = w * n ∧
    (∀ v, (∀ i, ∑ u, H i u * v u = 0) → v ∉ rowSpace H → 2 ≤ binWeight v) ∧
    ExistsQLDPCCSSCode n k 2 w ∧
    (4 ≤ w → ∃ v, (∀ i, ∑ u, H i u * v u = 0) ∧ v ∉ rowSpace H ∧ binWeight v = 2) ∧
    (w = 2 → k = 0 ∧ ∀ v, (∀ i, ∑ u, H i u * v u = 0) → v ∈ rowSpace H) := by
  dsimp only
  have hcomm := blockAllOnes_comm (t := t) heven
  have hrw := blockAllOnes_row_weight (t := t) (w := w)
  have hcw := blockAllOnes_col_weight (t := t) (w := w)
  have hrank := blockAllOnes_finrank_rowSpace (t := t) (by omega : 0 < w)
  have hk : t * (w - 2) + Module.finrank (ZMod 2) (rowSpace (blockAllOnes t w)) +
      Module.finrank (ZMod 2) (rowSpace (blockAllOnes t w)) = t * w := by
    rw [hrank]
    calc t * (w - 2) + t + t = t * (w - 2) + t * 2 := by ring
      _ = t * ((w - 2) + 2) := by rw [← Nat.mul_add]
      _ = t * w := by rw [Nat.sub_add_cancel hw]
  have htight : w * (t * (w - 2)) + 2 * (t * w) = w * (t * w) := by
    calc w * (t * (w - 2)) + 2 * (t * w)
        = (t * w) * (w - 2) + (t * w) * 2 := by ring
      _ = (t * w) * ((w - 2) + 2) := by rw [← Nat.mul_add]
      _ = w * (t * w) := by rw [Nat.sub_add_cancel hw]; ring
  have hdist := blockAllOnes_dist_ge_two (t := t) hw
  have hex : ExistsQLDPCCSSCode (t * w) (t * (w - 2)) 2 w :=
    ⟨t, t, blockAllOnes t w, blockAllOnes t w, hcomm,
      fun i => (hrw i).le, fun u => (hcw u).le.trans (by omega),
      fun i => (hrw i).le, fun u => (hcw u).le.trans (by omega),
      hk.le, hdist, hdist⟩
  refine ⟨hcomm, hrw, hcw, hk, htight, hdist, hex, ?_, ?_⟩
  · intro hw4
    exact blockAllOnes_exists_weight_two_logical ht hw4
  · intro hw2
    subst hw2
    exact ⟨by simp, blockAllOnes_w2_no_logical⟩

end InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.DistanceTwoTight
