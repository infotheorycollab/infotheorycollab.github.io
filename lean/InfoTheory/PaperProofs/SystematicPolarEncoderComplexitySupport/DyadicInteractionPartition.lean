import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.CauchyDyadicNeighbors

/-! Unique interaction levels and the per-level support count. -/

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- On a hierarchy indexed from coarse to fine, every pair is either still
    near at the leaves or first becomes separated at one unique level. -/
theorem dyadic_pair_first_separation (near : ℕ → Prop) (D : ℕ)
    (hParent : ∀ j < D, near (j + 1) → near j) :
    near D ∨ ∃! j : ℕ, j ≤ D ∧ ¬near j ∧ (j = 0 ∨ near (j - 1)) := by
  classical
  by_cases hNear : near D
  · exact Or.inl hNear
  · right
    have hExists : ∃ j, ¬near j := ⟨D,hNear⟩
    let l := Nat.find hExists
    have hD : l ≤ D := Nat.find_min' hExists hNear
    have hFar : ¬near l := Nat.find_spec hExists
    have hPast (i j : ℕ) (hij : i ≤ j) (hj : j ≤ D) (hn : near j) : near i := by
      induction j, hij using Nat.le_induction with
      | base => exact hn
      | succ k hk ih =>
        exact ih (by omega) (hParent k (by omega) hn)
    refine ⟨l, ⟨hD,hFar,?_⟩, ?_⟩
    · by_cases hz : l = 0
      · exact Or.inl hz
      · right
        exact not_not.mp (Nat.find_min hExists (show l - 1 < l by omega))
    · intro j hj
      have hlo : l ≤ j := Nat.find_min' hExists hj.2.1
      by_contra! hne
      have hj' : l ≤ j - 1 := by omega
      have hnear : near (j - 1) := hj.2.2.resolve_left (by omega)
      exact hFar (hPast l (j - 1) hj' (by omega) hnear)

/-- Contiguous boxes of size B support at most B times their box count many
    source coordinates. The quotient/remainder map gives the injection. -/
theorem dyadic_box_support_card_le {n B : ℕ} (hB : 0 < B) (J : Finset (Fin n)) :
    (by
      classical
      let box (i : Fin (n * B)) : Fin n := ⟨i.val / B, (Nat.div_lt_iff_lt_mul hB).mpr i.isLt⟩
      exact (Finset.univ.filter fun i => box i ∈ J).card ≤ J.card * B) := by
  classical
  dsimp only
  let box (i : Fin (n * B)) : Fin n := ⟨i.val / B, (Nat.div_lt_iff_lt_mul hB).mpr i.isLt⟩
  let S := Finset.univ.filter fun i => box i ∈ J
  let f (i : S) : J × Fin B :=
    (⟨box i.val, (Finset.mem_filter.mp i.property).2⟩, ⟨i.val.val % B, Nat.mod_lt _ hB⟩)
  have hf : Function.Injective f := by
    intro i j he
    have hdiv : i.val.val / B = j.val.val / B := congrArg (fun v : J × Fin B => v.1.val.val) he
    have hrem : i.val.val % B = j.val.val % B := congrArg (fun v : J × Fin B => v.2.val) he
    apply Subtype.ext
    apply Fin.ext
    calc
      i.val.val = B * (i.val.val / B) + i.val.val % B := (Nat.div_add_mod _ _).symm
      _ = B * (j.val.val / B) + j.val.val % B := by rw [hdiv, hrem]
      _ = j.val.val := Nat.div_add_mod _ _
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at hc
  exact hc

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
