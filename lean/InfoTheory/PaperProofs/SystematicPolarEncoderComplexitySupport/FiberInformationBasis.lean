import Mathlib.LinearAlgebra.Matrix.Rank

/-! Selecting independent coordinate rows from an injective restriction. -/

open Matrix Set

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- A finite matrix has an independent row selection of size equal to its rank. -/
theorem matrix_rowBasis_selection {K R C : Type*} [Field K] [Fintype R] [DecidableEq R]
    [Fintype C] [DecidableEq C] (A : Matrix R C K) :
    ∃ rows : Fin A.rank ↪ R, (A.submatrix rows id).rank = A.rank := by
  classical
  have hrank : Module.finrank K (Submodule.span K (Set.range A.row)) = A.rank := by
    change Module.finrank K (Submodule.span K (Set.range Aᵀ.col)) = A.rank
    rw [← rank_eq_finrank_span_cols Aᵀ, rank_transpose]
  obtain ⟨f, hf, hspan, hindependent⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range A.row)
  let e := finCongr hrank.symm
  have hmember (i : Fin A.rank) := hf (e i)
  choose row hr using hmember
  have hinj : Function.Injective row := by
    intro i j hij
    apply e.injective
    apply hindependent.injective
    rw [← hr i, ← hr j, hij]
  let rows : Fin A.rank ↪ R := ⟨row, hinj⟩
  refine ⟨rows, ?_⟩
  have hrow : (A.submatrix rows id).row = f ∘ e := by
    funext i
    exact hr i
  have hrange : Set.range (f ∘ e) = Set.range f := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨e i, rfl⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨j, rfl⟩ := e.surjective i
      exact ⟨j, rfl⟩
  rw [← rank_transpose, rank_eq_finrank_span_cols]
  change Module.finrank K (Submodule.span K (Set.range (A.submatrix rows id).row)) = A.rank
  rw [hrow, hrange, hspan, hrank]

/-- An injective map expressed by a matrix remains injective on a subset of
exactly as many coordinate rows as the input dimension. -/
theorem matrix_injective_rowBasis_selection {K R C : Type*} [Field K] [Fintype R] [DecidableEq R]
    [Fintype C] [DecidableEq C] (A : Matrix R C K) (h : Function.Injective A.mulVecLin) :
    ∃ rows : Fin (Fintype.card C) ↪ R, Function.Bijective (A.submatrix rows id).mulVecLin := by
  classical
  have hrank : A.rank = Fintype.card C := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj h, Module.finrank_pi]
  obtain ⟨basisRows, hbasisRows⟩ := matrix_rowBasis_selection A
  let e := finCongr hrank.symm
  let rows := e.toEmbedding.trans basisRows
  refine ⟨rows, ?_⟩
  let f := (A.submatrix rows id).mulVecLin
  have hdim : Module.finrank K (LinearMap.range f) = Fintype.card C := by
    change ((A.submatrix basisRows id).submatrix e (Equiv.refl C)).rank = Fintype.card C
    rw [Matrix.rank_submatrix, hbasisRows, hrank]
  have hsurj : Function.Surjective f := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [hdim, Module.finrank_pi, Fintype.card_fin]
  have hinj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply Submodule.finrank_eq_zero.mp
    have hk := LinearMap.finrank_range_add_finrank_ker f
    rw [hdim, Module.finrank_pi] at hk
    omega
  exact ⟨hinj, hsurj⟩


/-- An injective global restriction of independent copies of one generator
contains a coordinate basis in every fiber. -/
theorem fiber_information_basis {K R C T : Type*} [Field K] [Fintype R] [DecidableEq R]
    [Fintype C] [DecidableEq C] [DecidableEq T] (A : Matrix R C K)
    (selected : R × T → Prop) [DecidablePred selected]
    (hinj : Function.Injective (fun x : T → C → K => fun w : {w // selected w} =>
      (A *ᵥ x w.val.2) w.val.1)) (t : T) :
    ∃ rows : Fin (Fintype.card C) ↪ {r : R // selected (r, t)},
      Function.Bijective (A.submatrix (fun i => (rows i).val) id).mulVecLin := by
  classical
  let B := A.submatrix (fun r : {r : R // selected (r, t)} => r.val) id
  have hB : Function.Injective B.mulVecLin := by
    intro x y hxy
    have hxy' (r : {r : R // selected (r, t)}) : (A *ᵥ x) r.val = (A *ᵥ y) r.val :=
      congrFun hxy r
    have h := hinj (a₁ := Pi.single t x) (a₂ := Pi.single t y) (by
      funext w
      by_cases hw : w.val.2 = t
      · let r : {r : R // selected (r, t)} := ⟨w.val.1, by
          have hp : (w.val.1, t) = w.val := Prod.ext rfl hw.symm
          rw [hp]
          exact w.property⟩
        simpa only [hw, Pi.single_eq_same] using hxy' r
      · simp only [Pi.single_eq_of_ne hw])
    simpa only [Pi.single_eq_same] using congrFun h t
  obtain ⟨rows, hrows⟩ := matrix_injective_rowBasis_selection B hB
  exact ⟨rows, hrows⟩

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
