import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ChannelDualProduct
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.MergeIdentities

/-! # Deterministic charts for the two-letter BSSC dual maximum -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory InfoTheory.Bridge

private noncomputable abbrev bssc₂ := bcPower binarySkewSymmetricBC 2

private noncomputable abbrev bsscDual₂ := dualFuncB bssc₂ (1 / 2) (fun _ => 0)

private def bsscFlipWord : BoolVec 2 ≃ BoolVec 2 where
  toFun x i := !x i
  invFun x i := !x i
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

private def bsscSwapWord : BoolVec 2 ≃ BoolVec 2 :=
  (finTwoArrowEquiv Bool).trans ((Equiv.prodComm Bool Bool).trans (finTwoArrowEquiv Bool).symm)

private lemma bssc_swap_word_trans (x y z : BoolVec 2) :
    bssc₂.trans (bsscSwapWord x) (bsscSwapWord y, bsscSwapWord z) = bssc₂.trans x (y, z) := by
  simp [bssc₂, bcPower, Fin.prod_univ_two, bsscSwapWord, finTwoArrowEquiv, mul_comm]

private lemma bssc_flip_and_swap_bit_trans (x y z : Bool) :
    binarySkewSymmetricBC.trans (!x) (!z, !y) = binarySkewSymmetricBC.trans x (y, z) := by
  cases x <;> cases y <;> cases z <;> norm_num [binarySkewSymmetricBC]

private lemma bssc_flip_and_swap_word_trans (x y z : BoolVec 2) :
    bssc₂.trans (bsscFlipWord x) (bsscFlipWord z, bsscFlipWord y) = bssc₂.trans x (y, z) := by
  change (∏ i : Fin 2, binarySkewSymmetricBC.trans (!x i) (!z i, !y i)) = _
  simp only [bssc_flip_and_swap_bit_trans]
  rfl

private lemma bssc_nonempty_fin_of_law {A B : ℕ} (P : ProbDist (Fin A × Fin B)) :
    0 < A ∧ 0 < B := by
  have hNonempty : Nonempty (Fin A × Fin B) := by
    by_contra h
    let _ : IsEmpty (Fin A × Fin B) := not_nonempty_iff.mp h
    simpa using P.sum_one
  rcases hNonempty with ⟨⟨a, b⟩⟩
  exact ⟨Nat.zero_lt_of_lt a.isLt, Nat.zero_lt_of_lt b.isLt⟩

/-- The finite nonduplicate reduction leaves only constant-auxiliary, two-by-two,
and two-by-three charts and their transposes. -/
theorem bssc_dual₂_supportedChart (hAGN : AnantharamGohariNair19Thm3 bssc₂) :
    ∃ (kU kV : ℕ) (f : Fin kU → Fin kV → BoolVec 2) (P : ProbDist (Fin kU × Fin kV)),
      (kU = 1 ∧ 1 ≤ kV ∧ kV ≤ 4 ∨
       kV = 1 ∧ 1 ≤ kU ∧ kU ≤ 4 ∨ kU = 2 ∧ (kV = 2 ∨ kV = 3) ∨ kU = 3 ∧ kV = 2) ∧
      (∀ u₁ u₂, (∀ v, f u₁ v = f u₂ v) → u₁ = u₂) ∧
      (∀ v₁ v₂, (∀ u, f u v₁ = f u v₂) → v₁ = v₂) ∧
      bsscDual₂ = dualFuncG bssc₂ (1 / 2) (fun _ => 0) (P.map (fun uv => (uv.1, uv.2, f uv.1 uv.2))) := by
  obtain ⟨kU, kV, f, P, hSize, hRow, hCol, hOpt⟩ := agn_det_nonduplicate_reduction bssc₂ hAGN
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (fun _ => 0)
  have hCard : Fintype.card (BoolVec 2) = 4 := by norm_num [BoolVec, Fintype.card_fun]
  rw [hCard] at hSize
  obtain ⟨hU, hV⟩ := bssc_nonempty_fin_of_law P
  exact ⟨kU, kV, f, P, by omega, hRow, hCol, hOpt⟩

/-- A one-row encoder has the objective of the branch `U` constant, `V = X²`. -/
theorem bssc_dual₂_oneRow_eq_branch {k : ℕ} (f : Fin 1 → Fin k → BoolVec 2)
    (hf : ∀ v v', f 0 v = f 0 v' → v = v') (P : ProbDist (Fin 1 × Fin k)) :
    let Q := P.map (fun uv => f uv.1 uv.2)
    dualFuncG bssc₂ (1 / 2) (fun _ => 0) (P.map (fun uv => (uv.1, uv.2, f uv.1 uv.2))) =
      dualFuncG bssc₂ (1 / 2) (fun _ => 0) (Q.map (fun x => ((0 : Fin 1), x, x))) := by
  intro Q
  let A := P.map (fun uv => (uv.1, uv.2, f uv.1 uv.2))
  have hA : A.map (fun t => (t.1, f 0 t.2.1, t.2.2)) = Q.map (fun x => ((0 : Fin 1), x, x)) := by
    simp only [A, Q, Bridge.map_comp_eq]
    congr 1
    funext uv
    have hu : uv.1 = 0 := Subsingleton.elim _ _
    simp [hu]
  rw [← hA]
  exact (dualFuncG_half_map_column_injective bssc₂ A hf).symm

/-- Swapping the two channel-use coordinates preserves the two-letter dual objective. -/
theorem bssc_dual₂_swap_coordinates {U V : Type*} [Fintype U] [Fintype V]
    (P : ProbDist (U × V × BoolVec 2)) :
    dualFuncG bssc₂ (1 / 2) (fun _ => 0) (P.map (fun t => (t.1, t.2.1, bsscSwapWord t.2.2))) =
      dualFuncG bssc₂ (1 / 2) (fun _ => 0) P :=
  dualFuncG_zero_channel_relabel bssc₂ bssc₂ _ bsscSwapWord bsscSwapWord bsscSwapWord
    (Equiv.refl U) (Equiv.refl V) bssc_swap_word_trans P

/-- Skew symmetry swaps the auxiliary alphabets and complements the input word. -/
theorem bssc_dual₂_swap_auxiliaries {U V : Type*} [Fintype U] [Fintype V]
    (P : ProbDist (U × V × BoolVec 2)) :
    dualFuncG bssc₂ (1 / 2) (fun _ => 0) (P.map (fun t => (t.2.1, t.1, bsscFlipWord t.2.2))) =
      dualFuncG bssc₂ (1 / 2) (fun _ => 0) P := by
  let swapped := P.map (fun t => (t.2.1, t.1, t.2.2))
  have h := dualFuncG_swap bssc₂ (1 / 2) (fun _ => 0) P
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring] at h
  have hT (x y z : BoolVec 2) :
      bssc₂.trans (bsscFlipWord x) (bsscFlipWord y, bsscFlipWord z) = (bcSwap bssc₂).trans x (y, z) :=
    bssc_flip_and_swap_word_trans x z y
  have hRelabel := dualFuncG_zero_channel_relabel (bcSwap bssc₂) bssc₂ (1 / 2) bsscFlipWord bsscFlipWord
    bsscFlipWord (Equiv.refl V) (Equiv.refl U) hT swapped
  rw [← h, ← hRelabel]
  rw [show swapped = P.map (fun t => (t.2.1, t.1, t.2.2)) by rfl, Bridge.map_comp_eq]
  rfl

private noncomputable def bsscEncodedTable {U V : Type*} [Fintype U] [Fintype V]
    (f : U → V → BoolVec 2) (P : ProbDist (U × V)) : ProbDist (U × V × BoolVec 2) :=
  P.map fun t => (t.1, t.2, f t.1 t.2)

/-- Row and column permutations preserve the chart value after permuting the weights. -/
theorem bssc_dual₂_chart_relabel {U V U' V' : Type*}
    [Fintype U] [Fintype V] [Fintype U'] [Fintype V'] (f : U → V → BoolVec 2)
    (P : ProbDist (U × V)) (eU : U ≃ U') (eV : V ≃ V') :
    dualFuncG bssc₂ (1 / 2) (fun _ => 0)
        (bsscEncodedTable (fun u v => f (eU.symm u) (eV.symm v)) (P.map (eU.prodCongr eV))) =
      dualFuncG bssc₂ (1 / 2) (fun _ => 0) (bsscEncodedTable f P) := by
  have hLaw : bsscEncodedTable (fun u v => f (eU.symm u) (eV.symm v)) (P.map (eU.prodCongr eV)) =
      (bsscEncodedTable f P).map (eU.prodCongr (eV.prodCongr (Equiv.refl (BoolVec 2)))) := by
    simp only [bsscEncodedTable, Bridge.map_comp_eq]
    congr 1
    funext uv
    change (eU uv.1, eV uv.2, f (eU.symm (eU uv.1)) (eV.symm (eV uv.2))) =
      (eU uv.1, eV uv.2, f uv.1 uv.2)
    simp
  rw [hLaw]
  exact dualFuncG_zero_channel_relabel bssc₂ bssc₂ _ (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
    eU eV (fun _ _ _ => rfl) (bsscEncodedTable f P)

/-- The coordinate-swap orbit of a chart has the same objective at the same weights. -/
theorem bssc_dual₂_chart_swap_coordinates {U V : Type*} [Fintype U] [Fintype V] (f : U → V → BoolVec 2)
    (P : ProbDist (U × V)) :
    dualFuncG bssc₂ (1 / 2) (fun _ => 0) (bsscEncodedTable (fun u v => bsscSwapWord (f u v)) P) =
     dualFuncG bssc₂ (1 / 2) (fun _ => 0) (bsscEncodedTable f P) := by
  simpa only [bsscEncodedTable, Bridge.map_comp_eq, Function.comp_def] using
    bssc_dual₂_swap_coordinates (bsscEncodedTable f P)

/-- The transpose with complemented words preserves chart values after transposing the weights. -/
theorem bssc_dual₂_chart_skew_transpose {U V : Type*} [Fintype U] [Fintype V] (f : U → V → BoolVec 2)
    (P : ProbDist (U × V)) :
    dualFuncG bssc₂ (1 / 2) (fun _ => 0)
        (bsscEncodedTable (fun v u => bsscFlipWord (f u v)) (P.map Prod.swap)) =
      dualFuncG bssc₂ (1 / 2) (fun _ => 0) (bsscEncodedTable f P) := by
  simpa only [bsscEncodedTable, Bridge.map_comp_eq, Function.comp_def, Prod.swap] using
    bssc_dual₂_swap_auxiliaries (bsscEncodedTable f P)
private noncomputable def bsscDual₂Value {U V : Type*} [Fintype U] [Fintype V]
    (f : U → V → BoolVec 2) (P : ProbDist (U × V)) : ℝ :=
  dualFuncG bssc₂ (1 / 2) (fun _ => 0) (bsscEncodedTable f P)

private noncomputable def bsscDual₂Constant (P : ProbDist (BoolVec 2)) : ℝ :=
  dualFuncG bssc₂ (1 / 2) (fun _ => 0) (P.map (fun x => ((0 : Fin 1), x, x)))

private lemma bssc_dual₂_any_auxiliary_le {U V : Type*} [Fintype U] [Fintype V]
    (P : ProbDist (U × V × BoolVec 2)) :
    dualFuncG bssc₂ (1 / 2) (fun _ => 0) P ≤ bsscDual₂ := by
  let eU := Fintype.equivFin U
  let eV := Fintype.equivFin V
  rw [← dualFuncG_zero_channel_relabel bssc₂ bssc₂ _ (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
    eU eV (fun _ _ _ => rfl) P]
  exact le_csSup (dualFuncB_bddAbove bssc₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (fun _ => 0))
    ⟨_, _, _, rfl⟩

/-- The set of dual values represented by the constant-auxiliary and nonduplicate two-by-two
and two-by-three charts before the exact finite orbit count. -/
def bsscDual₂DeterministicValues : Set ℝ := {r |
    (∃ P : ProbDist (BoolVec 2), r = bsscDual₂Constant P) ∨
    (∃ (f : Fin 2 → Fin 2 → BoolVec 2) (P : ProbDist (Fin 2 × Fin 2)),
      (∀ u₁ u₂, (∀ v, f u₁ v = f u₂ v) → u₁ = u₂) ∧
      (∀ v₁ v₂, (∀ u, f u v₁ = f u v₂) → v₁ = v₂) ∧ r = bsscDual₂Value f P) ∨
    (∃ (f : Fin 2 → Fin 3 → BoolVec 2) (P : ProbDist (Fin 2 × Fin 3)),
      (∀ u₁ u₂, (∀ v, f u₁ v = f u₂ v) → u₁ = u₂) ∧
      (∀ v₁ v₂, (∀ u, f u v₁ = f u v₂) → v₁ = v₂) ∧ r = bsscDual₂Value f P)}

/-- The one-point BSSC dual maximum is attained by one of the chart shapes counted in Task 5. -/
theorem bssc_dual₂_deterministicValues_isGreatest (hAGN : AnantharamGohariNair19Thm3 bssc₂) :
    IsGreatest bsscDual₂DeterministicValues bsscDual₂ := by
  refine ⟨?_, ?_⟩
  · obtain ⟨kU, kV, f, P, hShape, hRow, hCol, hOpt⟩ := bssc_dual₂_supportedChart hAGN
    change bsscDual₂ = bsscDual₂Value f P at hOpt
    rcases hShape with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
    · have hf (v v') (h : f 0 v = f 0 v') : v = v' := hCol v v' fun u => by
        have hu : u = 0 := Subsingleton.elim _ _
        simpa only [hu] using h
      left
      refine ⟨P.map (fun uv => f uv.1 uv.2), hOpt.trans ?_⟩
      exact bssc_dual₂_oneRow_eq_branch f hf P
    · have hf (u u') (h : bsscFlipWord (f u 0) = bsscFlipWord (f u' 0)) : u = u' := hRow u u' fun v => by
        have hv : v = 0 := Subsingleton.elim _ _
        simpa only [hv] using bsscFlipWord.injective h
      left
      refine ⟨(P.map Prod.swap).map (fun t => bsscFlipWord (f t.2 t.1)), hOpt.trans ?_⟩
      exact (bssc_dual₂_chart_skew_transpose f P).symm.trans
        (bssc_dual₂_oneRow_eq_branch (fun v u => bsscFlipWord (f u v)) hf (P.map Prod.swap))
    · exact Or.inr (Or.inl ⟨f, P, hRow, hCol, hOpt⟩)
    · exact Or.inr (Or.inr ⟨f, P, hRow, hCol, hOpt⟩)
    · refine Or.inr (Or.inr ⟨(fun v u => bsscFlipWord (f u v)), P.map Prod.swap, ?_, ?_, ?_⟩)
      · intro v v' h
        exact hCol v v' (fun u => bsscFlipWord.injective (h u))
      · intro u u' h
        exact hRow u u' (fun v => bsscFlipWord.injective (h v))
      · exact hOpt.trans (bssc_dual₂_chart_skew_transpose f P).symm
  · rintro _ (⟨P, rfl⟩ | ⟨f, P, _, _, rfl⟩ | ⟨f, P, _, _, rfl⟩)
    · exact bssc_dual₂_any_auxiliary_le _
    · exact bssc_dual₂_any_auxiliary_le _
    · exact bssc_dual₂_any_auxiliary_le _
/-- The operations used in Task 5 to canonicalize two-by-two deterministic charts. -/
inductive BsscChart22Step : (Fin 2 → Fin 2 → BoolVec 2) → (Fin 2 → Fin 2 → BoolVec 2) → Prop
  | relabel (f : Fin 2 → Fin 2 → BoolVec 2) (r c : Fin 2 ≃ Fin 2) :
      BsscChart22Step f (fun u v => f (r.symm u) (c.symm v))
  | coordSwap (f : Fin 2 → Fin 2 → BoolVec 2) :
      BsscChart22Step f (fun u v => bsscSwapWord (f u v))
  | skewTranspose (f : Fin 2 → Fin 2 → BoolVec 2) :
      BsscChart22Step f (fun u v => bsscFlipWord (f v u))

/-- The operations used in Task 5 to canonicalize two-by-three deterministic charts. -/
inductive BsscChart23Step : (Fin 2 → Fin 3 → BoolVec 2) → (Fin 2 → Fin 3 → BoolVec 2) → Prop
  | relabel (f : Fin 2 → Fin 3 → BoolVec 2) (r : Fin 2 ≃ Fin 2) (c : Fin 3 ≃ Fin 3) :
      BsscChart23Step f (fun u v => f (r.symm u) (c.symm v))
  | coordSwap (f : Fin 2 → Fin 3 → BoolVec 2) :
      BsscChart23Step f (fun u v => bsscSwapWord (f u v))

/-- The exact finite enumeration input of Task 5. Its representatives cover precisely the
nonduplicate chart shapes after the analytic cardinality and skew reductions. -/
structure BsscCanonicalCharts where
  rep22 : Fin 20 → Fin 2 → Fin 2 → BoolVec 2
  rep23 : Fin 158 → Fin 2 → Fin 3 → BoolVec 2
  rep22_injective : Function.Injective rep22
  rep23_injective : Function.Injective rep23
  cover22 : ∀ f : Fin 2 → Fin 2 → BoolVec 2,
    (∀ u₁ u₂, (∀ v, f u₁ v = f u₂ v) → u₁ = u₂) →
    (∀ v₁ v₂, (∀ u, f u v₁ = f u v₂) → v₁ = v₂) →
    ∃ i, Relation.ReflTransGen BsscChart22Step f (rep22 i)
  cover23 : ∀ f : Fin 2 → Fin 3 → BoolVec 2,
    (∀ u₁ u₂, (∀ v, f u₁ v = f u₂ v) → u₁ = u₂) →
    (∀ v₁ v₂, (∀ u, f u v₁ = f u v₂) → v₁ = v₂) →
    ∃ i, Relation.ReflTransGen BsscChart23Step f (rep23 i)

private lemma bssc_chart22_orbit_values {f g : Fin 2 → Fin 2 → BoolVec 2}
    (h : Relation.ReflTransGen BsscChart22Step f g) (P : ProbDist (Fin 2 × Fin 2)) :
    ∃ Q : ProbDist (Fin 2 × Fin 2), bsscDual₂Value g Q = bsscDual₂Value f P := by
  induction h with
  | refl => exact ⟨P, rfl⟩
  | @tail g₁ g₂ _ step ih =>
    obtain ⟨Q, hQ⟩ := ih
    cases step with
    | relabel r c =>
      exact ⟨Q.map (r.prodCongr c), (bssc_dual₂_chart_relabel g₁ Q r c).trans hQ⟩
    | coordSwap => exact ⟨Q, (bssc_dual₂_chart_swap_coordinates g₁ Q).trans hQ⟩
    | skewTranspose => exact ⟨Q.map Prod.swap, (bssc_dual₂_chart_skew_transpose g₁ Q).trans hQ⟩

private lemma bssc_chart23_orbit_values {f g : Fin 2 → Fin 3 → BoolVec 2}
    (h : Relation.ReflTransGen BsscChart23Step f g) (P : ProbDist (Fin 2 × Fin 3)) :
    ∃ Q : ProbDist (Fin 2 × Fin 3), bsscDual₂Value g Q = bsscDual₂Value f P := by
  induction h with
  | refl => exact ⟨P, rfl⟩
  | @tail g₁ g₂ _ step ih =>
    obtain ⟨Q, hQ⟩ := ih
    cases step with
    | relabel r c =>
      exact ⟨Q.map (r.prodCongr c), (bssc_dual₂_chart_relabel g₁ Q r c).trans hQ⟩
    | coordSwap => exact ⟨Q, (bssc_dual₂_chart_swap_coordinates g₁ Q).trans hQ⟩

/-- The one branch, twenty two-by-two charts, and 158 two-by-three charts of Task 5
attain exactly the BSSC one-point two-letter dual value. -/
theorem bssc_dual₂_canonical_chart_maximum (hAGN : AnantharamGohariNair19Thm3 bssc₂)
    (charts : BsscCanonicalCharts) :
    IsGreatest {r |
      (∃ P : ProbDist (BoolVec 2), r = bsscDual₂Constant P) ∨
      (∃ (i : Fin 20) (P : ProbDist (Fin 2 × Fin 2)), r = bsscDual₂Value (charts.rep22 i) P) ∨
      (∃ (i : Fin 158) (P : ProbDist (Fin 2 × Fin 3)), r = bsscDual₂Value (charts.rep23 i) P)} bsscDual₂ := by
  refine ⟨?_, ?_⟩
  · have h := (bssc_dual₂_deterministicValues_isGreatest hAGN).1
    rcases h with ⟨P, hP⟩ | ⟨f, P, hRow, hCol, hP⟩ | ⟨f, P, hRow, hCol, hP⟩
    · exact Or.inl ⟨P, hP⟩
    · obtain ⟨i, hi⟩ := charts.cover22 f hRow hCol
      obtain ⟨Q, hQ⟩ := bssc_chart22_orbit_values hi P
      exact Or.inr (Or.inl ⟨i, Q, hP.trans hQ.symm⟩)
    · obtain ⟨i, hi⟩ := charts.cover23 f hRow hCol
      obtain ⟨Q, hQ⟩ := bssc_chart23_orbit_values hi P
      exact Or.inr (Or.inr ⟨i, Q, hP.trans hQ.symm⟩)
  · rintro _ (⟨P, rfl⟩ | ⟨i, P, rfl⟩ | ⟨i, P, rfl⟩)
    · exact bssc_dual₂_any_auxiliary_le _
    · exact bssc_dual₂_any_auxiliary_le _
    · exact bssc_dual₂_any_auxiliary_le _

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate


run_cmd do
  for result in [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_dual₂_supportedChart,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_dual₂_oneRow_eq_branch,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_dual₂_chart_relabel,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_dual₂_chart_swap_coordinates,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_dual₂_chart_skew_transpose,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_dual₂_canonical_chart_maximum] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
