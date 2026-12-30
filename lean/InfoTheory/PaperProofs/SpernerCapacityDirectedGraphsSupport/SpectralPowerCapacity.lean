import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.UniversalBarrier

/-! Power regularization preserves each of the printed lower-bound hypotheses in Theorem 7.
Taking products of codebooks over a fixed blocklength gives the capacity comparison without
using a limit of maximum code sizes. -/

noncomputable section

open scoped Classical

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

open InfoTheory InfoTheory.Known

private theorem spernerCapacity_coNormalPow_lower {V : Type} [Fintype V]
    (D : DiGraph V) {k : ℕ} (hk : 0 < k) :
    spernerCapacity D ≤ spernerCapacity (coNormalPow D k) / (k : ℝ) := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  unfold spernerCapacity
  apply Real.sSup_le
  · rintro r ⟨ℓ, C, hℓ, hCne, hC, rfl⟩
    let word (x : Fin k → C) (j : Fin ℓ) (i : Fin k) : V := (x i).val j
    have hword : Function.Injective word := by
      intro x y h
      funext i
      apply Subtype.ext
      exact funext fun j => congrFun (congrFun h j) i
    let P := Finset.univ.image word
    have hsize : P.card = C.card ^ k := by
      simp [P, Finset.card_image_of_injective _ hword]
    have hPne : P.Nonempty := Finset.card_pos.mp (by
      rw [hsize]
      exact Nat.pow_pos hCne.card_pos)
    have hP : IsSpernerCode (coNormalPow D k) ℓ P := by
      intro x hx y hy hxy
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy
      have hblock : ∃ i, a i ≠ b i := by
        by_contra! h
        exact hxy (congrArg word (funext h))
      obtain ⟨i, hi⟩ := hblock
      obtain ⟨j, hj⟩ := hC _ (a i).property _ (b i).property (fun h => hi (Subtype.ext h))
      exact ⟨j, i, hj⟩
    have hpacking : log2 (P.card : ℝ) / (ℓ : ℝ) ≤ spernerCapacity (coNormalPow D k) :=
      le_csSup (spernerCapacity_set_bddAbove _) ⟨ℓ, P, hℓ, hPne, hP, rfl⟩
    change _ ≤ spernerCapacity (coNormalPow D k) / (k : ℝ)
    calc
      log2 (C.card : ℝ) / (ℓ : ℝ) = (log2 (P.card : ℝ) / (ℓ : ℝ)) / (k : ℝ) := by
        have hℓR : 0 < (ℓ : ℝ) := by exact_mod_cast hℓ
        simp only [hsize, Nat.cast_pow, log2, Real.log_pow]
        field_simp [hkR.ne', hℓR.ne', (Real.log_pos one_lt_two).ne']
      _ ≤ _ := div_le_div_of_nonneg_right hpacking hkR.le
  · change 0 ≤ spernerCapacity (coNormalPow D k) / (k : ℝ)
    refine div_nonneg ?_ hkR.le
    apply Real.sSup_nonneg
    rintro r ⟨ℓ, C, _, hCne, _, rfl⟩
    have hsize : (1 : ℝ) ≤ C.card := by exact_mod_cast hCne.card_pos
    exact div_nonneg (div_nonneg (Real.log_nonneg hsize) (Real.log_pos one_lt_two).le) (by positivity)

/-- A functional that dominates exponential Sperner capacity still does so after
power regularization. This includes the empty digraph in the supremum convention. -/
theorem powerReg_dominates_capacity (Φ : IsoSubmultDiGraphBound)
    (hΦ : ∀ {V : Type} [Fintype V] (D : DiGraph V), expSpernerCapacity D ≤ Φ.val D)
    {V : Type} [Fintype V] (D : DiGraph V) : expSpernerCapacity D ≤ powerReg Φ D := by
  unfold powerReg
  have hne : {r : ℝ | ∃ k : ℕ, 1 ≤ k ∧
      r = Φ.val (coNormalPow D k) ^ ((1 : ℝ) / (k : ℝ))}.Nonempty := ⟨_, 1, le_rfl, rfl⟩
  apply le_csInf hne
  rintro r ⟨k, hk, rfl⟩
  have hk' : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
  calc
    expSpernerCapacity D ≤ (expSpernerCapacity (coNormalPow D k)) ^ ((1 : ℝ) / (k : ℝ)) := by
      unfold expSpernerCapacity
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_one_div]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (spernerCapacity_coNormalPow_lower D hk)
    _ ≤ _ := Real.rpow_le_rpow (by unfold expSpernerCapacity; positivity) (hΦ _) hk'

/-- Power regularization preserves the other lower-bound hypothesis, monotonicity under
induced subdigraphs. Its values on complete bidirected digraphs are bounded below by their
orders by `powerRegToSubmultTournamentBound`. -/
theorem powerReg_induced_mono (Φ : IsoSubmultDiGraphBound)
    (hΦ : ∀ {V W : Type} [Fintype V] [Fintype W] (D : DiGraph V) (E : DiGraph W) (f : V → W),
      Function.Injective f → (∀ u v, D.edge u v ↔ E.edge (f u) (f v)) → Φ.val D ≤ Φ.val E)
    {V W : Type} [Fintype V] [Fintype W] (D : DiGraph V) (E : DiGraph W) (f : V → W)
    (hf : Function.Injective f) (hArc : ∀ u v, D.edge u v ↔ E.edge (f u) (f v)) :
    powerReg Φ D ≤ powerReg Φ E := by
  unfold powerReg
  have hne : {r : ℝ | ∃ k : ℕ, 1 ≤ k ∧
      r = Φ.val (coNormalPow E k) ^ ((1 : ℝ) / (k : ℝ))}.Nonempty := ⟨_, 1, le_rfl, rfl⟩
  have hbounded : BddBelow {r : ℝ | ∃ k : ℕ, 1 ≤ k ∧
      r = Φ.val (coNormalPow D k) ^ ((1 : ℝ) / (k : ℝ))} := by
    refine ⟨0, ?_⟩
    rintro r ⟨k, _, rfl⟩
    exact Real.rpow_nonneg (Φ.nonneg _) _
  apply le_csInf hne
  rintro r ⟨k, hk, rfl⟩
  refine (csInf_le hbounded ⟨k, hk, rfl⟩).trans ?_
  have hMap : Φ.val (coNormalPow D k) ≤ Φ.val (coNormalPow E k) := by
    apply hΦ _ _ (fun w i => f (w i)) (fun x y h => funext fun i => hf (congrFun h i))
    intro x y
    exact exists_congr fun i => hArc (x i) (y i)
  exact Real.rpow_le_rpow (Φ.nonneg _) hMap (by positivity)

/-- The alternative lower-bound hypotheses for the functional in Theorem 7(2). -/
def SpectralBarrierLowerBound (value : ∀ {V : Type} [Fintype V], DiGraph V → ℝ) : Prop :=
  (∀ {V : Type} [Fintype V] (D : DiGraph V), expSpernerCapacity D ≤ value D) ∨
    ((∀ m : ℕ, (m : ℝ) ≤ value (completeBidirected m)) ∧
      ∀ {V W : Type} [Fintype V] [Fintype W] (D : DiGraph V) (E : DiGraph W) (f : V → W),
        Function.Injective f → (∀ u v, D.edge u v ↔ E.edge (f u) (f v)) → value D ≤ value E)

/-- The printed lower-bound conditions, global submultiplicativity, and isomorphism
invariance give the inputs used by power regularization. -/
def IsoSubmultDiGraphBound.ofManuscript
    (value : ∀ {V : Type} [Fintype V], DiGraph V → ℝ)
    (hNonneg : ∀ {V : Type} [Fintype V] (D : DiGraph V), 0 ≤ value D)
    (hLower : SpectralBarrierLowerBound value)
    (hIso : ∀ {V W : Type} [Fintype V] [Fintype W] (D : DiGraph V) (E : DiGraph W) (e : V ≃ W),
      IsDiGraphIso D E e → value D = value E)
    (hSub : ∀ {V W : Type} [Fintype V] [Fintype W] (D : DiGraph V) (E : DiGraph W),
      value (coNormalProd D E) ≤ value D * value E) : IsoSubmultDiGraphBound where
  val := value
  nonneg := hNonneg
  clique_ge := (SubmultTournamentBound.ofManuscript (n := 1) value hNonneg hLower
    (fun D E _ _ => hSub D E)).clique_ge
  iso_mono := fun D E e h => (hIso D E e h).le
  submult := hSub

/-- Power regularization satisfies the same lower-bound alternatives as its input. -/
theorem powerReg_preserves_lower_bound (Φ : IsoSubmultDiGraphBound)
    (hΦ : SpectralBarrierLowerBound (fun D => Φ.val D)) :
    SpectralBarrierLowerBound (fun D => powerReg Φ D) := by
  rcases hΦ with h | ⟨_, hInduced⟩
  · exact Or.inl (powerReg_dominates_capacity Φ h)
  · refine Or.inr ⟨?_, powerReg_induced_mono Φ hInduced⟩
    intro m
    exact (powerRegToSubmultTournamentBound Φ 1).clique_ge (completeBidirected m)
      id Function.injective_id (fun _ _ h => h)

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
