import InfoTheory.Bridge.Coding
import InfoTheory.Bridge.CoverThomas
import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.SingleEditCompat

/-!
# Window Marginal Deficit, Pinsker Transfer, and Gibbs Temperature Transfer

Shared information-theoretic transfer tools used in both Theorem 2 (Appendix A)
and Theorem 3 (Appendix B):
* `windowMarginal` and `windowDeficit`: marginal law and KL deficit `m - H(P_{X_{[s, s+m)}})`
  on a contiguous `m`-bit window.
* `sum_windowDeficit_le`: residue-class subadditivity bound
  `∑ s ∈ S, windowDeficit P s ≤ m * (N - H(P))`.
* `expectation_sub_le_tv`: `E_P[f] ≤ E_Q[f] + B * d_TV(P, Q)` for `0 ≤ f ≤ B`.
* `sum_tvDistance_le_sqrt`: Pinsker + Cauchy–Schwarz sum bound on window TV distances.
* `prob_event_le_of_kl`: variational Donsker–Varadhan event-probability bound
  `t * P(E) ≤ D_2(P ‖ Q) + log₂(1 + q₀ * 2^t)`.
* `gibbs_log2_transfer`: Gibbs-tilting transfer
  `E_P[log₂ M] ≤ D_2(P ‖ Q) / β + log₂(E_Q[M^β]) / β`.
-/

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.InsertionDeletionJensenViolations

open InfoTheory InfoTheory.Bridge

private lemma probDist_ext' {α : Type*} [Fintype α] {P Q : ProbDist α}
    (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P; cases Q; congr; funext a; exact h a

/-! ### Window marginal and entropy deficit -/

/-- Extract the contiguous `m`-bit window starting at `s` from `x : Fin N → Bool`. -/
def windowSlice {N m : ℕ} (s : ℕ) (hs : s + m ≤ N) (x : Fin N → Bool) : Fin m → Bool :=
  fun i => x ⟨s + i.1, by omega⟩

/-- Marginal distribution of the `m`-bit window `[s, s + m)` under `P : ProbDist (Fin N → Bool)`. -/
noncomputable def windowMarginal {N m : ℕ} (P : ProbDist (Fin N → Bool))
    (s : ℕ) (hs : s + m ≤ N) : ProbDist (Fin m → Bool) :=
  P.map (windowSlice s hs)

/-- Entropy deficit `m - H_P(X_{[s, s+m)})` of an `m`-bit window. -/
noncomputable def windowDeficit {N m : ℕ} (P : ProbDist (Fin N → Bool))
    (s : ℕ) (hs : s + m ≤ N) : ℝ :=
  (m : ℝ) - shannonEntropy (windowMarginal P s hs)

lemma klDivergence_uniform_fin_bool {m : ℕ} (P : ProbDist (Fin m → Bool)) :
    klDivergence P ProbDist.uniform = (m : ℝ) - shannonEntropy P := by
  rw [klDivergence_uniform]
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  have hlog : log2 (((2 : ℕ) ^ m : ℕ) : ℝ) = (m : ℝ) := by
    push_cast
    rw [log2, Real.log_pow]
    have h2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
    field_simp
  rw [hlog]

lemma windowDeficit_eq_kl {N m : ℕ} (P : ProbDist (Fin N → Bool))
    (s : ℕ) (hs : s + m ≤ N) :
    windowDeficit P s hs = klDivergence (windowMarginal P s hs) ProbDist.uniform :=
  (klDivergence_uniform_fin_bool (windowMarginal P s hs)).symm

lemma windowDeficit_nonneg {N m : ℕ} (P : ProbDist (Fin N → Bool))
    (s : ℕ) (hs : s + m ≤ N) :
    0 ≤ windowDeficit P s hs := by
  rw [windowDeficit_eq_kl]
  exact klDivergence_nonneg _ _ (absCont_uniform _)

/-! ### Subadditivity on disjoint blocks and residue-class sum bound -/

/-- For any distribution `P` on `α × β`, `H(P) ≤ H(P.fst) + H(P.snd)`. -/
lemma shannonEntropy_le_fst_add_snd {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist (α × β)) :
    shannonEntropy P ≤ shannonEntropy P.fst + shannonEntropy P.snd := by
  have h := mutualInfo_nonneg P
  unfold mutualInfo at h
  linarith

/-- For a subset `A : Finset (Fin N)` of coordinates, define the marginal on `A → Bool`. -/
noncomputable def restrictDist {N : ℕ} (P : ProbDist (Fin N → Bool)) (A : Finset (Fin N)) :
    ProbDist (A → Bool) :=
  P.map (fun x i => x i.1)

lemma shannonEntropy_restrictDist_le_card {N : ℕ} (P : ProbDist (Fin N → Bool))
    (A : Finset (Fin N)) :
    shannonEntropy (restrictDist P A) ≤ (A.card : ℝ) := by
  have h := klDivergence_nonneg (restrictDist P A) ProbDist.uniform (absCont_uniform _)
  rw [klDivergence_uniform] at h
  simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_bool] at h
  have hlog : log2 (((2 : ℕ) ^ A.card : ℕ) : ℝ) = (A.card : ℝ) := by
    push_cast
    rw [log2, Real.log_pow]
    have h2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
    field_simp
  rw [hlog] at h
  linarith

private lemma probDist_map_comp {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (R : ProbDist α) (f : α → β) (g : β → γ) : (R.map f).map g = R.map (g ∘ f) := by
  refine probDist_ext' fun c => ?_; unfold ProbDist.map; dsimp only
  have : ∀ b, (if g b = c then ∑ a, if f a = b then R.pmf a else 0 else 0) =
      ∑ a, if g b = c ∧ f a = b then R.pmf a else 0 := by
    intro b; split_ifs with hb
    · refine Finset.sum_congr rfl fun a _ => ?_; simp [hb]
    · symm; refine Finset.sum_eq_zero fun a _ => ?_; simp [hb]
  simp_rw [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro h'; exact absurd (Finset.mem_univ _) h'

private lemma shannonEntropy_map_equiv' {α β : Type*} [Fintype α] [Fintype β]
    (R : ProbDist α) (e : α ≃ β) : shannonEntropy (R.map e) = shannonEntropy R := by
  unfold shannonEntropy ProbDist.map
  dsimp only
  have hpmf : ∀ b : β, (∑ a : α, if e a = b then R.pmf a else 0) = R.pmf (e.symm b) := by
    intro b
    rw [Finset.sum_eq_single (e.symm b)]
    · simp
    · intro a _ ha
      simp only [ite_eq_right_iff]
      intro h; exact absurd (e.injective (h.trans (e.apply_symm_apply b).symm)) ha
    · intro h; exact absurd (Finset.mem_univ _) h
  calc ∑ b : β, negPLogP (∑ a : α, if e a = b then R.pmf a else 0)
      = ∑ b : β, negPLogP (R.pmf (e.symm b)) := Finset.sum_congr rfl fun b _ => congrArg negPLogP (hpmf b)
    _ = ∑ a : α, negPLogP (R.pmf a) := Fintype.sum_equiv e.symm _ _ (fun _ => rfl)

lemma shannonEntropy_restrictDist_union_le {N : ℕ} (P : ProbDist (Fin N → Bool))
    (A B : Finset (Fin N)) (hdisj : Disjoint A B) :
    shannonEntropy (restrictDist P (A ∪ B)) ≤
      shannonEntropy (restrictDist P A) + shannonEntropy (restrictDist P B) := by
  let e : ((A ∪ B : Finset (Fin N)) → Bool) ≃ (A → Bool) × (B → Bool) :=
    { toFun := fun f => (fun i => f ⟨i.1, Finset.mem_union_left B i.2⟩,
                         fun j => f ⟨j.1, Finset.mem_union_right A j.2⟩)
      invFun := fun p k =>
        if hk : k.1 ∈ A then p.1 ⟨k.1, hk⟩
        else p.2 ⟨k.1, (Finset.mem_union.mp k.2).resolve_left hk⟩
      left_inv := fun f => by
        ext ⟨k, hk⟩
        by_cases hA : k ∈ A <;> simp [hA]
      right_inv := fun ⟨fA, fB⟩ => by
        apply Prod.ext
        · ext ⟨k, hk⟩; simp [hk]
        · ext ⟨k, hk⟩
          have hkA : k ∉ A := Finset.disjoint_right.mp hdisj hk
          simp [hkA] }
  let Q : ProbDist ((A → Bool) × (B → Bool)) := (restrictDist P (A ∪ B)).map e
  have hQ_ent : shannonEntropy Q = shannonEntropy (restrictDist P (A ∪ B)) :=
    shannonEntropy_map_equiv' (restrictDist P (A ∪ B)) e
  have hfst : Q.fst = restrictDist P A := by
    have h1 : Q.fst = Q.map Prod.fst := by
      refine probDist_ext' fun a => ?_; unfold ProbDist.fst ProbDist.map; dsimp only
      rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
      · simp
      · intro a' _ ha'; refine Finset.sum_eq_zero fun b _ => ?_; simp [ha']
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1]
    dsimp only [Q, restrictDist]
    rw [probDist_map_comp, probDist_map_comp]
    rfl
  have hsnd : Q.snd = restrictDist P B := by
    have h1 : Q.snd = Q.map Prod.snd := by
      refine probDist_ext' fun b => ?_; unfold ProbDist.snd ProbDist.map; dsimp only
      rw [Fintype.sum_prod_type_right, Finset.sum_eq_single b]
      · simp
      · intro b' _ hb'; refine Finset.sum_eq_zero fun a _ => ?_; simp [hb']
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1]
    dsimp only [Q, restrictDist]
    rw [probDist_map_comp, probDist_map_comp]
    rfl
  have hsub := shannonEntropy_le_fst_add_snd Q
  rw [hQ_ent, hfst, hsnd] at hsub
  exact hsub

lemma shannonEntropy_restrictDist_univ {N : ℕ} (P : ProbDist (Fin N → Bool)) :
    shannonEntropy (restrictDist P Finset.univ) = shannonEntropy P := by
  let U : Finset (Fin N) := Finset.univ
  let e : (Fin N → Bool) ≃ (U → Bool) :=
    { toFun := fun x i => x i.1
      invFun := fun f i => f ⟨i, Finset.mem_univ i⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact shannonEntropy_map_equiv' P e

/-- Window index finset `[s, s + m)` in `Fin N`. -/
def windowFinset {N : ℕ} (m s : ℕ) (hs : s + m ≤ N) : Finset (Fin N) :=
  Finset.univ.image (fun i : Fin m => (⟨s + i.1, by omega⟩ : Fin N))

lemma windowFinset_card {N : ℕ} (m s : ℕ) (hs : s + m ≤ N) :
    (windowFinset m s hs).card = m := by
  unfold windowFinset
  rw [Finset.card_image_of_injective]
  · simp
  · intro i j h
    ext
    have := congrArg Fin.val h
    dsimp only at this
    omega

lemma shannonEntropy_windowMarginal_eq_restrict {N m : ℕ} (P : ProbDist (Fin N → Bool))
    (s : ℕ) (hs : s + m ≤ N) :
    shannonEntropy (windowMarginal P s hs) = shannonEntropy (restrictDist P (windowFinset m s hs)) := by
  let Wf : Finset (Fin N) := windowFinset m s hs
  let e : (Fin m → Bool) ≃ (Wf → Bool) :=
    { toFun := fun w k => w ⟨k.1.1 - s, by
        have hk := k.2
        simp only [Wf, windowFinset, Finset.mem_image, Finset.mem_univ, true_and] at hk
        obtain ⟨i, hi⟩ := hk
        have : k.1.1 = s + i.1 := (congrArg Fin.val hi).symm
        have := i.isLt
        omega⟩
      invFun := fun f i => f ⟨⟨s + i.1, by omega⟩, by
        simp only [Wf, windowFinset]
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
      left_inv := fun w => by
        funext i; dsimp only; congr 1; exact Fin.ext (by dsimp; omega)
      right_inv := fun f => by
        funext ⟨k, hk⟩
        dsimp only
        have hk' := hk
        simp only [Wf, windowFinset, Finset.mem_image, Finset.mem_univ, true_and] at hk'
        obtain ⟨i, hi⟩ := hk'
        have hval : k.1 = s + i.1 := (congrArg Fin.val hi).symm
        congr 1; exact Subtype.ext (Fin.ext (by dsimp; omega)) }
  have hmap : restrictDist P (windowFinset m s hs) = (windowMarginal P s hs).map e := by
    unfold windowMarginal restrictDist
    rw [probDist_map_comp]
    congr 1
    funext x
    funext ⟨k, hk⟩
    dsimp only [Function.comp, e, windowSlice]
    have hk' := hk
    simp only [Wf, windowFinset, Finset.mem_image, Finset.mem_univ, true_and] at hk'
    obtain ⟨i, hi⟩ := hk'
    have hval : k.1 = s + i.1 := (congrArg Fin.val hi).symm
    congr 1; exact Fin.ext (by dsimp; omega)
  rw [hmap, shannonEntropy_map_equiv']

/-- Subadditivity of `windowDeficit` on any pairwise-disjoint family of `m`-bit windows. -/
lemma sum_windowDeficit_disjoint_le {N m : ℕ} (P : ProbDist (Fin N → Bool))
    (S : Finset ℕ) (hS : ∀ s ∈ S, s + m ≤ N)
    (hdisj : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → s₁ + m ≤ s₂ ∨ s₂ + m ≤ s₁) :
    ∑ s ∈ S.attach, windowDeficit P s.1 (hS s.1 s.2) ≤ (N : ℝ) - shannonEntropy P := by
  have hrec : ∀ (T : Finset ℕ) (hT : ∀ s ∈ T, s + m ≤ N)
      (hd : ∀ s₁ ∈ T, ∀ s₂ ∈ T, s₁ ≠ s₂ → s₁ + m ≤ s₂ ∨ s₂ + m ≤ s₁),
      (∑ s ∈ T.attach, windowDeficit P s.1 (hT s.1 s.2)) ≤
        ((T.biUnion (fun s => if hs : s + m ≤ N then windowFinset m s hs else ∅)).card : ℝ) -
        shannonEntropy (restrictDist P
          (T.biUnion (fun s => if hs : s + m ≤ N then windowFinset m s hs else ∅))) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _ _
      simp only [Finset.attach_empty, Finset.sum_empty]
      have h0 : ∀ (A : Finset (Fin N)), A = ∅ →
          0 ≤ (A.card : ℝ) - shannonEntropy (restrictDist P A) := by
        rintro A rfl
        have := shannonEntropy_restrictDist_le_card P ∅
        linarith
      exact h0 _ Finset.biUnion_empty
    | @insert s₀ T' hs₀ ih =>
      intro hT hd
      have hT' : ∀ s ∈ T', s + m ≤ N := fun s hs => hT s (Finset.mem_insert_of_mem hs)
      have hd' : ∀ s₁ ∈ T', ∀ s₂ ∈ T', s₁ ≠ s₂ → s₁ + m ≤ s₂ ∨ s₂ + m ≤ s₁ :=
        fun s₁ h1 s₂ h2 hne => hd s₁ (Finset.mem_insert_of_mem h1) s₂ (Finset.mem_insert_of_mem h2) hne
      have hs0 : s₀ + m ≤ N := hT s₀ (Finset.mem_insert_self s₀ T')
      let A := windowFinset m s₀ hs0
      let B := T'.biUnion (fun s => if hs : s + m ≤ N then windowFinset m s hs else ∅)
      have hAB_disj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro k hkA hkB
        simp only [A, windowFinset, Finset.mem_image, Finset.mem_univ, true_and] at hkA
        obtain ⟨i, hi⟩ := hkA
        simp only [B, Finset.mem_biUnion] at hkB
        obtain ⟨s, hsT', hks⟩ := hkB
        have hs : s + m ≤ N := hT' s hsT'
        rw [dif_pos hs] at hks
        simp only [windowFinset, Finset.mem_image, Finset.mem_univ, true_and] at hks
        obtain ⟨j, hj⟩ := hks
        have hne : s₀ ≠ s := fun h => hs₀ (h ▸ hsT')
        have hsep := hd s₀ (Finset.mem_insert_self s₀ T') s (Finset.mem_insert_of_mem hsT') hne
        have hval1 : k.1 = s₀ + i.1 := (congrArg Fin.val hi).symm
        have hval2 : k.1 = s + j.1 := (congrArg Fin.val hj).symm
        omega
      have hunion : (insert s₀ T').biUnion (fun s => if hs : s + m ≤ N then windowFinset m s hs else ∅) =
          A ∪ B := by
        rw [Finset.biUnion_insert, dif_pos hs0]
      rw [hunion, Finset.card_union_of_disjoint hAB_disj, Nat.cast_add]
      have hsub := shannonEntropy_restrictDist_union_le P A B hAB_disj
      have hsum_split : ∑ s ∈ (insert s₀ T').attach, windowDeficit P s.1 (hT s.1 s.2) =
          windowDeficit P s₀ hs0 + ∑ s ∈ T'.attach, windowDeficit P s.1 (hT' s.1 s.2) := by
        have h1 : ∑ s ∈ (insert s₀ T').attach, windowDeficit P s.1 (hT s.1 s.2) =
            ∑ s ∈ insert s₀ T', if hs : s + m ≤ N then windowDeficit P s hs else 0 := by
          rw [← Finset.sum_attach (insert s₀ T')]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [dif_pos (hT s.1 s.2)]
        have h2 : ∑ s ∈ T'.attach, windowDeficit P s.1 (hT' s.1 s.2) =
            ∑ s ∈ T', if hs : s + m ≤ N then windowDeficit P s hs else 0 := by
          rw [← Finset.sum_attach T']
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [dif_pos (hT' s.1 s.2)]
        rw [h1, h2, Finset.sum_insert hs₀, dif_pos hs0]
      rw [hsum_split]
      have hA_card : (A.card : ℝ) = (m : ℝ) := by exact_mod_cast windowFinset_card m s₀ hs0
      have hA_ent : windowDeficit P s₀ hs0 = (A.card : ℝ) - shannonEntropy (restrictDist P A) := by
        rw [hA_card, windowDeficit, shannonEntropy_windowMarginal_eq_restrict]
      have hih := ih hT' hd'
      linarith
  let U := S.biUnion (fun s => if hs : s + m ≤ N then windowFinset m s hs else ∅)
  have h1 := hrec S hS hdisj
  have hcompl : Disjoint U Uᶜ := disjoint_compl_right
  have huniv : U ∪ Uᶜ = Finset.univ := Finset.union_compl U
  have hsub := shannonEntropy_restrictDist_union_le P U Uᶜ hcompl
  rw [huniv, shannonEntropy_restrictDist_univ] at hsub
  have hc := shannonEntropy_restrictDist_le_card P Uᶜ
  have hcard : (U.card : ℝ) + (Uᶜ.card : ℝ) = (N : ℝ) := by
    have h := Finset.card_union_of_disjoint hcompl
    rw [huniv, Finset.card_univ, Fintype.card_fin] at h
    exact_mod_cast h.symm
  linarith

/-- **Residue-class window-deficit sum bound:**
For any `m > 0` and any set `S` of starting positions `s` with `s + m ≤ N`,
`∑ s ∈ S, (m - H_P(X_{[s, s+m)})) ≤ m * (N - H(P))`. -/
theorem sum_windowDeficit_le {N m : ℕ} (hm : 0 < m) (P : ProbDist (Fin N → Bool))
    (S : Finset ℕ) (hS : ∀ s ∈ S, s + m ≤ N) :
    ∑ s ∈ S.attach, windowDeficit P s.1 (hS s.1 s.2) ≤ (m : ℝ) * ((N : ℝ) - shannonEntropy P) := by
  have hrewrite : ∑ s ∈ S.attach, windowDeficit P s.1 (hS s.1 s.2) =
      ∑ s ∈ S, if hs : s + m ≤ N then windowDeficit P s hs else 0 := by
    rw [← Finset.sum_attach S]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [dif_pos (hS s.1 s.2)]
  rw [hrewrite]
  have hpart : ∑ s ∈ S, (if hs : s + m ≤ N then windowDeficit P s hs else 0) =
      ∑ r ∈ Finset.range m, ∑ s ∈ S.filter (fun s => s % m = r),
        if hs : s + m ≤ N then windowDeficit P s hs else 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun s => s % m) (t := Finset.range m)]
    intro s _
    exact Finset.mem_range.mpr (Nat.mod_lt s hm)
  rw [hpart]
  have hclass : ∀ r ∈ Finset.range m,
      (∑ s ∈ S.filter (fun s => s % m = r),
        if hs : s + m ≤ N then windowDeficit P s hs else 0) ≤
      (N : ℝ) - shannonEntropy P := by
    intro r _
    let Sr := S.filter (fun s => s % m = r)
    have hSr : ∀ s ∈ Sr, s + m ≤ N := fun s hs => hS s (Finset.mem_filter.mp hs).1
    have hdisj : ∀ s₁ ∈ Sr, ∀ s₂ ∈ Sr, s₁ ≠ s₂ → s₁ + m ≤ s₂ ∨ s₂ + m ≤ s₁ := by
      intro s₁ h1 s₂ h2 hne
      have hm1 : s₁ % m = r := (Finset.mem_filter.mp h1).2
      have hm2 : s₂ % m = r := (Finset.mem_filter.mp h2).2
      have hd1 := Nat.div_add_mod s₁ m
      have hd2 := Nat.div_add_mod s₂ m
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · left
        have hq : s₁ / m < s₂ / m := by nlinarith
        nlinarith
      · right
        have hq : s₂ / m < s₁ / m := by nlinarith
        nlinarith
    have hle := sum_windowDeficit_disjoint_le P Sr hSr hdisj
    have heq : ∑ s ∈ Sr.attach, windowDeficit P s.1 (hSr s.1 s.2) =
        ∑ s ∈ Sr, if hs : s + m ≤ N then windowDeficit P s hs else 0 := by
      rw [← Finset.sum_attach Sr]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [dif_pos (hSr s.1 s.2)]
    linarith
  calc ∑ r ∈ Finset.range m, ∑ s ∈ S.filter (fun s => s % m = r),
        (if hs : s + m ≤ N then windowDeficit P s hs else 0)
      ≤ ∑ _r ∈ Finset.range m, ((N : ℝ) - shannonEntropy P) := Finset.sum_le_sum hclass
    _ = (m : ℝ) * ((N : ℝ) - shannonEntropy P) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-! ### TV expectation transfer and Pinsker + Cauchy–Schwarz bound -/

/-- **Total-variation expectation transfer:**
If `0 ≤ f a ≤ B` for all `a`, then `E_P[f] ≤ E_Q[f] + B * d_TV(P, Q)`. -/
lemma expectation_sub_le_tv {α : Type*} [Fintype α] (P Q : ProbDist α)
    (f : α → ℝ) (B : ℝ) (hf0 : ∀ a, 0 ≤ f a) (hfB : ∀ a, f a ≤ B) :
    ∑ a : α, P.pmf a * f a ≤ ∑ a : α, Q.pmf a * f a + B * tvDistance P Q := by
  have hdiff : (∑ a : α, P.pmf a * f a) - (∑ a : α, Q.pmf a * f a) =
      ∑ a : α, (P.pmf a - Q.pmf a) * f a := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  have hle : ∑ a : α, (P.pmf a - Q.pmf a) * f a ≤
      ∑ a : α, max (P.pmf a - Q.pmf a) 0 * B := by
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases h : Q.pmf a ≤ P.pmf a
    · have hnn : 0 ≤ P.pmf a - Q.pmf a := sub_nonneg.mpr h
      rw [max_eq_left hnn]
      exact mul_le_mul_of_nonneg_left (hfB a) hnn
    · have hneg : P.pmf a - Q.pmf a ≤ 0 := le_of_lt (sub_neg.mpr (lt_of_not_ge h))
      rw [max_eq_right hneg, zero_mul]
      exact mul_nonpos_of_nonpos_of_nonneg hneg (hf0 a)
  have htv : ∑ a : α, max (P.pmf a - Q.pmf a) 0 = tvDistance P Q := by
    have hsum0 : ∑ a : α, (P.pmf a - Q.pmf a) = 0 := by
      rw [Finset.sum_sub_distrib, P.sum_one, Q.sum_one, sub_self]
    have habs : ∀ a : α, |P.pmf a - Q.pmf a| = 2 * max (P.pmf a - Q.pmf a) 0 - (P.pmf a - Q.pmf a) := by
      intro a
      by_cases h : 0 ≤ P.pmf a - Q.pmf a
      · rw [abs_of_nonneg h, max_eq_left h]; ring
      · have hlt : P.pmf a - Q.pmf a < 0 := lt_of_not_ge h
        rw [abs_of_neg hlt, max_eq_right (le_of_lt hlt)]; ring
    unfold tvDistance
    simp_rw [habs]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum0, sub_zero]
    ring
  rw [← Finset.sum_mul, htv] at hle
  linarith

/-- **Pinsker + Cauchy–Schwarz sum bound on window TV distances:**
`∑ s ∈ S, d_TV(P_{X_{[s,s+m)}}, U_m) ≤ √(|S| * (ln 2 / 2) * m * (N - H(P)))`. -/
theorem sum_tvDistance_le_sqrt {N m : ℕ} (hm : 0 < m) (P : ProbDist (Fin N → Bool))
    (S : Finset ℕ) (hS : ∀ s ∈ S, s + m ≤ N) :
    ∑ s ∈ S.attach, tvDistance (windowMarginal P s.1 (hS s.1 s.2)) ProbDist.uniform ≤
      Real.sqrt ((S.card : ℝ) * (Real.log 2 / 2) * (m : ℝ) * ((N : ℝ) - shannonEntropy P)) := by
  have hcs : (∑ s ∈ S.attach, tvDistance (windowMarginal P s.1 (hS s.1 s.2)) ProbDist.uniform) ^ 2 ≤
      (S.card : ℝ) * ∑ s ∈ S.attach, (tvDistance (windowMarginal P s.1 (hS s.1 s.2)) ProbDist.uniform) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq S.attach (fun _ => (1 : ℝ))
      (fun s => tvDistance (windowMarginal P s.1 (hS s.1 s.2)) ProbDist.uniform)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_attach, nsmul_eq_mul, mul_one] at h
    exact h
  have hpinsk : ∑ s ∈ S.attach, (tvDistance (windowMarginal P s.1 (hS s.1 s.2)) ProbDist.uniform) ^ 2 ≤
      (Real.log 2 / 2) * ∑ s ∈ S.attach, windowDeficit P s.1 (hS s.1 s.2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    have hp := pinsker_inequality (windowMarginal P s.1 (hS s.1 s.2)) ProbDist.uniform (absCont_uniform _)
    rw [← windowDeficit_eq_kl] at hp
    linarith
  have hdef := sum_windowDeficit_le hm P S hS
  have hlog2 : 0 ≤ Real.log 2 / 2 := div_nonneg (le_of_lt (Real.log_pos one_lt_two)) (by norm_num)
  have hsq : (∑ s ∈ S.attach, tvDistance (windowMarginal P s.1 (hS s.1 s.2)) ProbDist.uniform) ^ 2 ≤
      (S.card : ℝ) * (Real.log 2 / 2) * (m : ℝ) * ((N : ℝ) - shannonEntropy P) := by
    have h1 : (Real.log 2 / 2) * ∑ s ∈ S.attach, windowDeficit P s.1 (hS s.1 s.2) ≤
        (Real.log 2 / 2) * ((m : ℝ) * ((N : ℝ) - shannonEntropy P)) :=
      mul_le_mul_of_nonneg_left hdef hlog2
    have h2 : (S.card : ℝ) * ∑ s ∈ S.attach, (tvDistance (windowMarginal P s.1 (hS s.1 s.2)) ProbDist.uniform) ^ 2 ≤
        (S.card : ℝ) * ((Real.log 2 / 2) * ((m : ℝ) * ((N : ℝ) - shannonEntropy P))) :=
      mul_le_mul_of_nonneg_left (le_trans hpinsk h1) (Nat.cast_nonneg _)
    linarith
  have hnn : 0 ≤ ∑ s ∈ S.attach, tvDistance (windowMarginal P s.1 (hS s.1 s.2)) ProbDist.uniform := by
    refine Finset.sum_nonneg fun s _ => ?_
    unfold tvDistance
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  exact Real.le_sqrt_of_sq_le hsq

/-! ### Variational event-probability bound & Gibbs temperature transfer -/

/-- **Gibbs temperature transfer:**
For any `P ≪ Q`, positive function `M : α → ℝ` (`M a > 0`), and `β > 0`,
`E_P[log₂ M] ≤ D_2(P ‖ Q) / β + log₂(E_Q[M^β]) / β`. -/
theorem gibbs_log2_transfer {α : Type*} [Fintype α] (P Q : ProbDist α) (hac : AbsCont P Q)
    (M : α → ℝ) (hM : ∀ a, 0 < M a) {β : ℝ} (hβ : 0 < β) :
    ∑ a : α, P.pmf a * log2 (M a) ≤
      klDivergence P Q / β + log2 (∑ a : α, Q.pmf a * (M a) ^ β) / β := by
  let Z : ℝ := ∑ a : α, Q.pmf a * (M a) ^ β
  have hZ_pos : 0 < Z := by
    have hsum1 := Q.sum_one
    have hex : ∃ a : α, 0 < Q.pmf a := by
      by_contra h
      push_neg at h
      have h0 : ∑ a : α, Q.pmf a = 0 :=
        Finset.sum_eq_zero fun a _ => le_antisymm (h a) (Q.nonneg a)
      linarith
    obtain ⟨a₀, ha₀⟩ := hex
    have hterm : 0 < Q.pmf a₀ * (M a₀) ^ β := mul_pos ha₀ (Real.rpow_pos_of_pos (hM a₀) β)
    exact lt_of_lt_of_le hterm
      (Finset.single_le_sum (fun a _ => mul_nonneg (Q.nonneg a) (le_of_lt (Real.rpow_pos_of_pos (hM a) β)))
        (Finset.mem_univ a₀))
  let Qβ : ProbDist α :=
    { pmf := fun a => Q.pmf a * (M a) ^ β / Z
      nonneg := fun a => div_nonneg (mul_nonneg (Q.nonneg a) (le_of_lt (Real.rpow_pos_of_pos (hM a) β)))
        (le_of_lt hZ_pos)
      sum_one := by
        rw [← Finset.sum_div]
        exact div_self (ne_of_gt hZ_pos) }
  have hacβ : AbsCont P Qβ := by
    intro a hQa
    dsimp only [Qβ] at hQa
    have hnum : Q.pmf a * (M a) ^ β = 0 := (div_eq_zero_iff.mp hQa).resolve_right (ne_of_gt hZ_pos)
    have hQ0 : Q.pmf a = 0 := (mul_eq_zero.mp hnum).resolve_right (ne_of_gt (Real.rpow_pos_of_pos (hM a) β))
    exact hac a hQ0
  have hkl := klDivergence_nonneg P Qβ hacβ
  have hkl_eq : klDivergence P Qβ = klDivergence P Q + log2 Z - β * ∑ a : α, P.pmf a * log2 (M a) := by
    unfold klDivergence
    rw [Finset.mul_sum]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hpt : ∀ a : α,
        (if P.pmf a ≤ 0 then 0 else P.pmf a * log2 (P.pmf a / Qβ.pmf a)) =
        (if P.pmf a ≤ 0 then 0 else P.pmf a * log2 (P.pmf a / Q.pmf a)) +
        P.pmf a * log2 Z - β * (P.pmf a * log2 (M a)) := by
      intro a
      by_cases hpa : P.pmf a ≤ 0
      · have hp0 : P.pmf a = 0 := le_antisymm hpa (P.nonneg a)
        simp [hp0]
      · have hpos : 0 < P.pmf a := lt_of_not_ge hpa
        have hQpos : 0 < Q.pmf a := by
          by_contra hq
          have hq0 : Q.pmf a = 0 := le_antisymm (not_lt.mp hq) (Q.nonneg a)
          exact ne_of_gt hpos (hac a hq0)
        simp only [hpa, ↓reduceIte, Qβ]
        have hMpos : 0 < M a := hM a
        have hMpow : 0 < (M a) ^ β := Real.rpow_pos_of_pos hMpos β
        have hdiv : P.pmf a / (Q.pmf a * (M a) ^ β / Z) = (P.pmf a / Q.pmf a) * Z / (M a) ^ β := by
          field_simp
        rw [hdiv, log2, log2, log2, log2]
        rw [Real.log_div (ne_of_gt (mul_pos (div_pos hpos hQpos) hZ_pos)) (ne_of_gt hMpow),
          Real.log_mul (ne_of_gt (div_pos hpos hQpos)) (ne_of_gt hZ_pos),
          Real.log_rpow hMpos]
        ring
    simp_rw [hpt]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, P.sum_one, one_mul]
  rw [hkl_eq] at hkl
  have h1 : β * ∑ a : α, P.pmf a * log2 (M a) ≤ klDivergence P Q + log2 Z := by linarith
  have h2 : ∑ a : α, P.pmf a * log2 (M a) ≤ (klDivergence P Q + log2 Z) / β :=
    (le_div_iff₀ hβ).mpr (by linarith)
  rw [add_div] at h2
  exact h2

/-- **Variational event-probability bound (Donsker–Varadhan):**
For any `P ≪ Q`, event `E : α → Prop`, `t > 0`, and `q₀ ≥ Q(E)`,
`t * P(E) ≤ D_2(P ‖ Q) + log₂(1 + q₀ * 2^t)`. -/
theorem prob_event_le_of_kl {α : Type*} [Fintype α] (P Q : ProbDist α) (hac : AbsCont P Q)
    (E : α → Prop) {t q₀ : ℝ} (ht : 0 < t)
    (hq₀ : (∑ a : α, if E a then Q.pmf a else 0) ≤ q₀) :
    t * (∑ a : α, if E a then P.pmf a else 0) ≤
      klDivergence P Q + log2 (1 + q₀ * (2 : ℝ) ^ t) := by
  let M : α → ℝ := fun a => if E a then (2 : ℝ) ^ t else 1
  have hM : ∀ a, 0 < M a := fun a => by
    dsimp only [M]; split_ifs
    · exact Real.rpow_pos_of_pos (by norm_num) t
    · norm_num
  have hgibbs := gibbs_log2_transfer P Q hac M hM (β := 1) one_pos
  simp only [div_one, Real.rpow_one] at hgibbs
  have hlhs : ∑ a : α, P.pmf a * log2 (M a) = t * (∑ a : α, if E a then P.pmf a else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [M]
    split_ifs
    · have hlog : log2 ((2 : ℝ) ^ t) = t := by
        rw [log2, Real.log_rpow (by norm_num)]
        have h2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
        field_simp
      rw [hlog]; ring
    · rw [log2, Real.log_one, zero_div, mul_zero, mul_zero]
  have hrhs_Z : ∑ a : α, Q.pmf a * M a ≤ 1 + q₀ * (2 : ℝ) ^ t := by
    have hsplit : ∑ a : α, Q.pmf a * M a =
        (∑ a : α, Q.pmf a) + ((2 : ℝ) ^ t - 1) * (∑ a : α, if E a then Q.pmf a else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only [M]
      split_ifs <;> ring
    rw [hsplit, Q.sum_one]
    have h2t : 0 ≤ (2 : ℝ) ^ t := le_of_lt (Real.rpow_pos_of_pos (by norm_num) t)
    have h2t1 : 0 ≤ (2 : ℝ) ^ t - 1 := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ t := Real.one_le_rpow (by norm_num) (le_of_lt ht)
      linarith
    have hQE_nn : 0 ≤ ∑ a : α, if E a then Q.pmf a else 0 :=
      Finset.sum_nonneg fun a _ => by split_ifs; exact Q.nonneg a; exact le_rfl
    have h1 : ((2 : ℝ) ^ t - 1) * (∑ a : α, if E a then Q.pmf a else 0) ≤
        ((2 : ℝ) ^ t) * (∑ a : α, if E a then Q.pmf a else 0) := by nlinarith
    have h2 : ((2 : ℝ) ^ t) * (∑ a : α, if E a then Q.pmf a else 0) ≤ ((2 : ℝ) ^ t) * q₀ :=
      mul_le_mul_of_nonneg_left hq₀ h2t
    linarith
  have hZ_pos : 0 < ∑ a : α, Q.pmf a * M a := by
    have h1 : ∀ a, Q.pmf a ≤ Q.pmf a * M a := fun a => by
      dsimp only [M]; split_ifs
      · exact le_mul_of_one_le_right (Q.nonneg a) (Real.one_le_rpow (by norm_num) (le_of_lt ht))
      · rw [mul_one]
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun a _ => h1 a)
    rw [Q.sum_one] at hsum
    linarith
  have hlog_le : log2 (∑ a : α, Q.pmf a * M a) ≤ log2 (1 + q₀ * (2 : ℝ) ^ t) := by
    unfold log2
    exact div_le_div_of_nonneg_right (Real.log_le_log hZ_pos hrhs_Z) (le_of_lt (Real.log_pos one_lt_two))
  linarith

end InfoTheory.PaperProofs.InsertionDeletionJensenViolations
