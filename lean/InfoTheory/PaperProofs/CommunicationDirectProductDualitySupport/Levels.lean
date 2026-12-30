import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.SingleCopyCosts

/-! Levels of public information for the converse of Theorem 1: level `0` is empty, level `1`
reveals the public seed `S`, level `2i+2` adds Alice's slot `M_{2i+1}` and level `2i+3` adds
Bob's slot `M_{2i+2}` of protocol step `i`. Per-level entropy increments are bounded here. -/

namespace InfoTheory.PaperProofs.CommunicationDirectProductDuality

open InfoTheory InfoTheory.Bridge

noncomputable section

variable {Ω : Type} [Fintype Ω] {σ : Type} [Fintype σ] {C : ℕ}

/-- Level-`ℓ` public information: the seed from level 1, and slots revealed in schedule order. -/
def slotLev (S : Ω → σ) (aS bS : Fin C → Ω → Bool) (ℓ : ℕ) (ω : Ω) :
    Option σ × (Fin C → Bool × Bool) :=
  (if 1 ≤ ℓ then some (S ω) else none,
    fun i => (if 2 * i.val + 1 < ℓ then aS i ω else false,
      if 2 * i.val + 2 < ℓ then bS i ω else false))

/-- Forget everything revealed after level `ℓ`. -/
def remask (ℓ : ℕ) (q : Option σ × (Fin C → Bool × Bool)) : Option σ × (Fin C → Bool × Bool) :=
  (if 1 ≤ ℓ then q.1 else none,
    fun i => (if 2 * i.val + 1 < ℓ then (q.2 i).1 else false,
      if 2 * i.val + 2 < ℓ then (q.2 i).2 else false))

/-- Write Alice's slot of step `i`. -/
def setA (i : Fin C) (a : Bool) (q : Option σ × (Fin C → Bool × Bool)) :
    Option σ × (Fin C → Bool × Bool) :=
  (q.1, fun i' => if i' = i then (a, (q.2 i').2) else q.2 i')

/-- Write Bob's slot of step `i`. -/
def setB (i : Fin C) (b : Bool) (q : Option σ × (Fin C → Bool × Bool)) :
    Option σ × (Fin C → Bool × Bool) :=
  (q.1, fun i' => if i' = i then ((q.2 i').1, b) else q.2 i')

variable (S : Ω → σ) (aS bS : Fin C → Ω → Bool)

lemma slotLev_remask {u v : ℕ} (huv : u ≤ v) (ω : Ω) :
    slotLev S aS bS u ω = remask u (slotLev S aS bS v ω) := by
  unfold slotLev remask
  refine Prod.ext ?_ (funext fun i => Prod.ext ?_ ?_)
  · by_cases h : 1 ≤ u
    · simp [h, show 1 ≤ v by omega]
    · simp [h]
  · by_cases h : 2 * i.val + 1 < u
    · simp [h, show 2 * i.val + 1 < v by omega]
    · simp [h]
  · by_cases h : 2 * i.val + 2 < u
    · simp [h, show 2 * i.val + 2 < v by omega]
    · simp [h]

lemma slotLev_cumulative : LevCumulative (slotLev S aS bS) :=
  fun u v huv => ⟨remask u, fun ω => slotLev_remask S aS bS huv ω⟩

lemma slotLev_zero (ω : Ω) : slotLev S aS bS 0 ω = (none, fun _ => (false, false)) := by
  unfold slotLev; simp

lemma slotLev_one (ω : Ω) : slotLev S aS bS 1 ω = (some (S ω), fun _ => (false, false)) := by
  unfold slotLev
  refine Prod.ext (by simp) (funext fun i => Prod.ext ?_ ?_) <;> simp <;> omega

lemma slotLev_A (i : Fin C) (ω : Ω) :
    slotLev S aS bS (2 * i.val + 2) ω = setA i (aS i ω) (slotLev S aS bS (2 * i.val + 1) ω) := by
  unfold slotLev setA
  refine Prod.ext (by simp) (funext fun i' => ?_)
  by_cases h : i' = i
  · subst h; simp
  · have hne : i'.val ≠ i.val := fun h' => h (Fin.ext h')
    simp only [h, if_false]
    refine Prod.ext ?_ ?_
    · by_cases h1 : 2 * i'.val + 1 < 2 * i.val + 2
      · simp [h1, show 2 * i'.val + 1 < 2 * i.val + 1 by omega]
      · simp [h1, show ¬ 2 * i'.val + 1 < 2 * i.val + 1 by omega]
    · by_cases h1 : 2 * i'.val + 2 < 2 * i.val + 2
      · simp [h1, show 2 * i'.val + 2 < 2 * i.val + 1 by omega]
      · simp [h1, show ¬ 2 * i'.val + 2 < 2 * i.val + 1 by omega]

lemma slotLev_B (i : Fin C) (ω : Ω) :
    slotLev S aS bS (2 * i.val + 3) ω = setB i (bS i ω) (slotLev S aS bS (2 * i.val + 2) ω) := by
  unfold slotLev setB
  refine Prod.ext (by simp) (funext fun i' => ?_)
  by_cases h : i' = i
  · subst h; simp
  · have hne : i'.val ≠ i.val := fun h' => h (Fin.ext h')
    simp only [h, if_false]
    refine Prod.ext ?_ ?_
    · by_cases h1 : 2 * i'.val + 1 < 2 * i.val + 3
      · simp [h1, show 2 * i'.val + 1 < 2 * i.val + 2 by omega]
      · simp [h1, show ¬ 2 * i'.val + 1 < 2 * i.val + 2 by omega]
    · by_cases h1 : 2 * i'.val + 2 < 2 * i.val + 3
      · simp [h1, show 2 * i'.val + 2 < 2 * i.val + 2 by omega]
      · simp [h1, show ¬ 2 * i'.val + 2 < 2 * i.val + 2 by omega]

lemma slotLev_A_get (i : Fin C) (ω : Ω) :
    ((slotLev S aS bS (2 * i.val + 2) ω).2 i).1 = aS i ω := by
  unfold slotLev; simp

lemma slotLev_B_get (i : Fin C) (ω : Ω) :
    ((slotLev S aS bS (2 * i.val + 3) ω).2 i).2 = bS i ω := by
  unfold slotLev; simp

/-! ### Entropy increments -/

variable {τ : Type} [Fintype τ]

/-- Subadditivity `H(A, B) ≤ H(A) + H(B)`. -/
lemma ent_pair_le (P : ProbDist Ω) {α β : Type} [Fintype α] [Fintype β] (A : Ω → α) (B : Ω → β) :
    ent P (fun ω => (A ω, B ω)) ≤ ent P A + ent P B := by
  have h := ent_submod P A B (fun _ => ())
  have e1 : ent P (fun ω => (A ω, B ω, ())) = ent P (fun ω => (A ω, B ω)) :=
    ent_congr P _ _ (fun q => (q.1, q.2, ())) (fun q => (q.1, q.2.1)) (fun _ => rfl) (fun _ => rfl)
  have e2 : ent P (fun ω => (A ω, ())) = ent P A :=
    ent_congr P _ _ (fun q => (q, ())) (fun q => q.1) (fun _ => rfl) (fun _ => rfl)
  have e3 : ent P (fun ω => (B ω, ())) = ent P B :=
    ent_congr P _ _ (fun q => (q, ())) (fun q => q.1) (fun _ => rfl) (fun _ => rfl)
  have e4 : ent P (fun _ : Ω => ()) = 0 := ent_const P ()
  linarith

/-- Increment monotonicity: `H(T, lev u) ≤ H(T, lev v)` for `u ≤ v`. -/
lemma ent_lev_mono (P : ProbDist Ω) {α : Type} [Fintype α] (T : Ω → α) {u v : ℕ} (huv : u ≤ v) :
    ent P (fun ω => (T ω, slotLev S aS bS u ω)) ≤ ent P (fun ω => (T ω, slotLev S aS bS v ω)) :=
  ent_le_of_eq_comp P _ _ (fun q => (q.1, remask u q.2))
    (fun ω => by rw [slotLev_remask S aS bS huv])

/-- Seed increment: `H(T, lev 1) - H(T, lev 0) ≤ H(S)`. -/
lemma ent_seed_inc (P : ProbDist Ω) {α : Type} [Fintype α] (T : Ω → α) :
    ent P (fun ω => (T ω, slotLev S aS bS 1 ω)) - ent P (fun ω => (T ω, slotLev S aS bS 0 ω))
      ≤ ent P S := by
  have e0 : ent P (fun ω => (T ω, slotLev S aS bS 0 ω)) = ent P T :=
    ent_congr P _ _ (fun q => (q, (none, fun _ => (false, false)))) (fun q => q.1)
      (fun ω => by rw [slotLev_zero]) (fun _ => rfl)
  have e1 : ent P (fun ω => (T ω, slotLev S aS bS 1 ω)) = ent P (fun ω => (T ω, S ω)) := by
    have hinj : Function.Injective (fun q : α × σ =>
        (q.1, ((some q.2 : Option σ), (fun _ => (false, false) : Fin C → Bool × Bool)))) := by
      intro a b h; simp only [Prod.mk.injEq, Option.some.injEq] at h; exact Prod.ext h.1 h.2.1
    rw [← ent_comp_injective P (fun ω => (T ω, S ω)) _ hinj]
    congr 1
  rw [e0, e1]
  linarith [ent_pair_le P T S]

/-- Alice-slot increment when the new bit is a function of `(G, lev (2i+1))` and `G` is a function
of `T`: zero. -/
lemma ent_A_inc_zero (P : ProbDist Ω) {α γ : Type} [Fintype α] (T : Ω → α) (G : Ω → γ)
    (dec : α → γ) (hdec : ∀ ω, G ω = dec (T ω)) (i : Fin C)
    (g : γ × (Option σ × (Fin C → Bool × Bool)) → Bool)
    (hg : ∀ ω, aS i ω = g (G ω, slotLev S aS bS (2 * i.val + 1) ω)) :
    ent P (fun ω => (T ω, slotLev S aS bS (2 * i.val + 2) ω)) =
      ent P (fun ω => (T ω, slotLev S aS bS (2 * i.val + 1) ω)) :=
  ent_congr P _ _ (fun q => (q.1, setA i (g (dec q.1, q.2)) q.2))
    (fun q => (q.1, remask (2 * i.val + 1) q.2))
    (fun ω => by rw [slotLev_A, ← hdec, ← hg])
    (fun ω => by rw [slotLev_remask S aS bS (show 2 * i.val + 1 ≤ 2 * i.val + 2 by omega)])

/-- Bob-slot increment when the new bit is determined: zero. -/
lemma ent_B_inc_zero (P : ProbDist Ω) {α γ : Type} [Fintype α] (T : Ω → α) (G : Ω → γ)
    (dec : α → γ) (hdec : ∀ ω, G ω = dec (T ω)) (i : Fin C)
    (g : γ × (Option σ × (Fin C → Bool × Bool)) → Bool)
    (hg : ∀ ω, bS i ω = g (G ω, slotLev S aS bS (2 * i.val + 2) ω)) :
    ent P (fun ω => (T ω, slotLev S aS bS (2 * i.val + 3) ω)) =
      ent P (fun ω => (T ω, slotLev S aS bS (2 * i.val + 2) ω)) :=
  ent_congr P _ _ (fun q => (q.1, setB i (g (dec q.1, q.2)) q.2))
    (fun q => (q.1, remask (2 * i.val + 2) q.2))
    (fun ω => by rw [slotLev_B, ← hdec, ← hg])
    (fun ω => by rw [slotLev_remask S aS bS (show 2 * i.val + 2 ≤ 2 * i.val + 3 by omega)])

/-- `H(M | G) ≤ H(M | φ(G))`. -/
lemma ent_cond_le_func (P : ProbDist Ω) {α β : Type} [Fintype α] [Fintype β] (M : Ω → α)
    (G : Ω → β) (φ : β → Bool) :
    ent P (fun ω => (M ω, G ω)) - ent P G ≤
      ent P (fun ω => (M ω, φ (G ω))) - ent P (fun ω => φ (G ω)) := by
  have h := ent_cond_mono P M G (fun ω => φ (G ω))
  have e1 : ent P (fun ω => (M ω, G ω, φ (G ω))) = ent P (fun ω => (M ω, G ω)) :=
    ent_congr P _ _ (fun q => (q.1, q.2, φ q.2)) (fun q => (q.1, q.2.1)) (fun _ => rfl) (fun _ => rfl)
  have e2 : ent P (fun ω => (G ω, φ (G ω))) = ent P G :=
    ent_congr P _ _ (fun q => (q, φ q)) (fun q => q.1) (fun _ => rfl) (fun _ => rfl)
  linarith

/-- Alice-slot increment bound: `≤ P(Alice speaks at step i)`. -/
lemma ent_A_inc_le (P : ProbDist Ω) {α : Type} [Fintype α] (T : Ω → α) (i : Fin C)
    (actA : Ω → Bool) (φ : Option σ × (Fin C → Bool × Bool) → Bool)
    (hφ : ∀ ω, actA ω = φ (slotLev S aS bS (2 * i.val + 1) ω))
    (hsil : ∀ ω, actA ω = false → aS i ω = false) :
    ent P (fun ω => (T ω, slotLev S aS bS (2 * i.val + 2) ω)) -
      ent P (fun ω => (T ω, slotLev S aS bS (2 * i.val + 1) ω)) ≤ (P.map actA).pmf true := by
  have e : ent P (fun ω => (T ω, slotLev S aS bS (2 * i.val + 2) ω)) =
      ent P (fun ω => (aS i ω, (T ω, slotLev S aS bS (2 * i.val + 1) ω))) :=
    ent_congr P _ _ (fun q => (q.2.1, setA i q.1 q.2.2))
      (fun q => (((q.2.2 i).1), (q.1, remask (2 * i.val + 1) q.2)))
      (fun ω => by rw [slotLev_A])
      (fun ω => by
        rw [slotLev_A_get, slotLev_remask S aS bS (show 2 * i.val + 1 ≤ 2 * i.val + 2 by omega)])
  rw [e]
  have h1 := ent_cond_le_func P (aS i) (fun ω => (T ω, slotLev S aS bS (2 * i.val + 1) ω))
    (fun q => φ q.2)
  have hA : (fun ω => φ (slotLev S aS bS (2 * i.val + 1) ω)) = actA := funext fun ω => (hφ ω).symm
  simp only at h1
  rw [hA] at h1
  have h2 := ent_bit_cond_le P (aS i) actA hsil
  have h3 : ent P (fun ω => (aS i ω, φ (slotLev S aS bS (2 * i.val + 1) ω))) =
      ent P (fun ω => (aS i ω, actA ω)) := by
    congr 1; funext ω; rw [hφ]
  linarith

/-- Bob-slot increment bound: `≤ P(Bob speaks at step i)`. -/
lemma ent_B_inc_le (P : ProbDist Ω) {α : Type} [Fintype α] (T : Ω → α) (i : Fin C)
    (actB : Ω → Bool) (φ : Option σ × (Fin C → Bool × Bool) → Bool)
    (hφ : ∀ ω, actB ω = φ (slotLev S aS bS (2 * i.val + 2) ω))
    (hsil : ∀ ω, actB ω = false → bS i ω = false) :
    ent P (fun ω => (T ω, slotLev S aS bS (2 * i.val + 3) ω)) -
      ent P (fun ω => (T ω, slotLev S aS bS (2 * i.val + 2) ω)) ≤ (P.map actB).pmf true := by
  have e : ent P (fun ω => (T ω, slotLev S aS bS (2 * i.val + 3) ω)) =
      ent P (fun ω => (bS i ω, (T ω, slotLev S aS bS (2 * i.val + 2) ω))) :=
    ent_congr P _ _ (fun q => (q.2.1, setB i q.1 q.2.2))
      (fun q => (((q.2.2 i).2), (q.1, remask (2 * i.val + 2) q.2)))
      (fun ω => by rw [slotLev_B])
      (fun ω => by
        rw [slotLev_B_get, slotLev_remask S aS bS (show 2 * i.val + 2 ≤ 2 * i.val + 3 by omega)])
  rw [e]
  have h1 := ent_cond_le_func P (bS i) (fun ω => (T ω, slotLev S aS bS (2 * i.val + 2) ω))
    (fun q => φ q.2)
  have hB : (fun ω => φ (slotLev S aS bS (2 * i.val + 2) ω)) = actB := funext fun ω => (hφ ω).symm
  simp only at h1
  rw [hB] at h1
  have h2 := ent_bit_cond_le P (bS i) actB hsil
  have h3 : ent P (fun ω => (bS i ω, φ (slotLev S aS bS (2 * i.val + 2) ω))) =
      ent P (fun ω => (bS i ω, actB ω)) := by
    congr 1; funext ω; rw [hφ]
  linarith

/-- Two disjoint events have total probability at most one. -/
lemma pmf_true_add_le (P : ProbDist Ω) (A B : Ω → Bool) (h : ∀ ω, A ω = true → B ω = false) :
    (P.map A).pmf true + (P.map B).pmf true ≤ 1 := by
  classical
  unfold ProbDist.map
  dsimp only
  rw [← Finset.sum_add_distrib, ← P.sum_one]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hA : A ω = true
  · simp [hA, h ω hA]
  · by_cases hB : B ω = true
    · simp [hA, hB]
    · simp [hA, hB, P.nonneg ω]

end

end InfoTheory.PaperProofs.CommunicationDirectProductDuality
