import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.Cumulative

/-! Chain rules for an arbitrary auxiliary sequence (Theorem 2, Parts 2 and 3):
the telescoping of `a_t`, `b_t`, the conservation law (`eq:conservation`), the
correlation-creation law (`eq:corr-creation`), and the single-letter collapse at `λ = 1/2`. -/

namespace InfoTheory.PaperProofs.CommunicationDirectProductDuality

open InfoTheory InfoTheory.Bridge

noncomputable section

lemma mutualInfo_map {Ω : Type} [Fintype Ω] (P : ProbDist Ω) {α β : Type} [Fintype α] [Fintype β]
    (A : Ω → α) (B : Ω → β) :
    mutualInfo (P.map fun ω => (A ω, B ω)) = ent P A + ent P B - ent P (fun ω => (A ω, B ω)) := by
  classical
  have hfst : ∀ Q : ProbDist (α × β), Q.fst = Q.map Prod.fst := by
    intro Q
    unfold ProbDist.map ProbDist.fst
    congr; funext a
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_eq_single a (fun a' _ hne => by simp [hne])
      (fun h => absurd (Finset.mem_univ _) h) |>.trans ?_).symm
    simp
  have hsnd : ∀ Q : ProbDist (α × β), Q.snd = Q.map Prod.snd := by
    intro Q
    unfold ProbDist.map ProbDist.snd
    congr; funext b
    rw [Fintype.sum_prod_type_right]
    refine (Finset.sum_eq_single b (fun b' _ hne => by simp [hne])
      (fun h => absurd (Finset.mem_univ _) h) |>.trans ?_).symm
    simp
  unfold mutualInfo ent
  rw [hfst, hsnd, map_comp_eq, map_comp_eq]
  rfl

namespace AuxSeq

variable {𝒳 𝒴 : Type} [Fintype 𝒳] [Fintype 𝒴] {μ : ProbDist (𝒳 × 𝒴)} (A : AuxSeq μ)

/-- The prefix `V_{≤ n}` of length `n ≤ m`. -/
def preN (n : ℕ) (hn : n ≤ A.m) : A.Ω → Fin n → A.β :=
  fun ω u => A.V ⟨u, lt_of_lt_of_le u.2 hn⟩ ω

/-- `H(G, V_{<n})`. -/
def EE {γ : Type} [Fintype γ] (G : A.Ω → γ) (n : ℕ) (hn : n ≤ A.m) : ℝ :=
  ent A.P (fun ω => (G ω, A.preN n hn ω))

lemma EE_succ {γ : Type} [Fintype γ] (G : A.Ω → γ) (t : ℕ) (ht : t < A.m) :
    A.EE G (t + 1) ht = ent A.P (fun ω => (G ω, A.V ⟨t, ht⟩ ω, A.preN t ht.le ω)) := by
  unfold EE
  refine ent_congr _ _ _ (fun q => (q.1, Fin.snoc (α := fun _ => A.β) q.2.2 q.2.1))
    (fun q => (q.1, q.2 (Fin.last t), Fin.init q.2)) (fun ω => ?_) (fun ω => rfl)
  refine Prod.ext rfl (funext fun u => ?_)
  induction u using Fin.lastCases with
  | last => simp only [Fin.snoc_last]; rfl
  | cast i => simp only [Fin.snoc_castSucc]; rfl

lemma EE_zero {γ : Type} [Fintype γ] (G : A.Ω → γ) : A.EE G 0 (Nat.zero_le _) = ent A.P G :=
  ent_congr _ _ _ (fun x => (x, fun u => u.elim0)) (fun q => q.1)
    (fun ω => Prod.ext rfl (funext fun u => u.elim0)) (fun _ => rfl)

/-- `D_Y(n) = H(X | Y, V_{<n})` (as a total function of `n`). -/
def DY (n : ℕ) : ℝ :=
  if h : n ≤ A.m then A.EE (fun ω => (A.X ω, A.Y ω)) n h - A.EE A.Y n h else 0

/-- `D_X(n) = H(Y | X, V_{<n})`. -/
def DX (n : ℕ) : ℝ :=
  if h : n ≤ A.m then A.EE (fun ω => (A.X ω, A.Y ω)) n h - A.EE A.X n h else 0

/-- `K(n) = I(X; Y | V_{<n})`. -/
def KK (n : ℕ) : ℝ :=
  if h : n ≤ A.m then A.EE A.X n h + A.EE A.Y n h - A.EE (fun ω => (A.X ω, A.Y ω)) n h
    - A.EE (fun _ => ()) n h else 0

lemma a_tel (t : Fin A.m) : A.a t = A.DY t - A.DY (t + 1) := by
  have h1 : (t : ℕ) ≤ A.m := t.2.le
  have h2 : (t : ℕ) + 1 ≤ A.m := t.2
  unfold a DY
  rw [dif_pos h1, dif_pos h2, condMutualInfo_map, EE_succ, EE_succ]
  have e1 : ent A.P (fun ω => (A.X ω, A.Y ω, A.pre t ω)) =
      A.EE (fun ω => (A.X ω, A.Y ω)) t h1 :=
    ent_congr _ _ _ (fun q => (q.1.1, q.1.2, q.2)) (fun q => ((q.1, q.2.1), q.2.2))
      (fun _ => rfl) (fun _ => rfl)
  have e2 : ent A.P (fun ω => (A.V t ω, A.Y ω, A.pre t ω)) =
      ent A.P (fun ω => (A.Y ω, A.V ⟨t, t.2⟩ ω, A.preN t h1 ω)) :=
    ent_congr _ _ _ (fun q => (q.2.1, q.1, q.2.2)) (fun q => (q.2.1, q.1, q.2.2))
      (fun _ => rfl) (fun _ => rfl)
  have e3 : ent A.P (fun ω => (A.X ω, A.V t ω, A.Y ω, A.pre t ω)) =
      ent A.P (fun ω => ((A.X ω, A.Y ω), A.V ⟨t, t.2⟩ ω, A.preN t h1 ω)) :=
    ent_congr _ _ _ (fun q => (q.1.1, q.2.1, q.1.2, q.2.2)) (fun q => ((q.1, q.2.2.1), q.2.1, q.2.2.2))
      (fun _ => rfl) (fun _ => rfl)
  have e4 : ent A.P (fun ω => (A.Y ω, A.pre t ω)) = A.EE A.Y t h1 := rfl
  rw [e1, e2, e3, e4]
  ring

lemma b_tel (t : Fin A.m) : A.b t = A.DX t - A.DX (t + 1) := by
  have h1 : (t : ℕ) ≤ A.m := t.2.le
  have h2 : (t : ℕ) + 1 ≤ A.m := t.2
  unfold b DX
  rw [dif_pos h1, dif_pos h2, condMutualInfo_map, EE_succ, EE_succ]
  have e1 : ent A.P (fun ω => (A.Y ω, A.X ω, A.pre t ω)) =
      A.EE (fun ω => (A.X ω, A.Y ω)) t h1 :=
    ent_congr _ _ _ (fun q => (q.1.2, q.1.1, q.2)) (fun q => ((q.2.1, q.1), q.2.2))
      (fun _ => rfl) (fun _ => rfl)
  have e2 : ent A.P (fun ω => (A.V t ω, A.X ω, A.pre t ω)) =
      ent A.P (fun ω => (A.X ω, A.V ⟨t, t.2⟩ ω, A.preN t h1 ω)) :=
    ent_congr _ _ _ (fun q => (q.2.1, q.1, q.2.2)) (fun q => (q.2.1, q.1, q.2.2))
      (fun _ => rfl) (fun _ => rfl)
  have e3 : ent A.P (fun ω => (A.Y ω, A.V t ω, A.X ω, A.pre t ω)) =
      ent A.P (fun ω => ((A.X ω, A.Y ω), A.V ⟨t, t.2⟩ ω, A.preN t h1 ω)) :=
    ent_congr _ _ _ (fun q => (q.1.2, q.2.1, q.1.1, q.2.2)) (fun q => ((q.2.2.1, q.1), q.2.1, q.2.2.2))
      (fun _ => rfl) (fun _ => rfl)
  have e4 : ent A.P (fun ω => (A.X ω, A.pre t ω)) = A.EE A.X t h1 := rfl
  rw [e1, e2, e3, e4]
  ring

lemma K_step_a (t : Fin A.m) : A.KK (t + 1) - A.KK t ≤ A.a t := by
  have h1 : (t : ℕ) ≤ A.m := t.2.le
  have h2 : (t : ℕ) + 1 ≤ A.m := t.2
  rw [a_tel]
  unfold KK DY
  rw [dif_pos h1, dif_pos h2, dif_pos h1, dif_pos h2]
  have uV := A.EE_succ A.X t t.2
  have u0 := A.EE_succ (fun _ => ()) t t.2
  have hs := ent_submod A.P A.X (fun ω => A.V ⟨t, t.2⟩ ω) (A.preN t h1)
  have e0 : ent A.P (fun ω => ((), A.V ⟨t, t.2⟩ ω, A.preN t h1 ω)) =
      ent A.P (fun ω => (A.V ⟨t, t.2⟩ ω, A.preN t h1 ω)) :=
    ent_congr _ _ _ (fun q => ((), q)) (fun q => q.2) (fun _ => rfl) (fun _ => rfl)
  have e0' : A.EE (fun _ => ()) t h1 = ent A.P (A.preN t h1) :=
    ent_congr _ _ _ (fun q => ((), q)) (fun q => q.2) (fun _ => rfl) (fun _ => rfl)
  have eX : A.EE A.X t h1 = ent A.P (fun ω => (A.X ω, A.preN t h1 ω)) := rfl
  linarith

lemma K_step_b (t : Fin A.m) : A.KK (t + 1) - A.KK t ≤ A.b t := by
  have h1 : (t : ℕ) ≤ A.m := t.2.le
  have h2 : (t : ℕ) + 1 ≤ A.m := t.2
  rw [b_tel]
  unfold KK DX
  rw [dif_pos h1, dif_pos h2, dif_pos h1, dif_pos h2]
  have uV := A.EE_succ A.Y t t.2
  have u0 := A.EE_succ (fun _ => ()) t t.2
  have hs := ent_submod A.P A.Y (fun ω => A.V ⟨t, t.2⟩ ω) (A.preN t h1)
  have e0 : ent A.P (fun ω => ((), A.V ⟨t, t.2⟩ ω, A.preN t h1 ω)) =
      ent A.P (fun ω => (A.V ⟨t, t.2⟩ ω, A.preN t h1 ω)) :=
    ent_congr _ _ _ (fun q => ((), q)) (fun q => q.2) (fun _ => rfl) (fun _ => rfl)
  have e0' : A.EE (fun _ => ()) t h1 = ent A.P (A.preN t h1) :=
    ent_congr _ _ _ (fun q => ((), q)) (fun q => q.2) (fun _ => rfl) (fun _ => rfl)
  have eY : A.EE A.Y t h1 = ent A.P (fun ω => (A.Y ω, A.preN t h1 ω)) := rfl
  linarith

lemma sum_tel (D : ℕ → ℝ) : ∑ t : Fin A.m, (D t - D (t + 1)) = D 0 - D A.m := by
  rw [Fin.sum_univ_eq_sum_range (fun n => D n - D (n + 1)) A.m, Finset.sum_range_sub']

/-- `∑_t a_t = I(X; V | Y)` (chain rule). -/
lemma sum_a : ∑ t, A.a t = condMutualInfo (A.P.map fun ω => (A.X ω, A.full ω, A.Y ω)) := by
  simp_rw [a_tel]
  rw [sum_tel, condMutualInfo_map]
  unfold DY
  rw [dif_pos (Nat.zero_le _), dif_pos le_rfl, EE_zero, EE_zero]
  have e1 : A.EE (fun ω => (A.X ω, A.Y ω)) A.m le_rfl =
      ent A.P (fun ω => (A.X ω, A.full ω, A.Y ω)) :=
    ent_congr _ _ _ (fun q => ((q.1, q.2.2), q.2.1)) (fun q => (q.1.1, q.2, q.1.2))
      (fun _ => rfl) (fun _ => rfl)
  have e2 : A.EE A.Y A.m le_rfl = ent A.P (fun ω => (A.full ω, A.Y ω)) :=
    ent_congr _ _ _ (fun q => (q.2, q.1)) (fun q => (q.2, q.1)) (fun _ => rfl) (fun _ => rfl)
  rw [e1, e2]
  ring

/-- `∑_t b_t = I(Y; V | X)` (chain rule). -/
lemma sum_b : ∑ t, A.b t = condMutualInfo (A.P.map fun ω => (A.Y ω, A.full ω, A.X ω)) := by
  simp_rw [b_tel]
  rw [sum_tel, condMutualInfo_map]
  unfold DX
  rw [dif_pos (Nat.zero_le _), dif_pos le_rfl, EE_zero, EE_zero]
  have e0 : ent A.P (fun ω => (A.X ω, A.Y ω)) = ent A.P (fun ω => (A.Y ω, A.X ω)) :=
    ent_congr _ _ _ (fun q => (q.2, q.1)) (fun q => (q.2, q.1)) (fun _ => rfl) (fun _ => rfl)
  have e1 : A.EE (fun ω => (A.X ω, A.Y ω)) A.m le_rfl =
      ent A.P (fun ω => (A.Y ω, A.full ω, A.X ω)) :=
    ent_congr _ _ _ (fun q => ((q.2.2, q.1), q.2.1)) (fun q => (q.1.2, q.2, q.1.1))
      (fun _ => rfl) (fun _ => rfl)
  have e2 : A.EE A.X A.m le_rfl = ent A.P (fun ω => (A.full ω, A.X ω)) :=
    ent_congr _ _ _ (fun q => (q.2, q.1)) (fun q => (q.2, q.1)) (fun _ => rfl) (fun _ => rfl)
  rw [e0, e1, e2]
  ring

variable (f : 𝒳 → 𝒴 → Bool) (c : OutConv)

/-- **Theorem 2, Part 3 (conservation law, `eq:conservation`).**
`I(X,Y; V) + I(X; Y | V) - I(X; Y) = (L - h) + (U - h)`. -/
theorem conservation :
    mutualInfo (A.P.map fun ω => ((A.X ω, A.Y ω), A.full ω))
      + condMutualInfo (A.P.map fun ω => (A.X ω, A.Y ω, A.full ω))
      - mutualInfo (A.P.map fun ω => (A.X ω, A.Y ω)) =
      (A.L f c - A.h f c) + (A.U f c - A.h f c) := by
  have hLU : (A.L f c - A.h f c) + (A.U f c - A.h f c) = ∑ t, A.a t + ∑ t, A.b t := by
    unfold L U
    rw [← Finset.sum_add_distrib]
    have : ∑ t, (A.a t + A.b t) = ∑ t, (min (A.a t) (A.b t) + max (A.a t) (A.b t)) :=
      Finset.sum_congr rfl fun t _ => (min_add_max _ _).symm
    rw [this, Finset.sum_add_distrib]
    ring
  rw [hLU, sum_a, sum_b, mutualInfo_map, mutualInfo_map, condMutualInfo_map, condMutualInfo_map,
    condMutualInfo_map]
  have e1 : ent A.P (fun ω => ((A.X ω, A.Y ω), A.full ω)) =
      ent A.P (fun ω => (A.X ω, A.Y ω, A.full ω)) :=
    ent_congr _ _ _ (fun q => ((q.1, q.2.1), q.2.2)) (fun q => (q.1.1, q.1.2, q.2))
      (fun _ => rfl) (fun _ => rfl)
  have e2 : ent A.P (fun ω => (A.X ω, A.full ω, A.Y ω)) =
      ent A.P (fun ω => (A.X ω, A.Y ω, A.full ω)) :=
    ent_congr _ _ _ (fun q => (q.1, q.2.2, q.2.1)) (fun q => (q.1, q.2.2, q.2.1))
      (fun _ => rfl) (fun _ => rfl)
  have e3 : ent A.P (fun ω => (A.Y ω, A.full ω, A.X ω)) =
      ent A.P (fun ω => (A.X ω, A.Y ω, A.full ω)) :=
    ent_congr _ _ _ (fun q => (q.2.1, q.2.2, q.1)) (fun q => (q.2.2, q.1, q.2.1))
      (fun _ => rfl) (fun _ => rfl)
  have e4 : ent A.P (fun ω => (A.Y ω, A.X ω)) = ent A.P (fun ω => (A.X ω, A.Y ω)) :=
    ent_congr _ _ _ (fun q => (q.2, q.1)) (fun q => (q.2, q.1)) (fun _ => rfl) (fun _ => rfl)
  have e5 : ent A.P (fun ω => (A.full ω, A.Y ω)) = ent A.P (fun ω => (A.Y ω, A.full ω)) :=
    ent_congr _ _ _ (fun q => (q.2, q.1)) (fun q => (q.2, q.1)) (fun _ => rfl) (fun _ => rfl)
  have e6 : ent A.P (fun ω => (A.full ω, A.X ω)) = ent A.P (fun ω => (A.X ω, A.full ω)) :=
    ent_congr _ _ _ (fun q => (q.2, q.1)) (fun q => (q.2, q.1)) (fun _ => rfl) (fun _ => rfl)
  rw [e1, e2, e3, e4, e5, e6]
  ring

/-- **Theorem 2, Part 3 (correlation creation, `eq:corr-creation`).**
`I(X; Y | V) - I(X; Y) ≤ ∑_t min(a_t, b_t) = L - h`. -/
theorem corr_creation :
    condMutualInfo (A.P.map fun ω => (A.X ω, A.Y ω, A.full ω))
      - mutualInfo (A.P.map fun ω => (A.X ω, A.Y ω)) ≤ A.L f c - A.h f c := by
  have hL : A.L f c - A.h f c = ∑ t, min (A.a t) (A.b t) := by unfold L; ring
  have hK : A.KK A.m - A.KK 0 = ∑ t : Fin A.m, (A.KK (t + 1) - A.KK t) := by
    have := A.sum_tel (fun n => -A.KK n)
    simp only [neg_sub_neg] at this
    linarith [this]
  have hstep : ∑ t : Fin A.m, (A.KK (t + 1) - A.KK t) ≤ ∑ t, min (A.a t) (A.b t) :=
    Finset.sum_le_sum fun t _ => le_min (A.K_step_a t) (A.K_step_b t)
  have hKm : A.KK A.m = condMutualInfo (A.P.map fun ω => (A.X ω, A.Y ω, A.full ω)) := by
    unfold KK
    rw [dif_pos le_rfl, condMutualInfo_map]
    have e1 : A.EE (fun ω => (A.X ω, A.Y ω)) A.m le_rfl =
        ent A.P (fun ω => (A.X ω, A.Y ω, A.full ω)) :=
      ent_congr _ _ _ (fun q => ((q.1, q.2.1), q.2.2)) (fun q => (q.1.1, q.1.2, q.2))
        (fun _ => rfl) (fun _ => rfl)
    have e2 : A.EE (fun _ => ()) A.m le_rfl = ent A.P A.full :=
      ent_congr _ _ _ (fun q => ((), q)) (fun q => q.2) (fun _ => rfl) (fun _ => rfl)
    rw [e1, e2]
    rfl
  have hK0 : A.KK 0 = mutualInfo (A.P.map fun ω => (A.X ω, A.Y ω)) := by
    unfold KK
    rw [dif_pos (Nat.zero_le _), EE_zero, EE_zero, EE_zero, EE_zero, mutualInfo_map,
      ent_const]
    ring
  rw [← hKm, ← hK0, hL, hK]
  exact hstep

/-- **Theorem 2, Part 2 (single-letter collapse, pointwise form).** At `λ = 1/2` the objective
depends on `V` only as one random variable: `(L + U)/2 = h + (I(X;V|Y) + I(Y;V|X))/2`. -/
theorem half_collapse :
    (1 / 2 : ℝ) * A.L f c + (1 / 2) * A.U f c = A.h f c +
      (1 / 2) * (condMutualInfo (A.P.map fun ω => (A.X ω, A.full ω, A.Y ω)) +
        condMutualInfo (A.P.map fun ω => (A.Y ω, A.full ω, A.X ω))) := by
  rw [← sum_a, ← sum_b]
  unfold L U
  have : ∑ t, (A.a t + A.b t) = ∑ t, (min (A.a t) (A.b t) + max (A.a t) (A.b t)) :=
    Finset.sum_congr rfl fun t _ => (min_add_max _ _).symm
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at this
  linarith

end AuxSeq

end

end InfoTheory.PaperProofs.CommunicationDirectProductDuality
