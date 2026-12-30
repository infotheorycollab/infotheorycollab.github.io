import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.OutputBound

/-! The purely entropic single-letterization behind the converse of Theorem 1 (Part 1).

Hypotheses (all about one joint law on a finite sample space):
* independent pairs `Z j = (X_j, Y_j) ~ μ`;
* a public seed `S` and `2C` scheduled slot bits (Alice slot `aS i`, Bob slot `bS i` of step `i`),
  each a function of its owner's input and the earlier public information (`eq:slot-det`);
* speaker indicators `actA i`, `actB i`, functions of the earlier public information, never both
  true, with silent slots `= false`;
* output determinism on the support (Bob's side; also Alice's under `Both-local`).

Conclusion: a single-copy auxiliary sequence with `k L ≤ I(S; X^k Y^k)` and
`k U ≤ I(S; X^k Y^k) + C`. -/

namespace InfoTheory.PaperProofs.CommunicationDirectProductDuality

open InfoTheory InfoTheory.Bridge

noncomputable section

lemma k_mul_aux (k h W : ℝ) (hk : k ≠ 0) : k * (h + (0 + 1 / k * W)) = k * h + W := by
  field_simp; ring

lemma sum_range_two_mul (g : ℕ → ℝ) (C : ℕ) :
    ∑ u ∈ Finset.range (2 * C), g u = ∑ i ∈ Finset.range C, (g (2 * i) + g (2 * i + 1)) := by
  induction C with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

lemma sum_fin_split {k : ℕ} [NeZero k] (G : ℕ → ℝ) :
    ∑ j : Fin k, G j = G 0 + ∑ j ∈ Finset.range (k - 1), G (j + 1) := by
  rw [Fin.sum_univ_eq_sum_range G k]
  have hk : k = (k - 1) + 1 := by have := NeZero.pos k; omega
  conv_lhs => rw [hk]
  rw [Finset.sum_range_succ']
  ring

lemma sum_fin_split_succ {k : ℕ} [NeZero k] (G : ℕ → ℝ) :
    ∑ j : Fin k, G (j + 1) = ∑ j ∈ Finset.range (k - 1), G (j + 1) + G k := by
  rw [Fin.sum_univ_eq_sum_range (fun j => G (j + 1)) k]
  have hk : k = (k - 1) + 1 := by have := NeZero.pos k; omega
  conv_lhs => rw [hk]
  rw [Finset.sum_range_succ]
  congr 2
  omega

variable {Ω : Type} [Fintype Ω] {𝒳 𝒴 : Type} [Fintype 𝒳] [Fintype 𝒴] {k : ℕ} [NeZero k]
  {σ : Type} [Fintype σ] {C : ℕ}

/-- Mutual information `I(S; X^k, Y^k)` in entropies. -/
def seedInfo (P : ProbDist Ω) (Z : Fin k → Ω → 𝒳 × 𝒴) (S : Ω → σ) : ℝ :=
  ent P S + ent P (fun ω j => Z j ω) - ent P (fun ω => (S ω, fun j => Z j ω))

lemma maskB_inf_D (j : ℕ) : (maskB k j).inf (maskD k j) = maskD k j := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    simp only [maskB, maskD, Mask.inf] <;>
    by_cases h : i.val < j <;> by_cases h' : j ≤ i.val <;> simp [h, h'] <;> omega

lemma maskB_inf_Dsucc (j : ℕ) : (maskB k j).inf (maskD k (j + 1)) = maskD k (j + 1) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    simp only [maskB, maskD, Mask.inf] <;>
    by_cases h : i.val < j + 1 <;> by_cases h' : j + 1 ≤ i.val <;> simp [h, h'] <;> omega

/-- Level increment `E(s, u+1) - E(s, u)`. -/
def incr {τ : Type} [Fintype τ] (P : ProbDist Ω) (Z : Fin k → Ω → 𝒳 × 𝒴) (lev : ℕ → Ω → τ)
    (s : Mask k) (u : ℕ) : ℝ :=
  Elev P Z lev s (u + 1) - Elev P Z lev s u

/-- Inner separator increments `∑_{j=1}^{k-1} Δ(D_j)`. -/
def incrIn {τ : Type} [Fintype τ] (P : ProbDist Ω) (Z : Fin k → Ω → 𝒳 × 𝒴) (lev : ℕ → Ω → τ)
    (u : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k - 1), incr P Z lev (maskD k (j + 1)) u

/-- Block increments `∑_{j=0}^{k-1} Δ(B_j)`. -/
def incrBl {τ : Type} [Fintype τ] (P : ProbDist Ω) (Z : Fin k → Ω → 𝒳 × 𝒴) (lev : ℕ → Ω → τ)
    (u : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, incr P Z lev (maskB k j) u

section Costs

variable {τ : Type} [Fintype τ] {μ : ProbDist (𝒳 × 𝒴)} {P : ProbDist Ω} {Z : Fin k → Ω → 𝒳 × 𝒴}
  {hlaw : ∀ j, P.map (Z j) = μ} {lev : ℕ → Ω → τ}

lemma conv_a (hc : LevCumulative lev) (M : ℕ) (u : Fin (M + 1)) :
    (scAux μ P Z hlaw (M + 1 + 1) lev).a u.succ = (1 / (k : ℝ)) *
      (incr P Z lev (maskD k 0) u + incrIn P Z lev u - incrBl P Z lev u) := by
  rw [sc_a_succ hc (u.succ : Fin (M + 1 + 1)) (u.castSucc : Fin (M + 1 + 1)) (by simp)]
  congr 1
  have h1 := sum_fin_split (k := k) (fun j => incr P Z lev (maskD k j) u)
  have h2 := Fin.sum_univ_eq_sum_range (fun j => incr P Z lev (maskB k j) u) k
  simp only [Fin.val_succ, Fin.val_castSucc]
  unfold incrIn incrBl
  rw [← h2]
  have : ∑ j : Fin k, (Elev P Z lev (maskB k j) u + Elev P Z lev (maskD k j) (u + 1)
      - Elev P Z lev (maskB k j) (u + 1) - Elev P Z lev (maskD k j) u) =
      ∑ j : Fin k, incr P Z lev (maskD k j) u - ∑ j : Fin k, incr P Z lev (maskB k j) u := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by unfold incr; ring
  rw [this, h1]

lemma conv_b (hc : LevCumulative lev) (M : ℕ) (u : Fin (M + 1)) :
    (scAux μ P Z hlaw (M + 1 + 1) lev).b u.succ = (1 / (k : ℝ)) *
      (incrIn P Z lev u + incr P Z lev (maskD k k) u - incrBl P Z lev u) := by
  rw [sc_b_succ hc (u.succ : Fin (M + 1 + 1)) (u.castSucc : Fin (M + 1 + 1)) (by simp)]
  congr 1
  have h1 := sum_fin_split_succ (k := k) (fun j => incr P Z lev (maskD k j) u)
  have h2 := Fin.sum_univ_eq_sum_range (fun j => incr P Z lev (maskB k j) u) k
  simp only [Fin.val_succ, Fin.val_castSucc]
  unfold incrIn incrBl
  rw [← h2]
  have : ∑ j : Fin k, (Elev P Z lev (maskB k j) u + Elev P Z lev (maskD k (j + 1)) (u + 1)
      - Elev P Z lev (maskB k j) (u + 1) - Elev P Z lev (maskD k (j + 1)) u) =
      ∑ j : Fin k, incr P Z lev (maskD k (j + 1)) u - ∑ j : Fin k, incr P Z lev (maskB k j) u := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by unfold incr; ring
  rw [this, h1]

/-- `H(mtup s, O, lev t)` with `O = F^k`. -/
def EOlev (f : 𝒳 → 𝒴 → Bool) (P : ProbDist Ω) (Z : Fin k → Ω → 𝒳 × 𝒴) (lev : ℕ → Ω → τ)
    (s : Mask k) (t : ℕ) : ℝ :=
  ent P (fun ω => (mtup Z s ω, ((fun j => f (Z j ω).1 (Z j ω).2), lev t ω)))

/-- Output increment `H(O | s, lev t)`. -/
def incrO (f : 𝒳 → 𝒴 → Bool) (P : ProbDist Ω) (Z : Fin k → Ω → 𝒳 × 𝒴) (lev : ℕ → Ω → τ)
    (s : Mask k) (t : ℕ) : ℝ :=
  EOlev f P Z lev s t - Elev P Z lev s t

lemma conv_hY (f : 𝒳 → 𝒴 → Bool) (hc : LevCumulative lev) (M : ℕ) :
    (k : ℝ) * (scAux μ P Z hlaw (M + 1) lev).hY f ≤
      incrO f P Z lev (maskD k 0) M
        + ∑ j ∈ Finset.range (k - 1), incrO f P Z lev (maskD k (j + 1)) M
        - ∑ j ∈ Finset.range k, incrO f P Z lev (maskB k j) M := by
  rw [sc_hY f hc (Fin.last M) (by simp)]
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  rw [← mul_assoc, mul_one_div_cancel hk, one_mul]
  have hb : ∀ j : Fin k, EFlev P Z lev f j (maskD k j) M - Elev P Z lev (maskD k j) M ≤
      incrO f P Z lev (maskD k j) M - incrO f P Z lev (maskB k j) M := fun j =>
    out_bound P Z f (lev M) j (maskD k j) (maskB k j) (maskB_inf_D j) (by simp [maskB])
      (by simp [maskB])
  refine le_trans (Finset.sum_le_sum fun j _ => hb j) ?_
  rw [Finset.sum_sub_distrib, sum_fin_split (k := k) (fun j => incrO f P Z lev (maskD k j) M),
    Fin.sum_univ_eq_sum_range (fun j => incrO f P Z lev (maskB k j) M) k]

lemma conv_hX (f : 𝒳 → 𝒴 → Bool) (hc : LevCumulative lev) (M : ℕ) :
    (k : ℝ) * (scAux μ P Z hlaw (M + 1) lev).hX f ≤
      ∑ j ∈ Finset.range (k - 1), incrO f P Z lev (maskD k (j + 1)) M
        + incrO f P Z lev (maskD k k) M
        - ∑ j ∈ Finset.range k, incrO f P Z lev (maskB k j) M := by
  rw [sc_hX f hc (Fin.last M) (by simp)]
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  rw [← mul_assoc, mul_one_div_cancel hk, one_mul]
  have hb : ∀ j : Fin k, EFlev P Z lev f j (maskD k (j + 1)) M - Elev P Z lev (maskD k (j + 1)) M ≤
      incrO f P Z lev (maskD k (j + 1)) M - incrO f P Z lev (maskB k j) M := fun j =>
    out_bound P Z f (lev M) j (maskD k (j + 1)) (maskB k j) (maskB_inf_Dsucc j) (by simp [maskB])
      (by simp [maskB])
  refine le_trans (Finset.sum_le_sum fun j _ => hb j) ?_
  rw [Finset.sum_sub_distrib, sum_fin_split_succ (k := k) (fun j => incrO f P Z lev (maskD k j) M),
    Fin.sum_univ_eq_sum_range (fun j => incrO f P Z lev (maskB k j) M) k]

/-- Telescoping over levels plus Lemma 1 (`eq:sep-submod`) with `W = (O, lev M)`. -/
lemma conv_lemma1 (f : 𝒳 → 𝒴 → Bool) (hZ : IndepFamily P Z) (c0 : τ) (h0 : ∀ ω, lev 0 ω = c0)
    (M : ℕ) :
    (∑ j ∈ Finset.range (k - 1), incrO f P Z lev (maskD k (j + 1)) M
        + ∑ u ∈ Finset.range M, incrIn P Z lev u)
      - (∑ j ∈ Finset.range k, incrO f P Z lev (maskB k j) M
        + ∑ u ∈ Finset.range M, incrBl P Z lev u)
      ≤ -(ent P (fun ω => (((fun j => f (Z j ω).1 (Z j ω).2), lev M ω), fun i => Z i ω))
          - ent P (fun ω i => Z i ω)) := by
  have tel : ∀ s : Mask k, ∑ u ∈ Finset.range M, incr P Z lev s u =
      Elev P Z lev s M - ent P (mtup Z s) := by
    intro s
    unfold incr
    rw [Finset.sum_range_sub (fun u => Elev P Z lev s u), Elev_const s 0 c0 h0]
  have swapW : ∀ s : Mask k, EOlev f P Z lev s M =
      ent P (fun ω => (((fun j => f (Z j ω).1 (Z j ω).2), lev M ω), mtup Z s ω)) := fun s =>
    ent_congr P _ _ (fun q => (q.2, q.1)) (fun q => (q.2, q.1)) (fun _ => rfl) (fun _ => rfl)
  have hI : ∑ j ∈ Finset.range (k - 1), incrO f P Z lev (maskD k (j + 1)) M
      + ∑ u ∈ Finset.range M, incrIn P Z lev u =
      ∑ j ∈ Finset.Ico 1 k, (ent P (fun ω => (((fun j => f (Z j ω).1 (Z j ω).2), lev M ω),
        mtup Z (maskD k j) ω)) - ent P (mtup Z (maskD k j))) := by
    unfold incrIn
    rw [Finset.sum_comm, ← Finset.sum_add_distrib, Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [tel, show 1 + j = j + 1 by ring, ← swapW]
    unfold incrO
    ring
  have hB : ∑ j ∈ Finset.range k, incrO f P Z lev (maskB k j) M
      + ∑ u ∈ Finset.range M, incrBl P Z lev u =
      ∑ j ∈ Finset.range k, (ent P (fun ω => (((fun j => f (Z j ω).1 (Z j ω).2), lev M ω),
        mtup Z (maskB k j) ω)) - ent P (mtup Z (maskB k j))) := by
    unfold incrBl
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [tel, ← swapW]
    unfold incrO
    ring
  rw [hI, hB]
  exact sep_submod P Z hZ (Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)) _

/-- An output that is a.s. determined by the revealed tuple and the level adds no entropy. -/
lemma incrO_zero (f : 𝒳 → 𝒴 → Bool) (s : Mask k) (M : ℕ) {γ : Type} (G : Ω → γ)
    (dec : (Fin k → Option 𝒳 × Option 𝒴) → γ) (hdec : ∀ ω, G ω = dec (mtup Z s ω))
    (g : γ × τ → (Fin k → Bool))
    (hg : ∀ ω, P.pmf ω ≠ 0 → (fun j => f (Z j ω).1 (Z j ω).2) = g (G ω, lev M ω)) :
    incrO f P Z lev s M = 0 := by
  unfold incrO EOlev Elev
  rw [ent_congr_supp P _ (fun ω => (mtup Z s ω, (g (dec (mtup Z s ω), lev M ω), lev M ω)))
    (fun ω hω => by rw [hg ω hω, hdec ω])]
  rw [ent_congr P _ (fun ω => (mtup Z s ω, lev M ω)) (fun q => (q.1, (g (dec q.1, q.2), q.2)))
    (fun q => (q.1, q.2.2)) (fun _ => rfl) (fun _ => rfl)]
  ring

/-- `k min(a_{u+1}, b_{u+1})`. -/
def cMin (P : ProbDist Ω) (Z : Fin k → Ω → 𝒳 × 𝒴) (lev : ℕ → Ω → τ) (u : ℕ) : ℝ :=
  min (incr P Z lev (maskD k 0) u + incrIn P Z lev u - incrBl P Z lev u)
    (incrIn P Z lev u + incr P Z lev (maskD k k) u - incrBl P Z lev u)

/-- `k max(a_{u+1}, b_{u+1})`. -/
def cMax (P : ProbDist Ω) (Z : Fin k → Ω → 𝒳 × 𝒴) (lev : ℕ → Ω → τ) (u : ℕ) : ℝ :=
  max (incr P Z lev (maskD k 0) u + incrIn P Z lev u - incrBl P Z lev u)
    (incrIn P Z lev u + incr P Z lev (maskD k k) u - incrBl P Z lev u)

lemma cost_sum_min (hc : LevCumulative lev) (M : ℕ) :
    ∑ t : Fin (M + 1 + 1), min ((scAux μ P Z hlaw (M + 1 + 1) lev).a t)
        ((scAux μ P Z hlaw (M + 1 + 1) lev).b t) =
      min ((scAux μ P Z hlaw (M + 1 + 1) lev).a (0 : Fin (M + 1 + 1)))
        ((scAux μ P Z hlaw (M + 1 + 1) lev).b (0 : Fin (M + 1 + 1)))
        + (1 / (k : ℝ)) * ∑ u ∈ Finset.range (M + 1), cMin P Z lev u := by
  have hpos : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
  rw [Fin.sum_univ_succ]
  congr 1
  rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun u => 1 / (k : ℝ) * cMin P Z lev u)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [conv_a hc M u, conv_b hc M u, ← mul_min_of_nonneg _ _ hpos]
  rfl

lemma cost_sum_max (hc : LevCumulative lev) (M : ℕ) :
    ∑ t : Fin (M + 1 + 1), max ((scAux μ P Z hlaw (M + 1 + 1) lev).a t)
        ((scAux μ P Z hlaw (M + 1 + 1) lev).b t) =
      max ((scAux μ P Z hlaw (M + 1 + 1) lev).a (0 : Fin (M + 1 + 1)))
        ((scAux μ P Z hlaw (M + 1 + 1) lev).b (0 : Fin (M + 1 + 1)))
        + (1 / (k : ℝ)) * ∑ u ∈ Finset.range (M + 1), cMax P Z lev u := by
  have hpos : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
  rw [Fin.sum_univ_succ]
  congr 1
  rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun u => 1 / (k : ℝ) * cMax P Z lev u)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [conv_a hc M u, conv_b hc M u, ← mul_max_of_nonneg _ _ hpos]
  rfl

end Costs

set_option maxHeartbeats 1000000 in
/-- **Entropic converse.** -/
theorem entropic_converse (f : 𝒳 → 𝒴 → Bool) (c : OutConv) (μ : ProbDist (𝒳 × 𝒴))
    (P : ProbDist Ω) (Z : Fin k → Ω → 𝒳 × 𝒴) (hZ : IndepFamily P Z)
    (hlaw : ∀ j, P.map (Z j) = μ) (S : Ω → σ) (aS bS actA actB : Fin C → Ω → Bool)
    (hA : ∀ i : Fin C, ∃ g : (Fin k → 𝒳) × (Option σ × (Fin C → Bool × Bool)) → Bool,
      ∀ ω, aS i ω = g ((fun j => (Z j ω).1), slotLev S aS bS (2 * i.val + 1) ω))
    (hB : ∀ i : Fin C, ∃ g : (Fin k → 𝒴) × (Option σ × (Fin C → Bool × Bool)) → Bool,
      ∀ ω, bS i ω = g ((fun j => (Z j ω).2), slotLev S aS bS (2 * i.val + 2) ω))
    (hactA : ∀ i : Fin C, ∃ φ : Option σ × (Fin C → Bool × Bool) → Bool,
      ∀ ω, actA i ω = φ (slotLev S aS bS (2 * i.val + 1) ω))
    (hactB : ∀ i : Fin C, ∃ φ : Option σ × (Fin C → Bool × Bool) → Bool,
      ∀ ω, actB i ω = φ (slotLev S aS bS (2 * i.val + 2) ω))
    (hsilA : ∀ i ω, actA i ω = false → aS i ω = false)
    (hsilB : ∀ i ω, actB i ω = false → bS i ω = false)
    (hexcl : ∀ i ω, actA i ω = true → actB i ω = false)
    (hOutB : ∃ g : (Fin k → 𝒴) × (Option σ × (Fin C → Bool × Bool)) → (Fin k → Bool),
      ∀ ω, P.pmf ω ≠ 0 → (fun j => f (Z j ω).1 (Z j ω).2) =
        g ((fun j => (Z j ω).2), slotLev S aS bS (2 * C + 1) ω))
    (hOutA : c = .bothLocal →
      ∃ g : (Fin k → 𝒳) × (Option σ × (Fin C → Bool × Bool)) → (Fin k → Bool),
      ∀ ω, P.pmf ω ≠ 0 → (fun j => f (Z j ω).1 (Z j ω).2) =
        g ((fun j => (Z j ω).1), slotLev S aS bS (2 * C + 1) ω)) :
    ∃ A : AuxSeq μ, (k : ℝ) * A.L f c ≤ seedInfo P Z S ∧
      (k : ℝ) * A.U f c ≤ seedInfo P Z S + C := by
  classical
  obtain ⟨ω0⟩ : Nonempty Ω := by
    by_contra h; rw [not_nonempty_iff] at h; have := P.sum_one; simp at this
  have j0 : Fin k := ⟨0, NeZero.pos k⟩
  let x0 := (Z j0 ω0).1
  let y0 := (Z j0 ω0).2
  let decX : (Fin k → Option 𝒳 × Option 𝒴) → (Fin k → 𝒳) := fun p j => ((p j).1).getD x0
  let decY : (Fin k → Option 𝒳 × Option 𝒴) → (Fin k → 𝒴) := fun p j => ((p j).2).getD y0
  have hdecX : ∀ ω, (fun j => (Z j ω).1) = decX (mtup Z (maskD k k) ω) := fun ω => by
    funext j; simp [decX, mtup, maskCoord, maskD]
  have hdecY : ∀ ω, (fun j => (Z j ω).2) = decY (mtup Z (maskD k 0) ω) := fun ω => by
    funext j; simp [decY, mtup, maskCoord, maskD]
  have hc : LevCumulative (slotLev S aS bS) := slotLev_cumulative S aS bS
  have h0 : ∀ ω, slotLev S aS bS 0 ω = (none, fun _ => (false, false)) := slotLev_zero S aS bS
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  have hk0 : (k : ℝ) ≠ 0 := hkpos.ne'
  -- shorthand
  have dnn : ∀ (s : Mask k) (u : ℕ), 0 ≤ incr P Z (slotLev S aS bS) s u := fun s u => by
    unfold incr Elev
    linarith [ent_lev_mono S aS bS P (mtup Z s) (Nat.le_succ u)]
  have dseed : ∀ s : Mask k, incr P Z (slotLev S aS bS) s 0 ≤ ent P S := fun s =>
    ent_seed_inc S aS bS P (mtup Z s)
  have dA0 : ∀ i : Fin C, incr P Z (slotLev S aS bS) (maskD k k) (2 * i.val + 1) = 0 := by
    intro i
    obtain ⟨g, hg⟩ := hA i
    unfold incr Elev
    rw [show 2 * i.val + 1 + 1 = 2 * i.val + 2 by ring]
    rw [ent_A_inc_zero S aS bS P (mtup Z (maskD k k)) (fun ω j => (Z j ω).1) decX hdecX i g hg]
    ring
  have dAle : ∀ i : Fin C, incr P Z (slotLev S aS bS) (maskD k 0) (2 * i.val + 1) ≤
      (P.map (actA i)).pmf true := by
    intro i
    obtain ⟨φ, hφ⟩ := hactA i
    unfold incr Elev
    rw [show 2 * i.val + 1 + 1 = 2 * i.val + 2 by ring]
    exact ent_A_inc_le S aS bS P (mtup Z (maskD k 0)) i (actA i) φ hφ (hsilA i)
  have dB0 : ∀ i : Fin C, incr P Z (slotLev S aS bS) (maskD k 0) (2 * i.val + 2) = 0 := by
    intro i
    obtain ⟨g, hg⟩ := hB i
    unfold incr Elev
    rw [show 2 * i.val + 2 + 1 = 2 * i.val + 3 by ring]
    rw [ent_B_inc_zero S aS bS P (mtup Z (maskD k 0)) (fun ω j => (Z j ω).2) decY hdecY i g hg]
    ring
  have dBle : ∀ i : Fin C, incr P Z (slotLev S aS bS) (maskD k k) (2 * i.val + 2) ≤
      (P.map (actB i)).pmf true := by
    intro i
    obtain ⟨φ, hφ⟩ := hactB i
    unfold incr Elev
    rw [show 2 * i.val + 2 + 1 = 2 * i.val + 3 by ring]
    exact ent_B_inc_le S aS bS P (mtup Z (maskD k k)) i (actB i) φ hφ (hsilB i)
  -- output charge
  set OI := ∑ j ∈ Finset.range (k - 1),
    incrO f P Z (slotLev S aS bS) (maskD k (j + 1)) (2 * C + 1) with hOI
  set OB := ∑ j ∈ Finset.range k, incrO f P Z (slotLev S aS bS) (maskB k j) (2 * C + 1) with hOB
  have hh : (k : ℝ) * (scAux μ P Z hlaw (2 * C + 1 + 1) (slotLev S aS bS)).h f c ≤ OI - OB := by
    have hYb := conv_hY (μ := μ) (hlaw := hlaw) f hc (2 * C + 1)
    obtain ⟨gB, hgB⟩ := hOutB
    have hz : incrO f P Z (slotLev S aS bS) (maskD k 0) (2 * C + 1) = 0 :=
      incrO_zero f (maskD k 0) (2 * C + 1) _ decY hdecY gB hgB
    rw [hz] at hYb
    cases c with
    | bobOnly =>
      show (k : ℝ) * (scAux μ P Z hlaw (2 * C + 1 + 1) (slotLev S aS bS)).hY f ≤ OI - OB
      linarith
    | bothLocal =>
      obtain ⟨gA, hgA⟩ := hOutA rfl
      have hXb := conv_hX (μ := μ) (hlaw := hlaw) f hc (2 * C + 1)
      have hz' : incrO f P Z (slotLev S aS bS) (maskD k k) (2 * C + 1) = 0 :=
        incrO_zero f (maskD k k) (2 * C + 1) _ decX hdecX gA hgA
      rw [hz'] at hXb
      show (k : ℝ) * max ((scAux μ P Z hlaw (2 * C + 1 + 1) (slotLev S aS bS)).hY f)
        ((scAux μ P Z hlaw (2 * C + 1 + 1) (slotLev S aS bS)).hX f) ≤ OI - OB
      rw [mul_max_of_nonneg _ _ hkpos.le]
      exact max_le (by linarith) (by linarith)
  -- Lemma 1 and the seed
  have hL1 := conv_lemma1 (P := P) (Z := Z) (lev := slotLev S aS bS) f hZ _ h0 (2 * C + 1)
  have hSW : ent P (fun ω => (S ω, fun i => Z i ω)) ≤
      ent P (fun ω => (((fun j => f (Z j ω).1 (Z j ω).2), slotLev S aS bS (2 * C + 1) ω),
        fun i => Z i ω)) := by
    have hinj : Function.Injective (fun q : σ × (Fin k → 𝒳 × 𝒴) => ((some q.1 : Option σ), q.2)) := by
      intro a b h; simp only [Prod.mk.injEq, Option.some.injEq] at h; exact Prod.ext h.1 h.2
    rw [← ent_comp_injective P (fun ω => (S ω, fun i => Z i ω)) _ hinj]
    exact ent_le_of_eq_comp P _ _ (fun q => (q.1.2.1, q.2))
      (fun ω => by simp [slotLev])
  -- assembling the sums
  set X : ℕ → ℝ := fun u => incrIn P Z (slotLev S aS bS) u - incrBl P Z (slotLev S aS bS) u with hX
  have hsplitX : ∑ u ∈ Finset.range (2 * C + 1), X u =
      X 0 + ∑ i : Fin C, (X (2 * i.val + 1) + X (2 * i.val + 1 + 1)) := by
    rw [Finset.sum_range_succ', sum_range_two_mul (fun u => X (u + 1)) C, Finset.sum_range]
    ring
  have hsplitMin : ∑ u ∈ Finset.range (2 * C + 1), cMin P Z (slotLev S aS bS) u =
      cMin P Z (slotLev S aS bS) 0 + ∑ i : Fin C, (cMin P Z (slotLev S aS bS) (2 * i.val + 1) + cMin P Z (slotLev S aS bS) (2 * i.val + 1 + 1)) := by
    rw [Finset.sum_range_succ', sum_range_two_mul (fun u => cMin P Z (slotLev S aS bS) (u + 1)) C, Finset.sum_range]
    ring
  have hsplitMax : ∑ u ∈ Finset.range (2 * C + 1), cMax P Z (slotLev S aS bS) u =
      cMax P Z (slotLev S aS bS) 0 + ∑ i : Fin C, (cMax P Z (slotLev S aS bS) (2 * i.val + 1) + cMax P Z (slotLev S aS bS) (2 * i.val + 1 + 1)) := by
    rw [Finset.sum_range_succ', sum_range_two_mul (fun u => cMax P Z (slotLev S aS bS) (u + 1)) C, Finset.sum_range]
    ring
  have hXI : ∑ u ∈ Finset.range (2 * C + 1), X u =
      ∑ u ∈ Finset.range (2 * C + 1), incrIn P Z (slotLev S aS bS) u - ∑ u ∈ Finset.range (2 * C + 1), incrBl P Z (slotLev S aS bS) u := by
    rw [← Finset.sum_sub_distrib]
  have hmin0 : cMin P Z (slotLev S aS bS) 0 ≤ X 0 + ent P S := by
    unfold cMin; simp only [hX]; linarith [min_le_left (incr P Z (slotLev S aS bS) (maskD k 0) 0 + incrIn P Z (slotLev S aS bS) 0 - incrBl P Z (slotLev S aS bS) 0)
      (incrIn P Z (slotLev S aS bS) 0 + incr P Z (slotLev S aS bS) (maskD k k) 0 - incrBl P Z (slotLev S aS bS) 0), dseed (maskD k 0)]
  have hmax0 : cMax P Z (slotLev S aS bS) 0 ≤ X 0 + ent P S := by
    unfold cMax; simp only [hX]
    exact max_le (by linarith [dseed (maskD k 0)]) (by linarith [dseed (maskD k k)])
  have hminA : ∀ i : Fin C, cMin P Z (slotLev S aS bS) (2 * i.val + 1) = X (2 * i.val + 1) := by
    intro i; unfold cMin; simp only [hX]; rw [dA0 i]
    have := dnn (maskD k 0) (2 * i.val + 1)
    rw [min_eq_right (by linarith)]; ring
  have hminB : ∀ i : Fin C, cMin P Z (slotLev S aS bS) (2 * i.val + 1 + 1) = X (2 * i.val + 1 + 1) := by
    intro i; unfold cMin; simp only [hX]; rw [dB0 i]
    have := dnn (maskD k k) (2 * i.val + 1 + 1)
    rw [min_eq_left (by linarith)]; ring
  have hmaxA : ∀ i : Fin C, cMax P Z (slotLev S aS bS) (2 * i.val + 1) ≤ X (2 * i.val + 1) + (P.map (actA i)).pmf true := by
    intro i; unfold cMax; simp only [hX]; rw [dA0 i]
    have := dAle i
    exact max_le (by linarith) (by linarith [(P.map (actA i)).nonneg true])
  have hmaxB : ∀ i : Fin C, cMax P Z (slotLev S aS bS) (2 * i.val + 1 + 1) ≤
      X (2 * i.val + 1 + 1) + (P.map (actB i)).pmf true := by
    intro i; unfold cMax; simp only [hX]; rw [dB0 i]
    have := dBle i
    exact max_le (by linarith [(P.map (actB i)).nonneg true]) (by linarith)
  have hbits : ∑ i : Fin C, ((P.map (actA i)).pmf true + (P.map (actB i)).pmf true) ≤ C := by
    calc ∑ i : Fin C, ((P.map (actA i)).pmf true + (P.map (actB i)).pmf true)
        ≤ ∑ _i : Fin C, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => pmf_true_add_le P (actA i) (actB i) (hexcl i)
      _ = C := by simp
  have ha0 : (scAux μ P Z hlaw (2 * C + 1 + 1) (slotLev S aS bS)).a (0 : Fin (2 * C + 1 + 1)) = 0 :=
    sc_a_zero hZ _ h0 _ rfl
  have hb0 : (scAux μ P Z hlaw (2 * C + 1 + 1) (slotLev S aS bS)).b (0 : Fin (2 * C + 1 + 1)) = 0 :=
    sc_b_zero hZ _ h0 _ rfl
  have hsumMin := cost_sum_min (μ := μ) (P := P) (Z := Z) (hlaw := hlaw) hc (2 * C)
  have hsumMax := cost_sum_max (μ := μ) (P := P) (Z := Z) (hlaw := hlaw) hc (2 * C)
  rw [ha0, hb0, min_self] at hsumMin
  rw [ha0, hb0, max_self] at hsumMax
  have hcore : OI - OB + (X 0 + ent P S) + ∑ i : Fin C, (X (2 * i.val + 1) + X (2 * i.val + 1 + 1))
      ≤ seedInfo P Z S := by
    have e : OI - OB + (X 0 + ent P S) + ∑ i : Fin C, (X (2 * i.val + 1) + X (2 * i.val + 1 + 1)) =
        ent P S + ((OI + ∑ u ∈ Finset.range (2 * C + 1), incrIn P Z (slotLev S aS bS) u)
          - (OB + ∑ u ∈ Finset.range (2 * C + 1), incrBl P Z (slotLev S aS bS) u)) := by
      linarith [hsplitX, hXI]
    rw [e]
    unfold seedInfo
    linarith
  refine ⟨scAux μ P Z hlaw (2 * C + 1 + 1) (slotLev S aS bS), ?_, ?_⟩
  · have eL : (scAux μ P Z hlaw (2 * C + 1 + 1) (slotLev S aS bS)).L f c =
        (scAux μ P Z hlaw (2 * C + 1 + 1) (slotLev S aS bS)).h f c +
          ∑ t : Fin (2 * C + 1 + 1), min ((scAux μ P Z hlaw (2 * C + 1 + 1) (slotLev S aS bS)).a t)
            ((scAux μ P Z hlaw (2 * C + 1 + 1) (slotLev S aS bS)).b t) := rfl
    rw [eL, hsumMin, hsplitMin]
    have hS : ∑ i : Fin C, (cMin P Z (slotLev S aS bS) (2 * i.val + 1) + cMin P Z (slotLev S aS bS) (2 * i.val + 1 + 1)) =
        ∑ i : Fin C, (X (2 * i.val + 1) + X (2 * i.val + 1 + 1)) :=
      Finset.sum_congr rfl fun i _ => by rw [hminA i, hminB i]
    rw [hS, k_mul_aux _ _ _ hk0]
    linarith
  · have eU : (scAux μ P Z hlaw (2 * C + 1 + 1) (slotLev S aS bS)).U f c =
        (scAux μ P Z hlaw (2 * C + 1 + 1) (slotLev S aS bS)).h f c +
          ∑ t : Fin (2 * C + 1 + 1), max ((scAux μ P Z hlaw (2 * C + 1 + 1) (slotLev S aS bS)).a t)
            ((scAux μ P Z hlaw (2 * C + 1 + 1) (slotLev S aS bS)).b t) := rfl
    rw [eU, hsumMax, hsplitMax]
    have hS : ∑ i : Fin C, (cMax P Z (slotLev S aS bS) (2 * i.val + 1) + cMax P Z (slotLev S aS bS) (2 * i.val + 1 + 1)) ≤
        ∑ i : Fin C, (X (2 * i.val + 1) + X (2 * i.val + 1 + 1)) +
          ∑ i : Fin C, ((P.map (actA i)).pmf true + (P.map (actB i)).pmf true) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => by linarith [hmaxA i, hmaxB i]
    rw [k_mul_aux _ _ _ hk0]
    linarith

end

end InfoTheory.PaperProofs.CommunicationDirectProductDuality
