import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.ColorHash
import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.CitedInputs
import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.SProt

/-! Theorem 1, Part 2, the protocol for a fixed joint type (Section III, proof of Part 2).

Fix a joint `k`-type, given as the empirical law of a sequence `τ ∈ (𝒳 × 𝒴 × β^m)^k`, and an
input `(x, y)` whose joint type is the `(𝒳 × 𝒴)`-marginal of `τ`. The players hold a common state
`s ∈ ((Option β)^m)^k` (the agreed prefix `v^k_{<t}`, unset coordinates `none`). At step `t` the
speaker (Alice if `a_t ≥ b_t`, Bob otherwise) runs the color-hashing step of Lemma 2 with
`ℓ_t = ⌊k r_t⌋` bits on the conditional type classes `A`, `B`, `G ⊆ A ∩ B`; the sizes of these
classes come from the cited Csiszár–Körner Lemma 2.5. At the end each player outputs the first
string, under a public uniform ordering, of its conditional type class of `F^k`. -/

namespace InfoTheory.PaperProofs.CommunicationDirectProductDuality

open InfoTheory InfoTheory.Bridge

noncomputable section

variable {𝒳 𝒴 : Type} [Fintype 𝒳] [Fintype 𝒴] [DecidableEq 𝒳] [DecidableEq 𝒴]
variable {k : ℕ} [NeZero k] {m : ℕ} {β : Type} [Fintype β] [DecidableEq β]


/-- Keep the coordinates `u < t`. -/
def mk (t : ℕ) (w : Fin m → Option β) : Fin m → Option β :=
  fun u => if (u : ℕ) < t then w u else none

/-- A full value, as an optional vector. -/
def opt (v : Fin m → β) : Fin m → Option β := fun u => some (v u)

lemma mk_succ_update (t : Fin m) (w : Fin m → Option β) (b : Option β) :
    mk ((t : ℕ) + 1) (Function.update w t b) = Function.update (mk t w) t b := by
  funext u
  by_cases hu : u = t
  · subst hu; simp [mk]
  · have hu' : (u : ℕ) ≠ t := fun h => hu (Fin.ext h)
    simp only [mk, Function.update_of_ne hu]
    by_cases h1 : (u : ℕ) < t
    · simp [h1, show (u : ℕ) < t + 1 by omega]
    · simp [h1, show ¬ (u : ℕ) < t + 1 by omega]

lemma mk_succ_opt (t : Fin m) (v : Fin m → β) :
    mk ((t : ℕ) + 1) (opt v) = Function.update (mk t (opt v)) t (some (v t)) := by
  rw [← mk_succ_update]
  congr 1
  funext u
  by_cases hu : u = t
  · subst hu; simp [opt]
  · simp [Function.update_of_ne hu]

lemma mk_m (w : Fin m → Option β) : mk m w = w := by
  funext u; simp [mk, u.2]

lemma mk_zero (w : Fin m → Option β) : mk 0 w = fun _ => none := by
  funext u; simp [mk]

lemma opt_injective : Function.Injective (opt : (Fin m → β) → Fin m → Option β) := by
  intro v v' h; funext u; exact Option.some_injective _ (congrFun h u)

lemma mem_shell {A B : Type} [Fintype B] {a : Fin k → A} {w : Fin k → A × B} {b : Fin k → B} :
    b ∈ shell a w ↔ cnt (fun i => (a i, b i)) = cnt w := by
  classical
  simp [shell]

lemma shell_map {A A' B : Type} [Fintype A] [Fintype B] (g : A → A') {a : Fin k → A}
    {w : Fin k → A × B} {b : Fin k → B} (h : b ∈ shell a w) :
    b ∈ shell (fun i => g (a i)) (fun i => (g (w i).1, (w i).2)) := by
  rw [mem_shell] at h ⊢
  exact cnt_map_eq h (fun p => (g p.1, p.2))

/-! ### The data of a joint type -/

section Tau

variable (τ : Fin k → 𝒳 × 𝒴 × (Fin m → β))

/-- The auxiliary sequence of the joint type `τ`: its costs are those of the empirical law. -/
def tauSeq : AuxSeq ((unif k).map fun i => ((τ i).1, (τ i).2.1)) where
  Ω := Fin k
  P := unif k
  X := fun i => (τ i).1
  Y := fun i => (τ i).2.1
  law := rfl
  m := m
  β := β
  V := fun u i => (τ i).2.2 u

/-- The masked prefix of `τ` at level `t`. -/
def Ms (t : ℕ) (i : Fin k) : Fin m → Option β := mk t (opt (τ i).2.2)

/-- The common state has the joint type of the level-`t` prefix of `τ`. -/
def Good (t : ℕ) (x : Fin k → 𝒳) (y : Fin k → 𝒴) (s : Fin k → Fin m → Option β) : Prop :=
  cnt (fun i => ((x i, y i), mk t (s i))) = cnt (fun i => (((τ i).1, (τ i).2.1), Ms τ t i))

/-- Alice's conditional type class at step `t`. -/
def clsA (t : Fin m) (x : Fin k → 𝒳) (s : Fin k → Fin m → Option β) : Finset (Fin k → β) :=
  shell (fun i => (x i, mk t (s i))) (fun i => (((τ i).1, Ms τ t i), (τ i).2.2 t))

/-- Bob's conditional type class at step `t`. -/
def clsB (t : Fin m) (y : Fin k → 𝒴) (s : Fin k → Fin m → Option β) : Finset (Fin k → β) :=
  shell (fun i => (y i, mk t (s i))) (fun i => (((τ i).2.1, Ms τ t i), (τ i).2.2 t))

/-- The joint conditional type class at step `t`. -/
def clsG (t : Fin m) (x : Fin k → 𝒳) (y : Fin k → 𝒴) (s : Fin k → Fin m → Option β) :
    Finset (Fin k → β) :=
  shell (fun i => ((x i, y i), mk t (s i))) (fun i => ((((τ i).1, (τ i).2.1), Ms τ t i), (τ i).2.2 t))

lemma setG_sub_A (t : Fin m) (x : Fin k → 𝒳) (y : Fin k → 𝒴) (s) : clsG τ t x y s ⊆ clsA τ t x s :=
  fun _ h => shell_map (fun p : (𝒳 × 𝒴) × (Fin m → Option β) => (p.1.1, p.2)) h

lemma setG_sub_B (t : Fin m) (x : Fin k → 𝒳) (y : Fin k → 𝒴) (s) : clsG τ t x y s ⊆ clsB τ t y s :=
  fun _ h => shell_map (fun p : (𝒳 × 𝒴) × (Fin m → Option β) => (p.1.2, p.2)) h

/-- Setting coordinate `t` of the state. -/
def upd (t : Fin m) (s : Fin k → Fin m → Option β) (v : Fin k → β) : Fin k → Fin m → Option β :=
  fun i => Function.update (s i) t (some (v i))

lemma good_upd (t : Fin m) (x : Fin k → 𝒳) (y : Fin k → 𝒴) (s) {v : Fin k → β}
    (hv : v ∈ clsG τ t x y s) : Good τ ((t : ℕ) + 1) x y (upd t s v) := by
  rw [clsG, mem_shell] at hv
  have := cnt_map_eq hv (fun p : ((𝒳 × 𝒴) × (Fin m → Option β)) × β =>
    (p.1.1, Function.update p.1.2 t (some p.2)))
  unfold Good upd Ms
  simp only [mk_succ_update, mk_succ_opt]
  exact this

/-- Default element of `β^k` used when a set is empty. -/
def dflt (t : Fin m) : Fin k → β := fun i => (τ i).2.2 t

/-- One step of the protocol (Alice speaks iff `spk`). -/
def rnd (spk : Bool) (ℓ : ℕ) (t : Fin m) :
    SProt ((Fin k → 𝒳) × (Fin k → Fin m → Option β)) ((Fin k → 𝒴) × (Fin k → Fin m → Option β))
      (Fin k → Fin m → Option β) where
  σ := HSeed (Fin k → β) ℓ
  law := ProbDist.uniform
  tree := fun j => if spk then
      DTree.sendA ℓ (fun xs => j.2 (hashA j (clsA τ t xs.1 xs.2) (dflt τ t)))
        (fun msg => DTree.leaf (fun xs => upd t xs.2 (hashA j (clsA τ t xs.1 xs.2) (dflt τ t)))
          (fun ys => upd t ys.2 (hashB j (clsB τ t ys.1 ys.2) msg (dflt τ t))))
    else
      DTree.sendB ℓ (fun ys => j.2 (hashA j (clsB τ t ys.1 ys.2) (dflt τ t)))
        (fun msg => DTree.leaf (fun xs => upd t xs.2 (hashB j (clsA τ t xs.1 xs.2) msg (dflt τ t)))
          (fun ys => upd t ys.2 (hashA j (clsB τ t ys.1 ys.2) (dflt τ t))))

lemma rnd_depth (spk : Bool) (ℓ : ℕ) (t : Fin m) : (rnd τ spk ℓ t).DepthLe ℓ := by
  intro j
  cases spk
  · exact (DTree.depth_sendB ℓ _ _ 0 (fun _ => le_rfl)).trans (by simp)
  · exact (DTree.depth_sendA ℓ _ _ 0 (fun _ => le_rfl)).trans (by simp)

/-- The good event after a step. -/
def GoodPair (t : ℕ) (x : Fin k → 𝒳) (y : Fin k → 𝒴)
    (p : (Fin k → Fin m → Option β) × (Fin k → Fin m → Option β)) : Prop :=
  p.1 = p.2 ∧ Good τ t x y p.1

/-- Combinatorial bound for one step (Lemma 2 applied to the conditional type classes). -/
lemma rnd_prob_A (ℓ : ℕ) (t : Fin m) (x : Fin k → 𝒳) (y : Fin k → 𝒴) (s)
    (hG : (clsG τ t x y s).Nonempty) :
    ((clsG τ t x y s).card : ℝ) / ((clsA τ t x s).card + (2 : ℝ) ^ (-(ℓ : ℝ)) * (clsB τ t y s).card)
      ≤ (rnd τ true ℓ t).prob (x, s) (y, s) (GoodPair τ ((t : ℕ) + 1) x y) := by
  classical
  refine le_trans (color_hash' (setG_sub_A τ t x y s) (setG_sub_B τ t x y s) hG ℓ (dflt τ t)) ?_
  unfold rnd
  rw [SProt.prob_uniform]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Nat.cast_le.mpr (Finset.card_le_card fun j hj => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  simp only [if_true, DTree.run_sendA, DTree.run]
  refine ⟨by rw [← hj.1], ?_⟩
  exact good_upd τ t x y s hj.2

lemma rnd_prob_B (ℓ : ℕ) (t : Fin m) (x : Fin k → 𝒳) (y : Fin k → 𝒴) (s)
    (hG : (clsG τ t x y s).Nonempty) :
    ((clsG τ t x y s).card : ℝ) / ((clsB τ t y s).card + (2 : ℝ) ^ (-(ℓ : ℝ)) * (clsA τ t x s).card)
      ≤ (rnd τ false ℓ t).prob (x, s) (y, s) (GoodPair τ ((t : ℕ) + 1) x y) := by
  classical
  refine le_trans (color_hash' (setG_sub_B τ t x y s) (setG_sub_A τ t x y s) hG ℓ (dflt τ t)) ?_
  unfold rnd
  rw [SProt.prob_uniform]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Nat.cast_le.mpr (Finset.card_le_card fun j hj => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  simp only [Bool.false_eq_true, if_false, DTree.run_sendB, DTree.run]
  refine ⟨by rw [← hj.1], ?_⟩
  rw [← hj.1]
  exact good_upd τ t x y s hj.2

/-! ### Entropies of the conditional type classes -/

/-- Alice's class entropy `H(V_t | X, V_{<t})`. -/
def HA (t : Fin m) : ℝ := shellEnt k (fun i => (((τ i).1, Ms τ t i), (τ i).2.2 t))
/-- Bob's class entropy `H(V_t | Y, V_{<t})`. -/
def HB (t : Fin m) : ℝ := shellEnt k (fun i => (((τ i).2.1, Ms τ t i), (τ i).2.2 t))
/-- The joint class entropy `H(V_t | X, Y, V_{<t})`. -/
def HG (t : Fin m) : ℝ :=
  shellEnt k (fun i => ((((τ i).1, (τ i).2.1), Ms τ t i), (τ i).2.2 t))

/-- The prefix `V_{<t}` and its mask determine each other. -/
lemma ent_pre_mk (t : Fin m) {δ : Type} [Fintype δ] (F : Fin k → δ) :
    ent (unif k) (fun i => (F i, (tauSeq τ).pre t i)) = ent (unif k) (fun i => (F i, Ms τ t i)) := by
  refine ent_congr (unif k) _ _
    (fun p => (p.1, fun u : Fin t => (p.2 ⟨u, lt_trans u.2 t.2⟩).getD ((τ 0).2.2 t)))
    (fun p => (p.1, fun u => if h : (u : ℕ) < t then some (p.2 ⟨u, h⟩) else none))
    (fun i => ?_) (fun i => ?_)
  · refine Prod.ext rfl (funext fun u => ?_)
    simp [Ms, mk, opt, u.2, tauSeq, AuxSeq.pre]
  · refine Prod.ext rfl (funext fun u => ?_)
    by_cases h : (u : ℕ) < t
    · simp [Ms, mk, opt, h, tauSeq, AuxSeq.pre]
    · simp [Ms, mk, h]

lemma a_eq (t : Fin m) : (tauSeq τ).a t = HB τ t - HG τ t := by
  have hA : (tauSeq τ).a t = condMutualInfo ((unif k).map fun i =>
      ((τ i).1, (τ i).2.2 t, ((τ i).2.1, (tauSeq τ).pre t i))) := rfl
  have hB : HB τ t = condEntropy ((unif k).map fun i =>
      ((τ i).2.2 t, ((τ i).2.1, Ms τ t i))) := rfl
  have hG : HG τ t = condEntropy ((unif k).map fun i =>
      ((τ i).2.2 t, (((τ i).1, (τ i).2.1), Ms τ t i))) := rfl
  rw [hA, hB, hG, condMutualInfo_map, condEntropy_map, condEntropy_map]
  have e1 := ent_pre_mk τ t (fun i => ((τ i).1, (τ i).2.1))
  have e2 := ent_pre_mk τ t (fun i => ((τ i).2.2 t, (τ i).2.1))
  have e3 := ent_pre_mk τ t (fun i => ((τ i).1, (τ i).2.2 t, (τ i).2.1))
  have e4 := ent_pre_mk τ t (fun i => (τ i).2.1)
  have r1 := ent_congr (unif k) (fun i => ((τ i).1, ((τ i).2.1, (tauSeq τ).pre t i)))
    (fun i => (((τ i).1, (τ i).2.1), (tauSeq τ).pre t i)) (fun p => (p.1.1, (p.1.2, p.2)))
    (fun p => ((p.1, p.2.1), p.2.2)) (fun _ => rfl) (fun _ => rfl)
  have r2 := ent_congr (unif k) (fun i => ((τ i).2.2 t, ((τ i).2.1, (tauSeq τ).pre t i)))
    (fun i => (((τ i).2.2 t, (τ i).2.1), (tauSeq τ).pre t i)) (fun p => (p.1.1, (p.1.2, p.2)))
    (fun p => ((p.1, p.2.1), p.2.2)) (fun _ => rfl) (fun _ => rfl)
  have r2' := ent_congr (unif k) (fun i => ((τ i).2.2 t, ((τ i).2.1, Ms τ t i)))
    (fun i => (((τ i).2.2 t, (τ i).2.1), Ms τ t i)) (fun p => (p.1.1, (p.1.2, p.2)))
    (fun p => ((p.1, p.2.1), p.2.2)) (fun _ => rfl) (fun _ => rfl)
  have r3 := ent_congr (unif k)
    (fun i => ((τ i).1, (τ i).2.2 t, ((τ i).2.1, (tauSeq τ).pre t i)))
    (fun i => (((τ i).1, (τ i).2.2 t, (τ i).2.1), (tauSeq τ).pre t i))
    (fun p => (p.1.1, p.1.2.1, (p.1.2.2, p.2)))
    (fun p => ((p.1, p.2.1, p.2.2.1), p.2.2.2)) (fun _ => rfl) (fun _ => rfl)
  have r3' := ent_congr (unif k)
    (fun i => ((τ i).2.2 t, (((τ i).1, (τ i).2.1), Ms τ t i)))
    (fun i => (((τ i).1, (τ i).2.2 t, (τ i).2.1), Ms τ t i))
    (fun p => (p.1.2.1, ((p.1.1, p.1.2.2), p.2)))
    (fun p => ((p.2.1.1, p.1, p.2.1.2), p.2.2)) (fun _ => rfl) (fun _ => rfl)
  have r4 := ent_congr (unif k) (fun i => ((τ i).2.1, (tauSeq τ).pre t i))
    (fun i => ((τ i).2.1, (tauSeq τ).pre t i)) id id (fun _ => rfl) (fun _ => rfl)
  beta_reduce at e1 e2 e3 e4 r1 r2 r3 r2' r3' r4 ⊢
  linarith

lemma b_eq (t : Fin m) : (tauSeq τ).b t = HA τ t - HG τ t := by
  have hA : (tauSeq τ).b t = condMutualInfo ((unif k).map fun i =>
      ((τ i).2.1, (τ i).2.2 t, ((τ i).1, (tauSeq τ).pre t i))) := rfl
  have hB : HA τ t = condEntropy ((unif k).map fun i =>
      ((τ i).2.2 t, ((τ i).1, Ms τ t i))) := rfl
  have hG : HG τ t = condEntropy ((unif k).map fun i =>
      ((τ i).2.2 t, (((τ i).1, (τ i).2.1), Ms τ t i))) := rfl
  rw [hA, hB, hG, condMutualInfo_map, condEntropy_map, condEntropy_map]
  have e1 := ent_pre_mk τ t (fun i => ((τ i).2.1, (τ i).1))
  have e2 := ent_pre_mk τ t (fun i => ((τ i).2.2 t, (τ i).1))
  have e3 := ent_pre_mk τ t (fun i => ((τ i).2.1, (τ i).2.2 t, (τ i).1))
  have e4 := ent_pre_mk τ t (fun i => (τ i).1)
  have r1 := ent_congr (unif k) (fun i => ((τ i).2.1, ((τ i).1, (tauSeq τ).pre t i)))
    (fun i => (((τ i).2.1, (τ i).1), (tauSeq τ).pre t i)) (fun p => (p.1.1, (p.1.2, p.2)))
    (fun p => ((p.1, p.2.1), p.2.2)) (fun _ => rfl) (fun _ => rfl)
  have r1' := ent_congr (unif k) (fun i => (((τ i).2.1, (τ i).1), Ms τ t i))
    (fun i => (((τ i).1, (τ i).2.1), Ms τ t i)) (fun p => ((p.1.2, p.1.1), p.2))
    (fun p => ((p.1.2, p.1.1), p.2)) (fun _ => rfl) (fun _ => rfl)
  have r2 := ent_congr (unif k) (fun i => ((τ i).2.2 t, ((τ i).1, (tauSeq τ).pre t i)))
    (fun i => (((τ i).2.2 t, (τ i).1), (tauSeq τ).pre t i)) (fun p => (p.1.1, (p.1.2, p.2)))
    (fun p => ((p.1, p.2.1), p.2.2)) (fun _ => rfl) (fun _ => rfl)
  have r2' := ent_congr (unif k) (fun i => ((τ i).2.2 t, ((τ i).1, Ms τ t i)))
    (fun i => (((τ i).2.2 t, (τ i).1), Ms τ t i)) (fun p => (p.1.1, (p.1.2, p.2)))
    (fun p => ((p.1, p.2.1), p.2.2)) (fun _ => rfl) (fun _ => rfl)
  have r3 := ent_congr (unif k)
    (fun i => ((τ i).2.1, (τ i).2.2 t, ((τ i).1, (tauSeq τ).pre t i)))
    (fun i => (((τ i).2.1, (τ i).2.2 t, (τ i).1), (tauSeq τ).pre t i))
    (fun p => (p.1.1, p.1.2.1, (p.1.2.2, p.2)))
    (fun p => ((p.1, p.2.1, p.2.2.1), p.2.2.2)) (fun _ => rfl) (fun _ => rfl)
  have r3' := ent_congr (unif k)
    (fun i => ((τ i).2.2 t, (((τ i).1, (τ i).2.1), Ms τ t i)))
    (fun i => (((τ i).2.1, (τ i).2.2 t, (τ i).1), Ms τ t i))
    (fun p => (p.1.2.1, ((p.1.2.2, p.1.1), p.2)))
    (fun p => ((p.2.1.2, p.1, p.2.1.1), p.2.2)) (fun _ => rfl) (fun _ => rfl)
  have r4 := ent_congr (unif k) (fun i => ((τ i).1, (tauSeq τ).pre t i))
    (fun i => ((τ i).1, (tauSeq τ).pre t i)) id id (fun _ => rfl) (fun _ => rfl)
  beta_reduce at e1 e2 e3 e4 r1 r1' r2 r3 r2' r3' r4 ⊢
  linarith

/-! ### Real-variable bound for one step -/

lemma step_arith {K HGv a b r : ℝ} {kk : ℝ} {ℓ : ℕ} (hK : 0 < K) (hkk : 0 ≤ kk)
    (hab : b ≤ a - r) (hℓ : kk * r - 1 ≤ ℓ) {cA cB cG : ℝ} (hcA : 0 < cA) (hcB : 0 ≤ cB)
    (hA : cA ≤ 2 ^ (kk * (HGv + b))) (hB : cB ≤ 2 ^ (kk * (HGv + a)))
    (hG : (2 : ℝ) ^ (kk * HGv) ≤ K * cG) :
    1 / (3 * K) * (2 : ℝ) ^ (-(kk * (a - r))) ≤ cG / (cA + (2 : ℝ) ^ (-(ℓ : ℝ)) * cB) := by
  set E := (2 : ℝ) ^ (kk * HGv) with hE
  have hE0 : 0 < E := by positivity
  set W := (2 : ℝ) ^ (kk * (a - r)) with hW
  have hW0 : 0 < W := by positivity
  have h2l : (2 : ℝ) ^ (-(ℓ : ℝ)) ≤ 2 * (2 : ℝ) ^ (-(kk * r)) := by
    have : (2 : ℝ) * (2 : ℝ) ^ (-(kk * r)) = (2 : ℝ) ^ (1 - kk * r) := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_one, Real.rpow_neg (by norm_num)]; ring
    rw [this]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hAb : cA ≤ E * W := by
    refine hA.trans ?_
    rw [hE, hW, ← Real.rpow_add (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have hBb : (2 : ℝ) ^ (-(kk * r)) * cB ≤ E * W := by
    calc (2 : ℝ) ^ (-(kk * r)) * cB ≤ (2 : ℝ) ^ (-(kk * r)) * 2 ^ (kk * (HGv + a)) :=
          mul_le_mul_of_nonneg_left hB (by positivity)
      _ = E * W := by
          rw [hE, hW, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; ring_nf
  have hden : cA + (2 : ℝ) ^ (-(ℓ : ℝ)) * cB ≤ 3 * (E * W) := by
    have : (2 : ℝ) ^ (-(ℓ : ℝ)) * cB ≤ 2 * ((2 : ℝ) ^ (-(kk * r)) * cB) := by
      have := mul_le_mul_of_nonneg_right h2l hcB; linarith
    linarith
  have hden0 : 0 < cA + (2 : ℝ) ^ (-(ℓ : ℝ)) * cB := by positivity
  have hcG : E / K ≤ cG := by rw [div_le_iff₀ hK]; linarith
  rw [Real.rpow_neg (by norm_num), ← hW]
  calc 1 / (3 * K) * W⁻¹ = (E / K) / (3 * (E * W)) := by field_simp
    _ ≤ cG / (3 * (E * W)) := div_le_div_of_nonneg_right hcG (by positivity)
    _ ≤ cG / (cA + (2 : ℝ) ^ (-(ℓ : ℝ)) * cB) :=
        div_le_div_of_nonneg_left ((div_nonneg hE0.le hK.le).trans hcG) hden0 hden

end Tau

end

end InfoTheory.PaperProofs.CommunicationDirectProductDuality
