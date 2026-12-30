import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.NoiseProduct
import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.CircuitModel

/-!
# Composition of Noisy Circuits

`appendC A B μ` runs `A`, then `B` with its primary inputs read from the wires `μ` of `A`. Outputs, depth
and fan-out of the composed circuit are computed from those of the parts, and independent replicas give
the multilinear composition rule `ach_comp`.
-/

open scoped BigOperators
open InfoTheory
open InfoTheory.Problems.VonNeumannNoisyCircuitThreshold

namespace InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

/-- The wire of the composed circuit that carries wire `w` of the second circuit. -/
def embW {n m GA GB : ℕ} (μ : Fin m → Fin (n + GA)) (w : Fin (m + GB)) : Fin (n + (GA + GB)) :=
  if h : w.1 < m then ⟨(μ ⟨w.1, h⟩).1, by have := (μ ⟨w.1, h⟩).2; omega⟩
  else ⟨n + GA + (w.1 - m), by omega⟩

/-- Run `A`, then `B` with primary input `k` read from wire `μ k` of `A`. -/
def appendC {n m K GA GB : ℕ} (A : BoolCircuit n K GA) (B : BoolCircuit m K GB)
    (μ : Fin m → Fin (n + GA)) : BoolCircuit n K (GA + GB) where
  inputs := fun g j =>
    if h : g.1 < GA then A.inputs ⟨g.1, h⟩ j
    else
      let u := B.inputs ⟨g.1 - GA, by omega⟩ j
      if hu : u.1 < m then ⟨(μ ⟨u.1, hu⟩).1, by have := (μ ⟨u.1, hu⟩).2; omega⟩
      else ⟨n + GA + (u.1 - m), by have h2 := u.2; dsimp only at h2; omega⟩
  gateFn := fun g => if h : g.1 < GA then A.gateFn ⟨g.1, h⟩ else B.gateFn ⟨g.1 - GA, by omega⟩
  outWire := embW μ B.outWire

/-- Wire of `A` inside the composed circuit. -/
def castW {n GA : ℕ} (GB : ℕ) (w : Fin (n + GA)) : Fin (n + (GA + GB)) := ⟨w.1, by omega⟩

lemma castW_prim {n GA GB : ℕ} (k : Fin n) : castW GB (primW k : Fin (n + GA)) = primW k := rfl

lemma castW_gw {n GA GB : ℕ} (g : Fin GA) :
    castW GB (gw g : Fin (n + GA)) = gw (Fin.castAdd GB g) := rfl

lemma embW_prim {n m GA GB : ℕ} (μ : Fin m → Fin (n + GA)) (k : Fin m) :
    embW μ (primW k : Fin (m + GB)) = castW GB (μ k) := by
  exact dif_pos k.2

lemma embW_val_lt {n m GA GB : ℕ} (μ : Fin m → Fin (n + GA)) {w : Fin (m + GB)} (h : w.1 < m) :
    (embW μ w).1 = (μ ⟨w.1, h⟩).1 := by unfold embW; rw [dif_pos h]

lemma embW_val_ge {n m GA GB : ℕ} (μ : Fin m → Fin (n + GA)) {w : Fin (m + GB)} (h : ¬ w.1 < m) :
    (embW μ w).1 = n + GA + (w.1 - m) := by unfold embW; rw [dif_neg h]

lemma embW_gw {n m GA GB : ℕ} (μ : Fin m → Fin (n + GA)) (g : Fin GB) :
    embW μ (gw g : Fin (m + GB)) = gw (Fin.natAdd GA g) := by
  unfold embW
  have h : ¬ (gw g : Fin (m + GB)).1 < m := by simp [gw]
  rw [dif_neg h]
  apply Fin.ext
  simp only [gw, Fin.natAdd]; omega

section append
variable {n m K GA GB : ℕ} (A : BoolCircuit n K GA) (B : BoolCircuit m K GB) (μ : Fin m → Fin (n + GA))

lemma pw_append_left (g : Fin GA) (j : Fin K) :
    pw (appendC A B μ) (Fin.castAdd GB g) j = castW GB (pw A g j) := by
  apply Fin.ext
  have h : (Fin.castAdd GB g).1 < GA := g.2
  simp only [pw, appendC, castW]
  rw [dif_pos h]; rfl

lemma pw_append_right (g : Fin GB) (j : Fin K) :
    pw (appendC A B μ) (Fin.natAdd GA g) j = embW μ (pw B g j) := by
  apply Fin.ext
  have h : ¬ (Fin.natAdd GA g).1 < GA := by simp [Fin.natAdd]
  have hg : ∀ g' : Fin GB, g' = g → (B.inputs g' j).1 = (B.inputs g j).1 := by rintro _ rfl; rfl
  have hg' := hg ⟨(Fin.natAdd GA g).1 - GA, by simp only [Fin.natAdd]; omega⟩
    (Fin.ext (by simp only [Fin.natAdd]; omega))
  by_cases hu : (pw B g j).1 < m
  · rw [embW_val_lt μ hu]
    simp only [pw, appendC]
    rw [dif_neg h, dif_pos (by rw [hg']; exact hu)]
    simp only [hg']
  · rw [embW_val_ge μ hu]
    simp only [pw, appendC]
    rw [dif_neg h, dif_neg (by rw [hg']; exact hu)]
    simp only [hg']

lemma gateFn_append_left (g : Fin GA) : (appendC A B μ).gateFn (Fin.castAdd GB g) = A.gateFn g := by
  have h : (Fin.castAdd GB g).1 < GA := g.2
  simp only [appendC]; rw [dif_pos h]; rfl

lemma gateFn_append_right (g : Fin GB) : (appendC A B μ).gateFn (Fin.natAdd GA g) = B.gateFn g := by
  have h : ¬ (Fin.natAdd GA g).1 < GA := by simp [Fin.natAdd]
  simp only [appendC]; rw [dif_neg h]
  congr 1; apply Fin.ext; simp only [Fin.natAdd]; omega

lemma wv_append_left (x : Fin n → Bool) (e : Fin (GA + GB) → Bool) (w : Fin (n + GA)) :
    wv (appendC A B μ) x e (castW GB w) = wv A x (fun g => e (Fin.castAdd GB g)) w := by
  obtain ⟨m', hm⟩ : ∃ m', w.1 = m' := ⟨_, rfl⟩
  induction m' using Nat.strong_induction_on generalizing w with
  | ind m' ih =>
    rcases wire_cases w with ⟨k, rfl⟩ | ⟨g, rfl⟩
    · rw [castW_prim, wv_prim, wv_prim]
    · rw [castW_gw, wv_gate, wv_gate, gateFn_append_left]
      have : (fun j => wv (appendC A B μ) x e (pw (appendC A B μ) (Fin.castAdd GB g) j)) =
          fun j => wv A x (fun g => e (Fin.castAdd GB g)) (pw A g j) := by
        funext j
        rw [pw_append_left]
        refine ih _ ?_ _ rfl
        have := (A.inputs g j).2; simp only [gw] at hm; simp only [pw]; omega
      rw [this]

lemma wv_append_right (x : Fin n → Bool) (e : Fin (GA + GB) → Bool) (w : Fin (m + GB)) :
    wv (appendC A B μ) x e (embW μ w) =
      wv B (fun k => wv A x (fun g => e (Fin.castAdd GB g)) (μ k)) (fun g => e (Fin.natAdd GA g)) w := by
  obtain ⟨m', hm⟩ : ∃ m', w.1 = m' := ⟨_, rfl⟩
  induction m' using Nat.strong_induction_on generalizing w with
  | ind m' ih =>
    rcases wire_cases w with ⟨k, rfl⟩ | ⟨g, rfl⟩
    · rw [embW_prim, wv_append_left, wv_prim]
    · rw [embW_gw, wv_gate, wv_gate, gateFn_append_right]
      have : (fun j => wv (appendC A B μ) x e (pw (appendC A B μ) (Fin.natAdd GA g) j)) =
          fun j => wv B (fun k => wv A x (fun g => e (Fin.castAdd GB g)) (μ k))
            (fun g => e (Fin.natAdd GA g)) (pw B g j) := by
        funext j
        rw [pw_append_right]
        refine ih _ ?_ _ rfl
        have := (B.inputs g j).2; simp only [gw] at hm; simp only [pw]; omega
      rw [this]

/-- Height of a wire. -/
def wht (C : BoolCircuit n K GA) (w : Fin (n + GA)) : ℕ := wireHeight C w.1 w.2

lemma wht_prim (C : BoolCircuit n K GA) (k : Fin n) : wht C (primW k) = 0 :=
  wireHeight_primary C k.1 k.2

lemma wht_gw (C : BoolCircuit n K GA) (g : Fin GA) :
    wht C (gw g) = 1 + Finset.univ.sup fun j => wht C (pw C g j) := wireHeight_gate C g

lemma wht_append_left (w : Fin (n + GA)) : wht (appendC A B μ) (castW GB w) = wht A w := by
  obtain ⟨m', hm⟩ : ∃ m', w.1 = m' := ⟨_, rfl⟩
  induction m' using Nat.strong_induction_on generalizing w with
  | ind m' ih =>
    rcases wire_cases w with ⟨k, rfl⟩ | ⟨g, rfl⟩
    · rw [castW_prim, wht_prim, wht_prim]
    · rw [castW_gw, wht_gw, wht_gw]
      congr 1
      apply Finset.sup_congr rfl; intro j _
      rw [pw_append_left]
      refine ih _ ?_ _ rfl
      have := (A.inputs g j).2; simp only [gw] at hm; simp only [pw]; omega

lemma wht_append_right {D : ℕ} (hD : ∀ k, wht A (μ k) ≤ D) (w : Fin (m + GB)) :
    wht (appendC A B μ) (embW μ w) ≤ D + wht B w := by
  obtain ⟨m', hm⟩ : ∃ m', w.1 = m' := ⟨_, rfl⟩
  induction m' using Nat.strong_induction_on generalizing w with
  | ind m' ih =>
    rcases wire_cases w with ⟨k, rfl⟩ | ⟨g, rfl⟩
    · rw [embW_prim, wht_append_left, wht_prim]; exact hD k
    · rw [embW_gw, wht_gw, wht_gw]
      have : Finset.univ.sup (fun j => wht (appendC A B μ) (pw (appendC A B μ) (Fin.natAdd GA g) j)) ≤
          D + Finset.univ.sup fun j => wht B (pw B g j) := by
        apply Finset.sup_le; intro j _
        rw [pw_append_right]
        have hlt : (pw B g j).1 < m' := by
          have := (B.inputs g j).2; simp only [gw] at hm; simp only [pw]; omega
        have h2 := Finset.le_sup (f := fun j => wht B (pw B g j)) (Finset.mem_univ j)
        have h3 := ih _ hlt _ rfl
        omega
      omega

end append

/-! ## Fan-out -/

/-- Number of gates that read wire `w`. -/
def fanout {n K G : ℕ} (C : BoolCircuit n K G) (w : Fin (n + G)) : ℕ :=
  (Finset.univ.filter fun h : Fin G => ∃ j, pw C h j = w).card

/-- Every gate is read at most once, where the marked wires `μ` count as readers. -/
def TreeOut {n K G m : ℕ} (C : BoolCircuit n K G) (μ : Fin m → Fin (n + G)) : Prop :=
  ∀ g : Fin G, fanout C (gw g) + (Finset.univ.filter fun k => μ k = gw g).card ≤ 1

/-- Every wire, including the primary inputs, is read at most once. -/
def ReadOnce {n K G : ℕ} (C : BoolCircuit n K G) : Prop :=
  ∀ w : Fin (n + G), fanout C w + (if C.outWire = w then 1 else 0) ≤ 1

lemma card_filter_fin_add {a b : ℕ} (p : Fin (a + b) → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = (Finset.univ.filter fun i : Fin a => p (Fin.castAdd b i)).card +
      (Finset.univ.filter fun i : Fin b => p (Fin.natAdd a i)).card := by
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Fin.sum_univ_add]

lemma castW_inj {n GA GB : ℕ} {w w' : Fin (n + GA)} (h : castW GB w = castW GB w') : w = w' := by
  have := congrArg Fin.val h; exact Fin.ext this

lemma embW_ne_castW_gate {n m GA GB : ℕ} {μ : Fin m → Fin (n + GA)} {g : Fin GB} {w : Fin (n + GA)} :
    embW μ (gw g : Fin (m + GB)) ≠ castW GB w := by
  rw [embW_gw]; intro h
  have := congrArg Fin.val h; simp only [gw, castW, Fin.natAdd] at this; omega

lemma embW_eq_right_gate {n m GA GB : ℕ} {μ : Fin m → Fin (n + GA)} {g : Fin GB} {w : Fin (m + GB)} :
    embW μ w = gw (Fin.natAdd GA g) ↔ w = gw g := by
  constructor
  · intro h
    rcases wire_cases w with ⟨k, rfl⟩ | ⟨g', rfl⟩
    · rw [embW_prim] at h
      have := congrArg Fin.val h; simp only [gw, castW, Fin.natAdd] at this; omega
    · rw [embW_gw] at h
      have := gw_inj h
      rw [Fin.natAdd_inj] at this
      rw [this]
  · rintro rfl; exact embW_gw μ g

lemma fanout_append_right {n m K GA GB : ℕ} (A : BoolCircuit n K GA) (B : BoolCircuit m K GB)
    (μ : Fin m → Fin (n + GA)) (g : Fin GB) :
    fanout (appendC A B μ) (gw (Fin.natAdd GA g)) = fanout B (gw g) := by
  unfold fanout
  rw [card_filter_fin_add]
  have h1 : (Finset.univ.filter fun i : Fin GA =>
      ∃ j, pw (appendC A B μ) (Fin.castAdd GB i) j = gw (Fin.natAdd GA g)) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    rintro i - ⟨j, hj⟩
    rw [pw_append_left] at hj
    have := congrArg Fin.val hj; simp only [gw, castW, Fin.natAdd] at this; omega
  rw [h1, Finset.card_empty, zero_add]
  congr 1
  apply Finset.filter_congr; intro i _
  apply exists_congr; intro j
  rw [pw_append_right, embW_eq_right_gate]

lemma fanout_append_left {n m K GA GB : ℕ} (A : BoolCircuit n K GA) (B : BoolCircuit m K GB)
    (μ : Fin m → Fin (n + GA)) (w : Fin (n + GA)) :
    fanout (appendC A B μ) (castW GB w) ≤
      fanout A w + ∑ k ∈ Finset.univ.filter (fun k => μ k = w), fanout B (primW k) := by
  unfold fanout
  rw [card_filter_fin_add]
  apply add_le_add
  · apply le_of_eq; congr 1
    apply Finset.filter_congr; intro i _
    apply exists_congr; intro j
    rw [pw_append_left]
    exact ⟨castW_inj, fun h => by rw [h]⟩
  · refine (Finset.card_le_card ?_).trans Finset.card_biUnion_le
    intro i hi
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hi).2
    rw [pw_append_right] at hj
    rcases wire_cases (pw B i j) with ⟨k, hk⟩ | ⟨g', hk⟩
    · rw [hk, embW_prim] at hj
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, castW_inj hj⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hk⟩⟩
    · rw [hk] at hj; exact absurd hj embW_ne_castW_gate

end InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport
