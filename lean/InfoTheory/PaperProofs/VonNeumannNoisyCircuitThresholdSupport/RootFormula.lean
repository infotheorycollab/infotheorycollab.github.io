import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.SlopeL2
import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.SubpolySharing

/-!
# Formula Components between Shared Gates

The roots of a circuit are its output gate and the gates read by at least two distinct gates of the output
cone. With the root values frozen, the component of each root is a formula: distinct arguments of a gate are
independent, and a leaf occurrence of input `i` at depth at least `d` gives a garbling of `BSC((1-b_d)/2)`.
-/

open scoped BigOperators
open InfoTheory
open InfoTheory.Problems.VonNeumannNoisyCircuitThreshold

namespace InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

open Classical in
/-- Distinct gates of the output cone that read gate `g`. -/
noncomputable def coneReaders {n K G : ℕ} (C : BoolCircuit n K G) (g : Fin G) : Finset (Fin G) :=
  Finset.univ.filter fun h => AncW C h C.outWire ∧ ∃ j, pw C h j = gw g

open Classical in
/-- Gates of the output cone with at least two distinct readers in the output cone. -/
noncomputable def sharedGates {n K G : ℕ} (C : BoolCircuit n K G) : Finset (Fin G) :=
  Finset.univ.filter fun g => AncW C g C.outWire ∧ 2 ≤ (coneReaders C g).card

section
variable {n G : ℕ} (C : BoolCircuit n 3 G) (R : Finset (Fin G))

/-- `a` is a non-root read by the cone gate `b`. -/
def CEdge (a b : Fin G) : Prop := a ∉ R ∧ AncW C b C.outWire ∧ ∃ j, pw C b j = gw a

lemma cEdge_lt {a b : Fin G} (h : CEdge C R a b) : a.1 < b.1 := by
  obtain ⟨-, -, j, hj⟩ := h
  have h1 := congrArg Fin.val hj
  have := (C.inputs b j).2; simp only [pw, gw] at h1; omega

lemma cEdge_le {a b : Fin G} (h : Relation.ReflTransGen (CEdge C R) a b) : a.1 ≤ b.1 := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact ih.trans (cEdge_lt C R h).le

lemma ancW_parent {g a : Fin G} (hg : AncW C g C.outWire) {j : Fin 3} (hj : pw C g j = gw a) :
    AncW C a C.outWire := by
  have h1 : ProperAnc C a g := Relation.TransGen.single (isDirect_iff.mpr ⟨j, hj⟩)
  rcases hg with h | ⟨g', h, ha⟩
  · exact Or.inr ⟨g, h, h1⟩
  · exact Or.inr ⟨g', h, h1.trans ha⟩

variable (hR : sharedGates C ⊆ R)
include hR

lemma cEdge_unique : Relator.RightUnique (CEdge C R) := by
  classical
  rintro a b c ⟨ha, hb, j, hj⟩ ⟨-, hc, k, hk⟩
  by_contra hne
  apply ha
  apply hR
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ancW_parent C hb hj, ?_⟩
  have h2 : ({b, c} : Finset (Fin G)) ⊆ coneReaders C a := by
    intro h hh
    rcases Finset.mem_insert.mp hh with rfl | hh
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb, j, hj⟩
    · rw [Finset.mem_singleton.mp hh]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, k, hk⟩
  exact (Finset.card_pair hne).symm.le.trans (Finset.card_le_card h2)

/-- Two gates whose components share a gate and which are read by the same gate coincide. -/
lemma component_disjoint_args {g a b h : Fin G} (ha : CEdge C R a g) (hb : CEdge C R b g)
    (h1 : Relation.ReflTransGen (CEdge C R) h a) (h2 : Relation.ReflTransGen (CEdge C R) h b) : a = b := by
  have key : ∀ a b : Fin G, CEdge C R a g → CEdge C R b g → Relation.ReflTransGen (CEdge C R) a b → a = b := by
    intro a b ha hb h
    rcases Relation.ReflTransGen.cases_head h with h | ⟨c, hac, hcb⟩
    · exact h
    · have : c = g := cEdge_unique C R hR hac ha
      subst this
      have := cEdge_le C R hcb; have := cEdge_lt C R hb; omega
  rcases Relation.ReflTransGen.total_of_right_unique (cEdge_unique C R hR) h1 h2 with h | h
  · exact key a b ha hb h
  · exact (key b a hb ha h).symm

/-- Components of distinct roots are disjoint. -/
lemma component_disjoint_roots {u v h : Fin G} (hu : u ∈ R) (hv : v ∈ R)
    (h1 : Relation.ReflTransGen (CEdge C R) h u) (h2 : Relation.ReflTransGen (CEdge C R) h v) : u = v := by
  have key : ∀ u v : Fin G, u ∈ R → Relation.ReflTransGen (CEdge C R) u v → u = v := by
    intro u v hu h
    rcases Relation.ReflTransGen.cases_head h with h | ⟨c, hac, -⟩
    · exact h
    · exact absurd hu hac.1
  rcases Relation.ReflTransGen.total_of_right_unique (cEdge_unique C R hR) h1 h2 with h | h
  · exact key u v hu h
  · exact (key v u hv h).symm

omit hR

/-! ## Frozen roots -/

/-- The circuit with the root gates replaced by constants. -/
def freeze (w : Fin G → Bool) : BoolCircuit n 3 G where
  inputs := C.inputs
  gateFn := fun g u => if g ∈ R then w g else C.gateFn g u
  outWire := C.outWire

/-- Wire values when roots are read from `w`. -/
def rdW (w : Fin G → Bool) (x : Fin n → Bool) (e : Fin G → Bool) (u : Fin (n + G)) : Bool :=
  wv (freeze C R w) x (fun g => if g ∈ R then false else e g) u

/-- Value computed by gate `v` from frozen roots. -/
def gtV (w : Fin G → Bool) (x : Fin n → Bool) (e : Fin G → Bool) (v : Fin G) : Bool :=
  xor (C.gateFn v fun j => rdW C R w x e (pw C v j)) (e v)

variable {C R}

lemma rdW_prim (w : Fin G → Bool) (x : Fin n → Bool) (e : Fin G → Bool) (k : Fin n) :
    rdW C R w x e (primW k) = x k := wv_prim _ _ _ _

lemma rdW_root {w : Fin G → Bool} {x : Fin n → Bool} {e : Fin G → Bool} {g : Fin G} (hg : g ∈ R) :
    rdW C R w x e (gw g) = w g := by
  unfold rdW; rw [wv_gate]; simp [freeze, hg]

lemma rdW_gate {w : Fin G → Bool} {x : Fin n → Bool} {e : Fin G → Bool} {g : Fin G} (hg : g ∉ R) :
    rdW C R w x e (gw g) = gtV C R w x e g := by
  unfold rdW gtV; rw [wv_gate]; simp only [freeze, hg, if_false]; rfl

lemma pw_lt (g : Fin G) (j : Fin 3) : (pw C g j).1 < n + g.1 := (C.inputs g j).2

/-- Frozen values depend only on earlier roots. -/
lemma rdW_congr_roots {w w' : Fin G → Bool} (x : Fin n → Bool) (e : Fin G → Bool) {v : ℕ}
    (h : ∀ g : Fin G, g.1 < v → w g = w' g) (u : Fin (n + G)) (hu : u.1 < n + v) :
    rdW C R w x e u = rdW C R w' x e u := by
  obtain ⟨m, hm⟩ : ∃ m, u.1 = m := ⟨_, rfl⟩
  induction m using Nat.strong_induction_on generalizing u with
  | ind m ih =>
    rcases wire_cases u with ⟨k, rfl⟩ | ⟨g, rfl⟩
    · rw [rdW_prim, rdW_prim]
    · simp only [gw] at hu hm
      by_cases hg : g ∈ R
      · rw [rdW_root hg, rdW_root hg]; exact h g (by omega)
      · rw [rdW_gate hg, rdW_gate hg]; unfold gtV
        congr 2; funext j
        have := pw_lt (C := C) g j
        exact ih _ (by omega) _ (by omega) rfl

lemma gtV_congr_roots {w w' : Fin G → Bool} (x : Fin n → Bool) (e : Fin G → Bool) (v : Fin G)
    (h : ∀ g : Fin G, g.1 < v.1 → w g = w' g) : gtV C R w x e v = gtV C R w' x e v := by
  unfold gtV; congr 2; funext j
  exact rdW_congr_roots x e h _ (pw_lt v j)

/-- The frozen system reproduces the circuit exactly when `w` holds the actual root values. -/
lemma frozen_iff (w : Fin G → Bool) (x : Fin n → Bool) (e : Fin G → Bool) :
    (∀ v ∈ R, gtV C R w x e v = w v) ↔ ∀ v ∈ R, wv C x e (gw v) = w v := by
  constructor
  · intro h
    have key : ∀ u, rdW C R w x e u = wv C x e u := by
      intro u
      obtain ⟨m, hm⟩ : ∃ m, u.1 = m := ⟨_, rfl⟩
      induction m using Nat.strong_induction_on generalizing u with
      | ind m ih =>
        rcases wire_cases u with ⟨k, rfl⟩ | ⟨g, rfl⟩
        · rw [rdW_prim, wv_prim]
        · simp only [gw] at hm
          have h2 : gtV C R w x e g = wv C x e (gw g) := by
            rw [wv_gate]; unfold gtV; congr 2; funext j
            have := pw_lt (C := C) g j
            exact ih _ (by omega) _ rfl
          by_cases hg : g ∈ R
          · rw [rdW_root hg, ← h g hg, h2]
          · rw [rdW_gate hg, h2]
    intro v hv
    rw [← key, rdW_root hv]
  · intro h
    have key : ∀ u, rdW C R w x e u = wv C x e u := by
      intro u
      obtain ⟨m, hm⟩ : ∃ m, u.1 = m := ⟨_, rfl⟩
      induction m using Nat.strong_induction_on generalizing u with
      | ind m ih =>
        rcases wire_cases u with ⟨k, rfl⟩ | ⟨g, rfl⟩
        · rw [rdW_prim, wv_prim]
        · simp only [gw] at hm
          by_cases hg : g ∈ R
          · rw [rdW_root hg, h g hg]
          · rw [rdW_gate hg, wv_gate]; unfold gtV; congr 2; funext j
            have := pw_lt (C := C) g j
            exact ih _ (by omega) _ rfl
    intro v hv
    rw [← h v hv, wv_gate]; unfold gtV
    simp only [key]

/-! ## Noise supports -/

variable (C R)

open Classical in
/-- Gates whose flips are read by the frozen value of wire `u`. -/
noncomputable def wSupp (u : Fin (n + G)) : Finset (Fin G) :=
  Finset.univ.filter fun h => ∃ g, u = gw g ∧ g ∉ R ∧ Relation.ReflTransGen (CEdge C R) h g

/-- Gates whose flips are read by the value computed at gate `v`. -/
noncomputable def gSupp (v : Fin G) : Finset (Fin G) :=
  insert v (Finset.univ.biUnion fun j => wSupp C R (pw C v j))

variable {C R}

lemma mem_wSupp {u : Fin (n + G)} {h : Fin G} :
    h ∈ wSupp C R u ↔ ∃ g, u = gw g ∧ g ∉ R ∧ Relation.ReflTransGen (CEdge C R) h g := by
  classical
  unfold wSupp; rw [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

lemma mem_gSupp {v h : Fin G} (hv : AncW C v C.outWire) (hh : h ∈ gSupp C R v) :
    Relation.ReflTransGen (CEdge C R) h v := by
  rcases Finset.mem_insert.mp hh with rfl | hh
  · exact Relation.ReflTransGen.refl
  · obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hh
    obtain ⟨g, hg, hgR, hr⟩ := mem_wSupp.mp hj
    exact hr.tail ⟨hgR, hv, j, hg⟩

lemma rdW_congr_noise (w : Fin G → Bool) (x : Fin n → Bool) {e e' : Fin G → Bool} (u : Fin (n + G))
    (hu : ∀ g, u = gw g → AncW C g C.outWire) (h : ∀ g ∈ wSupp C R u, e g = e' g) :
    rdW C R w x e u = rdW C R w x e' u := by
  obtain ⟨m, hm⟩ : ∃ m, u.1 = m := ⟨_, rfl⟩
  induction m using Nat.strong_induction_on generalizing u with
  | ind m ih =>
    rcases wire_cases u with ⟨k, rfl⟩ | ⟨g, rfl⟩
    · rw [rdW_prim, rdW_prim]
    · simp only [gw] at hm
      by_cases hg : g ∈ R
      · rw [rdW_root hg, rdW_root hg]
      · have hc := hu g rfl
        rw [rdW_gate hg, rdW_gate hg]; unfold gtV
        rw [h g (mem_wSupp.mpr ⟨g, rfl, hg, Relation.ReflTransGen.refl⟩)]
        congr 2; funext j
        have := pw_lt (C := C) g j
        refine ih _ (by omega) _ (fun a ha => ancW_parent C hc ha) (fun a ha => ?_) rfl
        obtain ⟨b, hb, hbR, hr⟩ := mem_wSupp.mp ha
        exact h a (mem_wSupp.mpr ⟨g, rfl, hg, hr.tail ⟨hbR, hc, j, hb⟩⟩)

lemma gtV_congr_noise (w : Fin G → Bool) (x : Fin n → Bool) {e e' : Fin G → Bool} {v : Fin G}
    (hv : AncW C v C.outWire) (h : ∀ g ∈ gSupp C R v, e g = e' g) : gtV C R w x e v = gtV C R w x e' v := by
  unfold gtV
  rw [h v (Finset.mem_insert_self _ _)]
  congr 2; funext j
  exact rdW_congr_noise w x _ (fun a ha => ancW_parent C hv ha) fun a ha =>
    h a (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, ha⟩))

lemma wSupp_disjoint (hR : sharedGates C ⊆ R) {g : Fin G} (hg : AncW C g C.outWire) {j l : Fin 3}
    (h : pw C g j ≠ pw C g l) : Disjoint (wSupp C R (pw C g j)) (wSupp C R (pw C g l)) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  obtain ⟨p, hp, hpR, hr⟩ := mem_wSupp.mp ha
  obtain ⟨q, hq, hqR, hr'⟩ := mem_wSupp.mp hb
  have := component_disjoint_args C R hR ⟨hpR, hg, j, hp⟩ ⟨hqR, hg, l, hq⟩ hr hr'
  exact h (by rw [hp, hq, this])

lemma self_notMem_wSupp {g : Fin G} {j : Fin 3} : g ∉ wSupp C R (pw C g j) := by
  intro h
  obtain ⟨p, hp, -, hr⟩ := mem_wSupp.mp h
  have h1 := cEdge_le C R hr
  have h2 := pw_lt (C := C) g j
  rw [hp] at h2; simp only [gw] at h2; omega

end

/-! ## One gate with independent distinct arguments -/

lemma sum_option (F : (Option (Fin 3) → Bool) → ℝ) :
    ∑ b, F b = ∑ c : Bool, ∑ z : Fin 3 → Bool, F (fun o => o.elim c z) := by
  let e : (Option (Fin 3) → Bool) ≃ Bool × (Fin 3 → Bool) :=
    { toFun := fun b => (b none, fun j => b (some j))
      invFun := fun p o => o.elim p.1 p.2
      left_inv := fun b => by funext o; cases o <;> rfl
      right_inv := fun p => rfl }
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  rfl

/-- First slot that reads the same wire as slot `j`. -/
def rep3 {α : Type*} [DecidableEq α] (p : Fin 3 → α) (j : Fin 3) : Fin 3 :=
  if p j = p 0 then 0 else if p j = p 1 then 1 else j

lemma rep3_eq {α : Type*} [DecidableEq α] (p : Fin 3 → α) (j : Fin 3) : p (rep3 p j) = p j := by
  unfold rep3; split_ifs with h h' <;> simp_all

lemma rep3_inj {α : Type*} [DecidableEq α] (p : Fin 3 → α) {j l : Fin 3} (h : p j = p l) : rep3 p j = rep3 p l := by
  unfold rep3
  rw [h]
  split_ifs with h1 h2
  · rfl
  · rfl
  · fin_cases j <;> fin_cases l <;> simp_all

section
variable {n G : ℕ} {C : BoolCircuit n 3 G} {R : Finset (Fin G)} {δ : ℝ}

/-- Probability that a frozen wire is `true`. -/
noncomputable def rPr (C : BoolCircuit n 3 G) (R : Finset (Fin G)) (δ : ℝ) (w : Fin G → Bool) (x : Fin n → Bool)
    (u : Fin (n + G)) : ℝ := ∑ e, pwt (nwt δ) e * if rdW C R w x e u then 1 else 0

/-- Probability that a gate computed from frozen roots is `true`. -/
noncomputable def gPr (C : BoolCircuit n 3 G) (R : Finset (Fin G)) (δ : ℝ) (w : Fin G → Bool) (x : Fin n → Bool)
    (v : Fin G) : ℝ := ∑ e, pwt (nwt δ) e * if gtV C R w x e v then 1 else 0

lemma prob_bool {Y : (Fin G → Bool) → Bool} (c : Bool) : (∑ e, pwt (nwt δ) e * if Y e = c then (1 : ℝ) else 0) =
    if c then ∑ e, pwt (nwt δ) e * (if Y e then (1 : ℝ) else 0) else
      1 - ∑ e, pwt (nwt δ) e * (if Y e then (1 : ℝ) else 0) := by
  cases c
  · simp only [Bool.false_eq_true, if_false]
    have h1 := sum_pwt (nwt_sum δ (G := G))
    have h2 : (∑ e, pwt (nwt δ) e * if Y e = false then (1 : ℝ) else 0) +
        ∑ e, pwt (nwt δ) e * (if Y e then (1 : ℝ) else 0) = ∑ e, pwt (nwt δ (G := G)) e := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro e _
      cases Y e <;> simp
    linarith
  · simp

/-- Law of a gate with independent distinct arguments. Repeated arguments are identified. -/
lemma gPr_eq (hR : sharedGates C ⊆ R) (w : Fin G → Bool) (x : Fin n → Bool) {g : Fin G} (hg : AncW C g C.outWire) :
    gPr C R δ w x g = noisyGateProb3 (fun z => C.gateFn g fun j => z (rep3 (pw C g) j)) δ
      (fun j => if rep3 (pw C g) j = j then rPr C R δ w x (pw C g j) else 0) := by
  set r := rep3 (pw C g) with hr
  set φ : (Fin 3 → Bool) → Bool := fun z => C.gateFn g fun j => z (r j) with hφ
  have hrr : ∀ j, r (r j) = r j := fun j => rep3_inj (pw C g) (rep3_eq (pw C g) j)
  let Y : Option (Fin 3) → (Fin G → Bool) → Bool := fun o e =>
    o.elim (e g) fun j => if r j = j then rdW C R w x e (pw C g j) else false
  let T : Option (Fin 3) → Finset (Fin G) := fun o => o.elim {g} fun j => if r j = j then wSupp C R (pw C g j) else ∅
  have hval : ∀ e, gtV C R w x e g = xor (φ fun j => Y (some j) e) (Y none e) := by
    intro e
    unfold gtV
    congr 2
    funext j
    change _ = if r (r j) = r j then rdW C R w x e (pw C g (r j)) else false
    rw [if_pos (hrr j)]
    exact (congrArg (rdW C R w x e) (rep3_eq (pw C g) j)).symm
  unfold gPr
  have h1 := sum_pwt_joint (nwt_sum δ (G := G)) T Y (by
      rintro (_ | j) a b h
      · exact h g (Finset.mem_singleton_self g)
      · change (if r j = j then _ else false) = if r j = j then _ else false
        by_cases hj : r j = j
        · rw [if_pos hj, if_pos hj]
          refine rdW_congr_noise w x _ (fun a ha => ancW_parent C hg ha) fun k hk => h k ?_
          change k ∈ if r j = j then _ else ∅
          rw [if_pos hj]; exact hk
        · rw [if_neg hj, if_neg hj])
    (by
      have key : ∀ j, Disjoint ({g} : Finset (Fin G)) (T (some j)) := by
        intro j
        rw [Finset.disjoint_singleton_left]
        change g ∉ if r j = j then _ else ∅
        split_ifs
        · exact self_notMem_wSupp
        · exact Finset.notMem_empty _
      rintro (_ | j) (_ | l) h
      · exact absurd rfl h
      · exact key l
      · exact (key j).symm
      · change Disjoint (if r j = j then _ else ∅) (if r l = l then _ else ∅)
        by_cases hj : r j = j
        · by_cases hl : r l = l
          · rw [if_pos hj, if_pos hl]
            apply wSupp_disjoint hR hg
            intro he
            apply h
            rw [← hj, ← hl]
            exact congrArg some (rep3_inj _ he)
          · rw [if_neg hl]; exact Finset.disjoint_empty_right _
        · rw [if_neg hj]; exact Finset.disjoint_empty_left _)
    (fun b => if xor (φ fun j => b (some j)) (b none) then (1 : ℝ) else 0)
  simp only [hval]
  rw [h1, sum_option]
  set p : Fin 3 → ℝ := fun j => if r j = j then rPr C R δ w x (pw C g j) else 0 with hp
  have h2 : ∀ (c : Bool) (z : Fin 3 → Bool), (∏ k : Option (Fin 3), ∑ e, pwt (nwt δ) e *
      if Y k e = (fun o : Option (Fin 3) => o.elim c z) k then (1 : ℝ) else 0) =
      (if c then δ else 1 - δ) * ∏ j, if z j then p j else 1 - p j := by
    intro c z
    rw [Fintype.prod_option]
    congr 1
    · change (∑ e, pwt (nwt δ) e * if e g = c then (1 : ℝ) else 0) = _
      rw [sum_pwt_single (nwt_sum δ (G := G)) g (fun d => if d = c then (1 : ℝ) else 0), Fintype.sum_bool]
      unfold nwt; cases c <;> simp
    · apply Finset.prod_congr rfl; intro j _
      change (∑ e, pwt (nwt δ) e * if (if r j = j then rdW C R w x e (pw C g j) else false) = z j then (1 : ℝ) else 0) = _
      rw [prob_bool]
      have : (∑ e, pwt (nwt δ) e * if (if r j = j then rdW C R w x e (pw C g j) else false) then (1 : ℝ) else 0) = p j := by
        rw [hp]; dsimp only
        by_cases hj : r j = j
        · simp only [if_pos hj]; rfl
        · simp only [if_neg hj]; simp
      rw [this]
  simp only [h2]
  unfold noisyGateProb3
  have h3 : ∑ z : Fin 3 → Bool, ∏ j, (if z j then p j else 1 - p j) = 1 := by
    rw [← Fintype.prod_sum (fun (j : Fin 3) (c : Bool) => if c = true then p j else 1 - p j)]
    exact Finset.prod_eq_one fun j _ => by rw [Fintype.sum_bool]; simp
  rw [Fintype.sum_bool]
  simp only [Option.elim, if_true, Bool.false_eq_true, if_false, Bool.xor_true, Bool.xor_false]
  rw [← Finset.sum_add_distrib]
  have h4 : ∀ z : Fin 3 → Bool, δ * (∏ j, if z j then p j else 1 - p j) * (if (!φ z) then (1 : ℝ) else 0) +
      (1 - δ) * (∏ j, if z j then p j else 1 - p j) * (if φ z then 1 else 0) =
      δ * (∏ j, if z j then p j else 1 - p j) + (1 - 2 * δ) * ((if φ z then (1 : ℝ) else 0) *
        ∏ j, if z j then p j else 1 - p j) := by
    intro z; cases φ z <;> simp <;> ring
  simp only [h4]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, h3, ← Finset.mul_sum, mul_one]

end

end InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport
