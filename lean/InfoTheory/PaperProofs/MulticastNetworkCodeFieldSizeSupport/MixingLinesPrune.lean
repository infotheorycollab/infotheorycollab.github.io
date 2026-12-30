import InfoTheory.PaperProofs.MulticastNetworkCodeFieldSizeSupport.Defs
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Variables

/-!
# Definition 2 and Lemma 6: Generic Binary Mixing Circuits and Backward Pruning

Formalizes:
- **Definition 2** (`def:circuit`): `GenericBinaryCircuit N L` with symbolic vectors in
  `(MvPolynomial (Fin L) ℚ)³`, transcendence of `X w` over earlier variables, generating
  lines `L_w`, feasibility, and `uses ≤ r mixing lines`.
- **Lemma 6** (`lem:prune`):
  1. Anchor set `𝒜` (`|𝒜| ≤ b := 3 + 2r`), projective distinctness of every generated gate
     from earlier labels, unique line membership for nonanchors, and two strictly earlier
     anchors for every generated anchor.
  2. Backward pruning producing `K_kept` (`|K_kept| ≤ 2M`, `M = |𝒜| + 3N ≤ b + 3N`) with
     modified routing (copy-substitution map `subst : Fin (3 + L) → Fin (3 + L)`) where every
     kept gate retains two distinct final parents on `L_w` in `{0, 1, 2} ∪ K_kept`.
  3. Degeneracy `k`-coloring of the conflict graph `G_conf` with `k = 1 + ⌊√(18N + 8r + 12)⌋`.
-/

namespace InfoTheory.PaperProofs.MulticastNetworkCodeFieldSize

open scoped BigOperators

/-! ### Transcendence Helper in `MvPolynomial (Fin L) ℚ` -/

/-- If `P` and `Q` do not involve variable `w`, then `P + X w * Q = 0` forces `P = 0` and `Q = 0`. -/
lemma mvPoly_add_X_mul_eq_zero {L : ℕ} {w : Fin L} {P Q : MvPolynomial (Fin L) ℚ}
    (hP : w ∉ P.vars) (hQ : w ∉ Q.vars)
    (heq : P + MvPolynomial.X w * Q = 0) :
    P = 0 ∧ Q = 0 := by
  -- Apply the ring hom eval₂Hom sending X w ↦ 0 and X i ↦ X i for i ≠ w
  let f : MvPolynomial (Fin L) ℚ →+* MvPolynomial (Fin L) ℚ :=
    MvPolynomial.eval₂Hom MvPolynomial.C (fun i : Fin L => if i = w then (0 : MvPolynomial (Fin L) ℚ) else MvPolynomial.X i)
  have hf_fix : ∀ R : MvPolynomial (Fin L) ℚ, w ∉ R.vars → f R = R := by
    intro R hR
    have h1 : f R = MvPolynomial.eval₂ MvPolynomial.C
        (fun i : Fin L => if i = w then (0 : MvPolynomial (Fin L) ℚ) else MvPolynomial.X i) R := rfl
    rw [h1]
    have h2 : MvPolynomial.eval₂ MvPolynomial.C MvPolynomial.X R = R := by
      have hid : MvPolynomial.eval₂Hom (MvPolynomial.C : ℚ →+* MvPolynomial (Fin L) ℚ) MvPolynomial.X = RingHom.id _ := by
        ext i <;> simp
      exact RingHom.congr_fun hid R
    trans (MvPolynomial.eval₂ MvPolynomial.C MvPolynomial.X R)
    · rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq']
      refine Finset.sum_congr rfl fun d hd => ?_
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hdi : d i = 0
      · simp [hdi]
      · have hne : i ≠ w := by
          intro hiw; subst hiw
          apply hR
          rw [MvPolynomial.vars]
          exact (@Multiset.mem_toFinset _ (Classical.decEq _) _ _).mpr
            (MvPolynomial.mem_degrees.mpr ⟨d, MvPolynomial.mem_support_iff.mp hd, Finsupp.mem_support_iff.mpr hdi⟩)
        simp [hne]
    · exact h2
  have h0 := congr_arg f heq
  simp only [map_add, map_mul, map_zero, hf_fix P hP] at h0
  have hfw : f (MvPolynomial.X w) = 0 := by simp [f]
  rw [hfw, zero_mul, add_zero] at h0
  refine ⟨h0, ?_⟩
  rw [h0, zero_add] at heq
  exact (mul_eq_zero.mp heq).resolve_left (MvPolynomial.X_ne_zero w)

/-! ### Definition 2: Generic Binary Mixing Circuit -/

/-- A generic binary mixing circuit of length `L` with `N` sinks (Definition 2).
Labels `0, 1, 2` are the basis vectors `e_1, e_2, e_3`; labels `3 + w` (`w : Fin L`) are
the binary gates `g_{3+w} = g_{a w} + X_w g_{c w}` with `a w, c w < 3 + w`, `a w ≠ c w`. -/
structure GenericBinaryCircuit (N L : ℕ) where
  parA : Fin L → Fin (3 + L)
  parC : Fin L → Fin (3 + L)
  parA_lt : ∀ w : Fin L, (parA w).val < 3 + w.val
  parC_lt : ∀ w : Fin L, (parC w).val < 3 + w.val
  par_ne : ∀ w : Fin L, parA w ≠ parC w
  sinks : Fin N → Fin 3 → Fin (3 + L)

/-- Symbolic vector `g_u ∈ (MvPolynomial (Fin L) ℚ)³` of label `u : Fin (3 + L)`. -/
noncomputable def GenericBinaryCircuit.symVec {N L : ℕ} (C : GenericBinaryCircuit N L) :
    Fin (3 + L) → (Fin 3 → MvPolynomial (Fin L) ℚ) :=
  WellFounded.fix (InvImage.wf (fun u : Fin (3 + L) => u.val) wellFounded_lt) fun u rec =>
    if h0 : u.val = 0 then ![1, 0, 0]
    else if h1 : u.val = 1 then ![0, 1, 0]
    else if h2 : u.val = 2 then ![0, 0, 1]
    else
      let w : Fin L := ⟨u.val - 3, by omega⟩
      have hw_val : w.val = u.val - 3 := rfl
      rec (C.parA w) (show (C.parA w).val < u.val by have := C.parA_lt w; omega) +
        (MvPolynomial.X w : MvPolynomial (Fin L) ℚ) • rec (C.parC w) (show (C.parC w).val < u.val by have := C.parC_lt w; omega)

lemma GenericBinaryCircuit.symVec_zero {N L : ℕ} (C : GenericBinaryCircuit N L) :
    C.symVec ⟨0, by omega⟩ = ![1, 0, 0] := by
  dsimp only [symVec]; rw [WellFounded.fix_eq]; simp

lemma GenericBinaryCircuit.symVec_one {N L : ℕ} (C : GenericBinaryCircuit N L) :
    C.symVec ⟨1, by omega⟩ = ![0, 1, 0] := by
  dsimp only [symVec]; rw [WellFounded.fix_eq]; simp

lemma GenericBinaryCircuit.symVec_two {N L : ℕ} (C : GenericBinaryCircuit N L) :
    C.symVec ⟨2, by omega⟩ = ![0, 0, 1] := by
  dsimp only [symVec]; rw [WellFounded.fix_eq]; simp

lemma GenericBinaryCircuit.symVec_gate {N L : ℕ} (C : GenericBinaryCircuit N L) (w : Fin L) :
    C.symVec ⟨3 + w.val, by omega⟩ =
      C.symVec (C.parA w) + (MvPolynomial.X w : MvPolynomial (Fin L) ℚ) • C.symVec (C.parC w) := by
  dsimp only [symVec]; rw [WellFounded.fix_eq]
  have h0 : ¬ (3 + w.val = 0) := by omega
  have h1 : ¬ (3 + w.val = 1) := by omega
  have h2 : ¬ (3 + w.val = 2) := by omega
  have hsub : (⟨3 + w.val - 3, by omega⟩ : Fin L) = w := Fin.ext (by dsimp only; omega)
  simp only [h0, h1, h2, ↓reduceDIte]
  congr 1
  · congr 1; exact congr_arg C.parA hsub
  · congr 1
    · exact congr_arg MvPolynomial.X hsub
    · congr 1; exact congr_arg C.parC hsub

/-- Every coordinate of `C.symVec u` only uses variables `i` with `3 + i.val ≤ u.val`. -/
lemma GenericBinaryCircuit.symVec_vars_lt {N L : ℕ} (C : GenericBinaryCircuit N L)
    (u : Fin (3 + L)) (k : Fin 3) (i : Fin L) (hi : i ∈ (C.symVec u k).vars) :
    3 + i.val ≤ u.val := by
  induction hu : u.val using Nat.strong_induction_on generalizing u k with
  | ind m ih =>
    by_cases h0 : u.val = 0
    · have : u = ⟨0, by omega⟩ := Fin.ext h0; rw [this, C.symVec_zero] at hi
      fin_cases k <;> simp at hi
    by_cases h1 : u.val = 1
    · have : u = ⟨1, by omega⟩ := Fin.ext h1; rw [this, C.symVec_one] at hi
      fin_cases k <;> simp at hi
    by_cases h2 : u.val = 2
    · have : u = ⟨2, by omega⟩ := Fin.ext h2; rw [this, C.symVec_two] at hi
      fin_cases k <;> simp at hi
    · let w : Fin L := ⟨u.val - 3, by omega⟩
      have hw_val : w.val = u.val - 3 := rfl
      have hu_eq : u = ⟨3 + w.val, by omega⟩ := Fin.ext (by change u.val = 3 + w.val; omega)
      rw [hu_eq, C.symVec_gate w] at hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
      rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hi) with hA | hXC
      · have := ih (C.parA w).val (by have := C.parA_lt w; omega) (C.parA w) k hA rfl
        have := C.parA_lt w; omega
      · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hXC) with hX | hC
        · simp only [MvPolynomial.vars_X, Finset.mem_singleton] at hX
          rw [hX]; omega
        · have := ih (C.parC w).val (by have := C.parC_lt w; omega) (C.parC w) k hC rfl
          have := C.parC_lt w; omega

/-- Symbolic collinearity of three labels in `C` (`det = 0` in `MvPolynomial (Fin L) ℚ`,
equivalent to collinearity over `K_L = FractionRing (MvPolynomial (Fin L) ℚ)`). -/
def GenericBinaryCircuit.SymCollinear {N L : ℕ} (C : GenericBinaryCircuit N L)
    (u v x : Fin (3 + L)) : Prop :=
  Matrix.det (Matrix.of ![C.symVec u, C.symVec v, C.symVec x]) = 0

/-- Symbolic proportionality of two labels (all 2×2 minors vanish). -/
def GenericBinaryCircuit.SymPropEq {N L : ℕ} (C : GenericBinaryCircuit N L)
    (u v : Fin (3 + L)) : Prop :=
  C.symVec u 0 * C.symVec v 1 = C.symVec u 1 * C.symVec v 0 ∧
  C.symVec u 0 * C.symVec v 2 = C.symVec u 2 * C.symVec v 0 ∧
  C.symVec u 1 * C.symVec v 2 = C.symVec u 2 * C.symVec v 1

/-- Label `x` lies on the generating line `ℒ_w` of gate `w : Fin L`. -/
def GenericBinaryCircuit.OnGateLine {N L : ℕ} (C : GenericBinaryCircuit N L)
    (w : Fin L) (x : Fin (3 + L)) : Prop :=
  C.SymCollinear (C.parA w) (C.parC w) x

/-- Two gates `w₁, w₂` have the same generating line `ℒ_{w₁} = ℒ_{w₂}`. -/
def GenericBinaryCircuit.SameLine {N L : ℕ} (C : GenericBinaryCircuit N L)
    (w₁ w₂ : Fin L) : Prop :=
  C.OnGateLine w₁ (C.parA w₂) ∧ C.OnGateLine w₁ (C.parC w₂)

/-- Feasibility of a generic binary mixing circuit (Definition 2). -/
def GenericBinaryCircuit.IsFeasible {N L : ℕ} (C : GenericBinaryCircuit N L) : Prop :=
  ∀ j : Fin N, ¬ C.SymCollinear (C.sinks j 0) (C.sinks j 1) (C.sinks j 2)

/-- A label is available at a node if it is a source input, arrives on an incoming edge,
or was produced by an earlier local gate. The cutoff is `L` after the final gate. -/
def circuitLabelAvailable {N L : ℕ} (𝒩 : MulticastNetwork N 3)
    (gateNode : Fin L → Fin 𝒩.graph.nV)
    (edgeLabel : Fin 𝒩.graph.nE → Option (Fin (3 + L)))
    (node : Fin 𝒩.graph.nV) (cutoff : ℕ) (label : Fin (3 + L)) : Prop :=
  (node = 𝒩.source ∧ label.val < 3) ∨
    (∃ e, 𝒩.graph.dst e = node ∧ edgeLabel e = some label) ∨
    ∃ w : Fin L, w.val < cutoff ∧ gateNode w = node ∧ label.val = 3 + w.val

/-- Placement and routing of a feasible generic binary circuit on a multicast network.
Each assigned edge carries one label. Edges with no label carry zero. -/
structure GenericBinaryCircuitOf {N : ℕ} (𝒩 : MulticastNetwork N 3) where
  L : ℕ
  circuit : GenericBinaryCircuit N L
  feasible : circuit.IsFeasible
  gateNode : Fin L → Fin 𝒩.graph.nV
  edgeLabel : Fin 𝒩.graph.nE → Option (Fin (3 + L))
  parentsAvailable : ∀ w : Fin L,
    circuitLabelAvailable 𝒩 gateNode edgeLabel (gateNode w) w.val (circuit.parA w) ∧
    circuitLabelAvailable 𝒩 gateNode edgeLabel (gateNode w) w.val (circuit.parC w)
  edgeAvailable : ∀ e label, edgeLabel e = some label →
    circuitLabelAvailable 𝒩 gateNode edgeLabel (𝒩.graph.src e) L label
  sinkReceives : ∀ j : Fin N, 𝒩.sinks j ≠ 𝒩.source → ∀ k : Fin 3,
    ∃ e, 𝒩.graph.dst e = 𝒩.sinks j ∧ edgeLabel e = some (circuit.sinks j k)

/-- Local availability of the circuit labels yields a scalar linear code for every field
assignment satisfying the gate spans and the sink determinants. -/
theorem GenericBinaryCircuitOf.liftToCode {N : ℕ} {𝒩 : MulticastNetwork N 3}
    (G : GenericBinaryCircuitOf 𝒩) (F : Type*) [Field F]
    (v : Fin (3 + G.L) → (Fin 3 → F))
    (hgate : ∀ w : Fin G.L, v ⟨3 + w.val, by omega⟩ ∈
      Submodule.span F ({v (G.circuit.parA w), v (G.circuit.parC w)} : Set (Fin 3 → F)))
    (hsink : ∀ j : Fin N, Matrix.det
      (Matrix.of ![v (G.circuit.sinks j 0), v (G.circuit.sinks j 1), v (G.circuit.sinks j 2)]) ≠ 0) :
    IsSolvableOver 𝒩 F := by
  let vec (e : Fin 𝒩.graph.nE) : Fin 3 → F := (G.edgeLabel e).elim 0 v
  have havailable (node : Fin 𝒩.graph.nV) (hne : node ≠ 𝒩.source) (cutoff : ℕ) :
      ∀ label, circuitLabelAvailable 𝒩 G.gateNode G.edgeLabel node cutoff label →
        v label ∈ Submodule.span F (vec '' inEdges 𝒩.graph node) := by
    induction cutoff using Nat.strong_induction_on with
    | ind cutoff ih =>
      intro label havail
      rcases havail with ⟨heq, _⟩ | ⟨e, hdst, he⟩ | ⟨w, hw, hnode, hlabel⟩
      · exact (hne heq).elim
      · exact Submodule.subset_span ⟨e, hdst, by simp [vec, he]⟩
      · have hparents := G.parentsAvailable w
        rw [hnode] at hparents
        have ha := ih w.val hw _ hparents.1
        have hc := ih w.val hw _ hparents.2
        have hlabel' : label = ⟨3 + w.val, by omega⟩ := Fin.ext hlabel
        rw [hlabel']
        refine Submodule.span_le.mpr ?_ (hgate w)
        intro x hx
        rcases Set.mem_insert_iff.mp hx with rfl | hx
        · exact ha
        · rw [Set.mem_singleton_iff.mp hx]
          exact hc
  refine ⟨⟨vec, ?_, ?_⟩⟩
  · intro e hsrc
    cases he : G.edgeLabel e with
    | none => simp [vec, he]
    | some label =>
      simpa [vec, he] using (havailable _ hsrc G.L label (G.edgeAvailable e label he))
  · intro j hjs
    have hindep := (linearIndependent_fin3_iff_det_ne_zero _ _ _).mpr (hsink j)
    have htop : Submodule.span F (Set.range fun k : Fin 3 => v (G.circuit.sinks j k)) = ⊤ := by
      have heq : (fun k : Fin 3 => v (G.circuit.sinks j k)) =
          ![v (G.circuit.sinks j 0), v (G.circuit.sinks j 1), v (G.circuit.sinks j 2)] := by
        ext k
        fin_cases k <;> rfl
      rw [heq]
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card hindep, Module.finrank_pi, Fintype.card_fin]
    rw [eq_top_iff, ← htop]
    apply Submodule.span_mono
    rintro _ ⟨k, rfl⟩
    obtain ⟨e, hdst, he⟩ := G.sinkReceives j hjs k
    exact ⟨e, hdst, by simp [vec, he]⟩

/-! ### Lemma 6, Part (1): Transcendence, Projective Distinctness, and Anchors -/

lemma det3_vars_subset {L : ℕ} (u v x : Fin 3 → MvPolynomial (Fin L) ℚ) (w : Fin L)
    (hu : ∀ k, w ∉ (u k).vars) (hv : ∀ k, w ∉ (v k).vars) (hx : ∀ k, w ∉ (x k).vars) :
    w ∉ (Matrix.det (Matrix.of ![u, v, x])).vars := by
  classical
  rw [det3_eq]
  have hsub : ∀ p q : MvPolynomial (Fin L) ℚ, w ∉ p.vars → w ∉ q.vars →
      w ∉ (p + q).vars ∧ w ∉ (p - q).vars ∧ w ∉ (p * q).vars := by
    intro p q hp hq
    refine ⟨fun h => (Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ h)).elim hp hq,
      fun h => by
        rw [sub_eq_add_neg] at h
        rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ h) with h1 | h2
        · exact hp h1
        · rw [neg_eq_neg_one_mul] at h2
          rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2) with h3 | h4
          · rw [show (-1 : MvPolynomial (Fin L) ℚ) = MvPolynomial.C (-1) by simp, MvPolynomial.vars_C] at h3
            exact False.elim (Finset.notMem_empty _ h3)
          · exact hq h4,
      fun h => (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h)).elim hp hq⟩
  have h0 := (hsub _ _ (hsub _ _ (hv 1) (hx 2)).2.2 (hsub _ _ (hv 2) (hx 1)).2.2).2.1
  have h1 := (hsub _ _ (hsub _ _ (hv 0) (hx 2)).2.2 (hsub _ _ (hv 2) (hx 0)).2.2).2.1
  have h2 := (hsub _ _ (hsub _ _ (hv 0) (hx 1)).2.2 (hsub _ _ (hv 1) (hx 0)).2.2).2.1
  have t0 := (hsub _ _ (hu 0) h0).2.2
  have t1 := (hsub _ _ (hu 1) h1).2.2
  have t2 := (hsub _ _ (hu 2) h2).2.2
  exact (hsub _ _ (hsub _ _ t0 t1).2.1 t2).1

lemma minor2_vars_subset {L : ℕ} (p q r s : MvPolynomial (Fin L) ℚ) (w : Fin L)
    (hp : w ∉ p.vars) (hq : w ∉ q.vars) (hr : w ∉ r.vars) (hs : w ∉ s.vars) :
    w ∉ (p * q - r * s).vars := by
  intro h
  rw [sub_eq_add_neg] at h
  rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ h) with h1 | h2
  · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h1)).elim hp hq
  · rw [neg_eq_neg_one_mul] at h2
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2) with h3 | h4
    · rw [show (-1 : MvPolynomial (Fin L) ℚ) = MvPolynomial.C (-1) by simp, MvPolynomial.vars_C] at h3
      exact False.elim (Finset.notMem_empty _ h3)
    · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h4)).elim hr hs

/-- Every label in `C` has a nonzero symbolic vector. -/
lemma GenericBinaryCircuit.symVec_ne_zero {N L : ℕ} (C : GenericBinaryCircuit N L)
    (u : Fin (3 + L)) : C.symVec u ≠ 0 := by
  induction hu : u.val using Nat.strong_induction_on generalizing u with
  | ind m ih =>
    by_cases h0 : u.val = 0
    · rw [show u = ⟨0, by omega⟩ from Fin.ext h0, C.symVec_zero]
      intro h; exact one_ne_zero (congr_fun h 0)
    by_cases h1 : u.val = 1
    · rw [show u = ⟨1, by omega⟩ from Fin.ext h1, C.symVec_one]
      intro h; exact one_ne_zero (congr_fun h 1)
    by_cases h2 : u.val = 2
    · rw [show u = ⟨2, by omega⟩ from Fin.ext h2, C.symVec_two]
      intro h; exact one_ne_zero (congr_fun h 2)
    · let w : Fin L := ⟨u.val - 3, by omega⟩
      have hw_val : w.val = u.val - 3 := rfl
      have hu_eq : u = ⟨3 + w.val, by omega⟩ := Fin.ext (by change u.val = 3 + w.val; omega)
      rw [hu_eq, C.symVec_gate w]
      intro hzero
      have hA_nz := ih (C.parA w).val (by have := C.parA_lt w; omega) (C.parA w) rfl
      apply hA_nz; funext k
      have hk := congr_fun hzero k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
      have hAv : w ∉ (C.symVec (C.parA w) k).vars := fun h => by
        have := C.symVec_vars_lt (C.parA w) k w h; have := C.parA_lt w; omega
      have hCv : w ∉ (C.symVec (C.parC w) k).vars := fun h => by
        have := C.symVec_vars_lt (C.parC w) k w h; have := C.parC_lt w; omega
      exact (mvPoly_add_X_mul_eq_zero hAv hCv hk).1

/-- Helper: `SymPropEq` is transitive for nonzero vectors in an integral domain. -/
lemma symPropEq_trans_of_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    {a b c : Fin 3 → R} (hb : b ≠ 0)
    (hab : a 0 * b 1 = a 1 * b 0 ∧ a 0 * b 2 = a 2 * b 0 ∧ a 1 * b 2 = a 2 * b 1)
    (hbc : b 0 * c 1 = b 1 * c 0 ∧ b 0 * c 2 = b 2 * c 0 ∧ b 1 * c 2 = b 2 * c 1) :
    a 0 * c 1 = a 1 * c 0 ∧ a 0 * c 2 = a 2 * c 0 ∧ a 1 * c 2 = a 2 * c 1 := by
  have hb_ex : b 0 ≠ 0 ∨ b 1 ≠ 0 ∨ b 2 ≠ 0 := by
    by_contra hno; push Not at hno
    apply hb; ext k; fin_cases k <;> simp [hno]
  rcases hb_ex with hb0 | hb1 | hb2
  · refine ⟨?_, ?_, ?_⟩
    · apply mul_left_cancel₀ hb0; linear_combination c 0 * hab.1 + a 0 * hbc.1
    · apply mul_left_cancel₀ hb0; linear_combination c 0 * hab.2.1 + a 0 * hbc.2.1
    · apply mul_left_cancel₀ hb0
      have h1 : b 0 * (a 1 * c 2) = a 0 * (b 1 * c 2) := by linear_combination -c 2 * hab.1
      have h2 : b 0 * (a 2 * c 1) = a 0 * (b 2 * c 1) := by linear_combination -c 1 * hab.2.1
      rw [h1, h2, hbc.2.2]
  · refine ⟨?_, ?_, ?_⟩
    · apply mul_left_cancel₀ hb1; linear_combination c 1 * hab.1 + a 1 * hbc.1
    · apply mul_left_cancel₀ hb1
      have h1 : b 1 * (a 0 * c 2) = a 1 * (b 0 * c 2) := by linear_combination c 2 * hab.1
      have h2 : b 1 * (a 2 * c 0) = a 1 * (b 2 * c 0) := by linear_combination -c 0 * hab.2.2
      rw [h1, h2, hbc.2.1]
    · apply mul_left_cancel₀ hb1; linear_combination c 1 * hab.2.2 + a 1 * hbc.2.2
  · refine ⟨?_, ?_, ?_⟩
    · apply mul_left_cancel₀ hb2
      have h1 : b 2 * (a 0 * c 1) = a 2 * (b 0 * c 1) := by linear_combination c 1 * hab.2.1
      have h2 : b 2 * (a 1 * c 0) = a 2 * (b 1 * c 0) := by linear_combination c 0 * hab.2.2
      rw [h1, h2, hbc.1]
    · apply mul_left_cancel₀ hb2; linear_combination c 2 * hab.2.1 + a 2 * hbc.2.1
    · apply mul_left_cancel₀ hb2; linear_combination c 2 * hab.2.2 + a 2 * hbc.2.2

/-- **Lemma 6(1a)** (`lem:prune`): Distinct labels in `C` are symbolically projectively distinct,
and every gate `3 + w` lies on a line `overline{g_u g_v}` (`u < v < 3 + w`) ONLY if
`g_{a_w}` and `g_{c_w}` both lie on `overline{g_u g_v}` (i.e., `overline{g_u g_v} = ℒ_w`). -/
theorem lemma6_part1_distinct_and_lines {N L : ℕ} (C : GenericBinaryCircuit N L) :
    (∀ u v : Fin (3 + L), u ≠ v → ¬ C.SymPropEq u v) ∧
    (∀ (w : Fin L) (u v : Fin (3 + L)),
      u.val < 3 + w.val → v.val < 3 + w.val →
      C.SymCollinear u v ⟨3 + w.val, by omega⟩ →
      C.SymCollinear u v (C.parA w) ∧ C.SymCollinear u v (C.parC w)) := by
  have hdist : ∀ u v : Fin (3 + L), u ≠ v → ¬ C.SymPropEq u v := by
    -- Prove by strong induction on max u.val v.val
    suffices hlt : ∀ v : Fin (3 + L), ∀ u : Fin (3 + L), u.val < v.val → ¬ C.SymPropEq u v by
      intro u v huv
      rcases lt_or_gt_of_ne (fun h => huv (Fin.ext h)) with h | h
      · exact hlt v u h
      · intro hpeq
        exact hlt u v h ⟨by linear_combination -hpeq.1, by linear_combination -hpeq.2.1, by linear_combination -hpeq.2.2⟩
    intro v
    induction hv : v.val using Nat.strong_induction_on generalizing v with
    | ind m ih =>
      intro u huv hpeq
      by_cases hv1 : v.val = 1
      · have hu0_val : u.val = 0 := by omega
        have hu0 : u = ⟨0, by omega⟩ := Fin.ext hu0_val
        have hv' : v = ⟨1, by omega⟩ := Fin.ext hv1
        rw [hu0, hv'] at hpeq
        have := hpeq.1; rw [C.symVec_zero, C.symVec_one] at this; simp at this
      by_cases hv2 : v.val = 2
      · have hv' : v = ⟨2, by omega⟩ := Fin.ext hv2
        by_cases hu0 : u.val = 0
        · have hu0' : u = ⟨0, by omega⟩ := Fin.ext hu0
          have h1 := hpeq.2.1
          have hsu : C.symVec u = ![1, 0, 0] := by rw [hu0']; exact C.symVec_zero
          have hsv : C.symVec v = ![0, 0, 1] := by rw [hv']; exact C.symVec_two
          rw [hsu, hsv] at h1; simp at h1
        · have hu1_val : u.val = 1 := by omega
          have hu1' : u = ⟨1, by omega⟩ := Fin.ext hu1_val
          have h1 := hpeq.2.2
          have hsu : C.symVec u = ![0, 1, 0] := by rw [hu1']; exact C.symVec_one
          have hsv : C.symVec v = ![0, 0, 1] := by rw [hv']; exact C.symVec_two
          rw [hsu, hsv] at h1; simp at h1
      · -- v = 3 + w for w : Fin L
        have hv3 : 3 ≤ v.val := by omega
        let w : Fin L := ⟨v.val - 3, by omega⟩
        have hv_eq : v = ⟨3 + w.val, by omega⟩ := Fin.ext (by simp [w]; omega)
        rw [hv_eq] at hpeq
        have hgate := C.symVec_gate w
        -- Extract all three 2×2 minor equations: M(u, a_w) + X_w * M(u, c_w) = 0!
        have hvar_u : ∀ k, w ∉ (C.symVec u k).vars := fun k h => by
          have := C.symVec_vars_lt u k w h; simp [w] at this; omega
        have hvar_A : ∀ k, w ∉ (C.symVec (C.parA w) k).vars := fun k h => by
          have := C.symVec_vars_lt (C.parA w) k w h; have := C.parA_lt w; omega
        have hvar_C : ∀ k, w ∉ (C.symVec (C.parC w) k).vars := fun k h => by
          have := C.symVec_vars_lt (C.parC w) k w h; have := C.parC_lt w; omega
        have hminor : ∀ i j : Fin 3,
            C.symVec u i * C.symVec ⟨3 + w.val, by omega⟩ j =
            C.symVec u j * C.symVec ⟨3 + w.val, by omega⟩ i →
            (C.symVec u i * C.symVec (C.parA w) j = C.symVec u j * C.symVec (C.parA w) i) ∧
            (C.symVec u i * C.symVec (C.parC w) j = C.symVec u j * C.symVec (C.parC w) i) := by
          intro i j heq
          rw [hgate] at heq
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at heq
          have hlin : (C.symVec u i * C.symVec (C.parA w) j - C.symVec u j * C.symVec (C.parA w) i) +
              MvPolynomial.X w * (C.symVec u i * C.symVec (C.parC w) j - C.symVec u j * C.symVec (C.parC w) i) = 0 := by
            linear_combination heq
          have hpair := mvPoly_add_X_mul_eq_zero
            (minor2_vars_subset _ _ _ _ w (hvar_u i) (hvar_A j) (hvar_u j) (hvar_A i))
            (minor2_vars_subset _ _ _ _ w (hvar_u i) (hvar_C j) (hvar_u j) (hvar_C i)) hlin
          exact ⟨sub_eq_zero.mp hpair.1, sub_eq_zero.mp hpair.2⟩
        have hm01 := hminor 0 1 hpeq.1
        have hm02 := hminor 0 2 hpeq.2.1
        have hm12 := hminor 1 2 hpeq.2.2
        have hpeq_uA : C.SymPropEq u (C.parA w) := ⟨hm01.1, hm02.1, hm12.1⟩
        have hpeq_uC : C.SymPropEq u (C.parC w) := ⟨hm01.2, hm02.2, hm12.2⟩
        -- By transitivity through nonzero C.symVec u, C.SymPropEq (C.parA w) (C.parC w)!
        have hpeq_AC : C.SymPropEq (C.parA w) (C.parC w) :=
          symPropEq_trans_of_ne_zero (C.symVec_ne_zero u)
            ⟨by linear_combination -hpeq_uA.1, by linear_combination -hpeq_uA.2.1, by linear_combination -hpeq_uA.2.2⟩ hpeq_uC
        -- Contradicts IH since parA w ≠ parC w and both < v!
        have hw_val : w.val = v.val - 3 := rfl
        rcases lt_or_gt_of_ne (fun h => C.par_ne w (Fin.ext h)) with hlt | hgt
        · exact ih (C.parC w).val (by have := C.parC_lt w; omega) (C.parC w) rfl (C.parA w) hlt hpeq_AC
        · exact ih (C.parA w).val (by have := C.parA_lt w; omega) (C.parA w) rfl (C.parC w) hgt
            ⟨by linear_combination -hpeq_AC.1, by linear_combination -hpeq_AC.2.1, by linear_combination -hpeq_AC.2.2⟩
  refine ⟨hdist, ?_⟩
  intro w u v hu hv hcol
  unfold GenericBinaryCircuit.SymCollinear at hcol ⊢
  rw [C.symVec_gate w] at hcol
  have hlin : Matrix.det (Matrix.of ![C.symVec u, C.symVec v, C.symVec (C.parA w)]) +
      MvPolynomial.X w * Matrix.det (Matrix.of ![C.symVec u, C.symVec v, C.symVec (C.parC w)]) = 0 := by
    rw [det3_eq] at hcol; rw [det3_eq, det3_eq]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hcol
    linear_combination hcol
  have hvar_u : ∀ k, w ∉ (C.symVec u k).vars := fun k h => by have := C.symVec_vars_lt u k w h; omega
  have hvar_v : ∀ k, w ∉ (C.symVec v k).vars := fun k h => by have := C.symVec_vars_lt v k w h; omega
  have hvar_A : ∀ k, w ∉ (C.symVec (C.parA w) k).vars := fun k h => by
    have := C.symVec_vars_lt (C.parA w) k w h; have := C.parA_lt w; omega
  have hvar_C : ∀ k, w ∉ (C.symVec (C.parC w) k).vars := fun k h => by
    have := C.symVec_vars_lt (C.parC w) k w h; have := C.parC_lt w; omega
  exact mvPoly_add_X_mul_eq_zero
    (det3_vars_subset _ _ _ w hvar_u hvar_v hvar_A)
    (det3_vars_subset _ _ _ w hvar_u hvar_v hvar_C) hlin

/-! ### Lemma 6, Part (2): Backward Pair-Pruning (`|K_kept| ≤ 2M`) -/

/-- **Lemma 6(2)** (`lem:prune`): Given any marked set `marked : Finset (Fin (3 + L))` of size
`M` containing `{0, 1, 2}` (and in particular all anchors and sink labels), backward pair-pruning
produces a subset `K_kept ⊆ Fin L` of at most `2 * M` kept gates and a substitution map
`subst : Fin (3 + L) → Fin (3 + L)` such that:
1. Every marked label `u ∈ marked` is kept (`subst u = u`, and if `u = 3 + w` then `w ∈ K_kept`);
2. Every kept gate `w ∈ K_kept` has `subst (3 + w) = 3 + w`, and its two final parents
   `a_fin w := subst (parA w)` and `c_fin w := subst (parC w)` are distinct, strictly earlier
   than `3 + w`, and lie in `{0, 1, 2} ∪ {3 + w' | w' ∈ K_kept}`;
3. Every unkept gate `w ∉ K_kept` satisfies `subst (3 + w) = subst (parA w)` or
   `subst (3 + w) = subst (parC w)` (so it copies one of its two parents, preserving membership
   on its unique mixing line!). -/
theorem lemma6_part2_backward_pruning {N L : ℕ} (C : GenericBinaryCircuit N L)
    (marked : Finset (Fin (3 + L)))
    (hsrc_marked : ∀ u : Fin (3 + L), u.val < 3 → u ∈ marked) :
    ∃ (K_kept : Finset (Fin L)) (subst : Fin (3 + L) → Fin (3 + L)),
      K_kept.card ≤ 2 * marked.card ∧
      (∀ u ∈ marked, subst u = u) ∧
      (∀ w : Fin L, (⟨3 + w.val, by omega⟩ : Fin (3 + L)) ∈ marked → w ∈ K_kept) ∧
      (∀ w ∈ K_kept,
        subst ⟨3 + w.val, by omega⟩ = ⟨3 + w.val, by omega⟩ ∧
        subst (C.parA w) ≠ subst (C.parC w) ∧
        (subst (C.parA w)).val < 3 + w.val ∧
        (subst (C.parC w)).val < 3 + w.val ∧
        ((subst (C.parA w)).val < 3 ∨ ∃ w' ∈ K_kept, subst (C.parA w) = ⟨3 + w'.val, by omega⟩) ∧
        ((subst (C.parC w)).val < 3 ∨ ∃ w' ∈ K_kept, subst (C.parC w) = ⟨3 + w'.val, by omega⟩)) ∧
      (∀ w : Fin L, w ∉ K_kept →
        subst ⟨3 + w.val, by omega⟩ = subst (C.parA w) ∨
        subst ⟨3 + w.val, by omega⟩ = subst (C.parC w)) := by
  classical
  -- Sweep backwards for t = L down to 0 (induction on d = L - t from d = 0 to L)!
  -- State after processing gates w ≥ t:
  --   K : Finset (Fin L) of kept gates with w.val ≥ t
  --   E : Finset (Sym2 (Fin (3 + L))) of active unordered pairs {x, y} with x ≠ y and x.val, y.val < 3 + t
  --   stepChoice : Fin L → Fin (3 + L) for unkept gates w ≥ t choosing one parent ∈ {parA w, parC w}
  --   Potential invariant: (K.filter (fun w => ⟨3+w, _⟩ ∉ marked)).card + E.card ≤
  --                        (K.filter (fun w => ⟨3+w, _⟩ ∈ marked)).card!
  -- Wait: that potential invariant IMMEDIATELY gives |K_unmarked| ≤ |K_marked| ≤ |marked|,
  -- hence |K| = |K_marked| + |K_unmarked| ≤ 2 * |marked|!!
  -- And we track for each kept gate w ≥ t its current substituted parent pair (curA w, curC w)!
  have hsweep : ∀ d : ℕ, d ≤ L →
      ∃ (K : Finset (Fin L))
        (E : Finset (Finset (Fin (3 + L))))
        (curA curC : Fin L → Fin (3 + L))
        (substMap : Fin (3 + L) → Fin (3 + L)),
        (∀ w ∈ K, L - d ≤ w.val) ∧
        (∀ w : Fin L, L - d ≤ w.val → (⟨3 + w.val, by omega⟩ : Fin (3 + L)) ∈ marked → w ∈ K) ∧
        (∀ e ∈ E, e.card = 2 ∧ ∀ x ∈ e, x.val < 3 + (L - d)) ∧
        (K.filter fun w => (⟨3 + w.val, by omega⟩ : Fin (3 + L)) ∉ marked).card + E.card ≤
          (K.filter fun w => (⟨3 + w.val, by omega⟩ : Fin (3 + L)) ∈ marked).card ∧
        (∀ w ∈ K,
          curA w ≠ curC w ∧
          (curA w).val < 3 + w.val ∧ (curC w).val < 3 + w.val ∧
          ((curA w).val < 3 + (L - d) ∨ ∃ w' ∈ K, curA w = ⟨3 + w'.val, by omega⟩) ∧
          ((curC w).val < 3 + (L - d) ∨ ∃ w' ∈ K, curC w = ⟨3 + w'.val, by omega⟩) ∧
          ((curA w).val < 3 + (L - d) → (curC w).val < 3 + (L - d) → ({curA w, curC w} : Finset (Fin (3 + L))) ∈ E)) ∧
        (∀ u : Fin (3 + L), u.val < 3 + (L - d) → substMap u = u) ∧
        (∀ w ∈ K, substMap ⟨3 + w.val, by omega⟩ = ⟨3 + w.val, by omega⟩ ∧
          curA w = substMap (C.parA w) ∧ curC w = substMap (C.parC w)) ∧
        (∀ w : Fin L, L - d ≤ w.val → w ∉ K →
          substMap ⟨3 + w.val, by omega⟩ = substMap (C.parA w) ∨
          substMap ⟨3 + w.val, by omega⟩ = substMap (C.parC w)) := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨∅, ∅, C.parA, C.parC, id, by simp, fun w hw => by omega, by simp, by simp, by simp,
        fun u _ => rfl, by simp, fun w hw => by omega⟩
    | succ d ih =>
      intro hdL
      rcases ih (by omega) with ⟨K, E, curA, curC, substMap, hK_ge, hK_mark, hE_inv, hpot, hcur,
        hsub_lt, hsub_kept, hsub_byp⟩
      let w0 : Fin L := ⟨L - (d + 1), by omega⟩
      let u0 : Fin (3 + L) := ⟨3 + w0.val, by omega⟩
      have hw0_val : w0.val = L - (d + 1) := rfl
      have hu0_val : u0.val = 3 + (L - (d + 1)) := rfl
      have ht_eq : 3 + (L - d) = u0.val + 1 := by omega
      let E_inc := E.filter fun e => u0 ∈ e
      let E_non := E.filter fun e => u0 ∉ e
      have hE_split : E_inc.card + E_non.card = E.card := Finset.card_filter_add_card_filter_not _
      by_cases hkeep : u0 ∈ marked ∨ 2 ≤ E_inc.card
      · -- Keep w0: K' = insert w0 K, E' = insert {parA w0, parC w0} E_non
        have hw0_not_K : w0 ∉ K := fun h => by have := hK_ge w0 h; simp [w0] at this; omega
        let K' := insert w0 K
        let E' := insert ({C.parA w0, C.parC w0} : Finset (Fin (3 + L))) E_non
        refine ⟨K', E', Function.update curA w0 (C.parA w0), Function.update curC w0 (C.parC w0),
          substMap, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hwK
          · simp [w0]
          · have := hK_ge w hwK; omega
        · intro w hw hm
          by_cases hww0 : w = w0
          · rw [hww0]; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (hK_mark w (by have : w.val ≠ w0.val := fun h => hww0 (Fin.ext h); simp [w0] at this; omega) hm)
        · intro e he
          rcases Finset.mem_insert.mp he with rfl | henon
          · refine ⟨Finset.card_pair (C.par_ne w0), fun x hx => ?_⟩
            rcases Finset.mem_insert.mp hx with rfl | hxC
            · exact C.parA_lt w0
            · rw [Finset.mem_singleton.mp hxC]; exact C.parC_lt w0
          · have heE := (Finset.mem_filter.mp henon).1
            have hnot := (Finset.mem_filter.mp henon).2
            refine ⟨(hE_inv e heE).1, fun x hx => ?_⟩
            have hlt := (hE_inv e heE).2 x hx
            have hne : x ≠ u0 := fun h => hnot (h ▸ hx)
            have : x.val ≠ u0.val := fun h => hne (Fin.ext h)
            simp [u0, w0] at this ht_eq; omega
        · -- Potential check!
          have hE'_le : E'.card ≤ E_non.card + 1 := Finset.card_insert_le _ _
          by_cases hm : u0 ∈ marked
          · have h1 : (K'.filter fun w => (⟨3 + w.val, by omega⟩ : Fin (3 + L)) ∉ marked) =
                (K.filter fun w => (⟨3 + w.val, by omega⟩ : Fin (3 + L)) ∉ marked) := by
              ext w; simp only [K', Finset.mem_filter, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hwK, hnm⟩
                · exact absurd hm hnm
                · exact ⟨hwK, hnm⟩
              · rintro ⟨hwK, hnm⟩; exact ⟨Or.inr hwK, hnm⟩
            have h2 : (K'.filter fun w => (⟨3 + w.val, by omega⟩ : Fin (3 + L)) ∈ marked).card =
                (K.filter fun w => (⟨3 + w.val, by omega⟩ : Fin (3 + L)) ∈ marked).card + 1 := by
              have hfilt : (K'.filter fun w => (⟨3 + w.val, by omega⟩ : Fin (3 + L)) ∈ marked) =
                  insert w0 (K.filter fun w => (⟨3 + w.val, by omega⟩ : Fin (3 + L)) ∈ marked) := by
                ext w; simp only [K', Finset.mem_filter, Finset.mem_insert]
                constructor
                · rintro ⟨rfl | hwK, hmw⟩
                  · exact Or.inl rfl
                  · exact Or.inr ⟨hwK, hmw⟩
                · rintro (rfl | ⟨hwK, hmw⟩)
                  · exact ⟨Or.inl rfl, hm⟩
                  · exact ⟨Or.inr hwK, hmw⟩
              rw [hfilt, Finset.card_insert_of_notMem (fun h => hw0_not_K (Finset.mem_filter.mp h).1)]
            rw [h1, h2]; omega
          · have hEinc2 : 2 ≤ E_inc.card := hkeep.resolve_left hm
            have h1 : (K'.filter fun w => (⟨3 + w.val, by omega⟩ : Fin (3 + L)) ∉ marked).card =
                (K.filter fun w => (⟨3 + w.val, by omega⟩ : Fin (3 + L)) ∉ marked).card + 1 := by
              have hfilt : (K'.filter fun w => (⟨3 + w.val, by omega⟩ : Fin (3 + L)) ∉ marked) =
                  insert w0 (K.filter fun w => (⟨3 + w.val, by omega⟩ : Fin (3 + L)) ∉ marked) := by
                ext w; simp only [K', Finset.mem_filter, Finset.mem_insert]
                constructor
                · rintro ⟨rfl | hwK, hnm⟩
                  · exact Or.inl rfl
                  · exact Or.inr ⟨hwK, hnm⟩
                · rintro (rfl | ⟨hwK, hnm⟩)
                  · exact ⟨Or.inl rfl, hm⟩
                  · exact ⟨Or.inr hwK, hnm⟩
              rw [hfilt, Finset.card_insert_of_notMem (fun h => hw0_not_K (Finset.mem_filter.mp h).1)]
            have h2 : (K'.filter fun w => (⟨3 + w.val, by omega⟩ : Fin (3 + L)) ∈ marked) =
                (K.filter fun w => (⟨3 + w.val, by omega⟩ : Fin (3 + L)) ∈ marked) := by
              ext w; simp only [K', Finset.mem_filter, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hwK, hmw⟩
                · exact absurd hmw hm
                · exact ⟨hwK, hmw⟩
              · rintro ⟨hwK, hmw⟩; exact ⟨Or.inr hwK, hmw⟩
            rw [h1, h2]; omega
        · intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hwK
          · simp only [Function.update_self]
            refine ⟨C.par_ne w0, C.parA_lt w0, C.parC_lt w0,
              Or.inl (C.parA_lt w0), Or.inl (C.parC_lt w0), fun _ _ => Finset.mem_insert_self _ _⟩
          · have hne : w ≠ w0 := fun h => hw0_not_K (h ▸ hwK)
            simp only [Function.update_of_ne hne]
            rcases hcur w hwK with ⟨hneAC, hAlt, hClt, hAok, hCok, hAE⟩
            refine ⟨hneAC, hAlt, hClt, ?_, ?_, ?_⟩
            · rcases hAok with hlt | ⟨w', hw'K, heq⟩
              · by_cases hA0 : curA w = u0
                · exact Or.inr ⟨w0, Finset.mem_insert_self _ _, hA0⟩
                · left; have : (curA w).val ≠ u0.val := fun h => hA0 (Fin.ext h); simp [u0, w0] at this ht_eq; omega
              · exact Or.inr ⟨w', Finset.mem_insert_of_mem hw'K, heq⟩
            · rcases hCok with hlt | ⟨w', hw'K, heq⟩
              · by_cases hC0 : curC w = u0
                · exact Or.inr ⟨w0, Finset.mem_insert_self _ _, hC0⟩
                · left; have : (curC w).val ≠ u0.val := fun h => hC0 (Fin.ext h); simp [u0, w0] at this ht_eq; omega
              · exact Or.inr ⟨w', Finset.mem_insert_of_mem hw'K, heq⟩
            · intro hA_lt hC_lt
              have hA_ne : curA w ≠ u0 := fun h => by rw [h] at hA_lt; omega
              have hC_ne : curC w ≠ u0 := fun h => by rw [h] at hC_lt; omega
              have hmemE := hAE (by omega) (by omega)
              refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hmemE, ?_⟩)
              simp [hA_ne.symm, hC_ne.symm]
        · intro u hu; exact hsub_lt u (by omega)
        · intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hwK
          · simp only [Function.update_self]
            refine ⟨hsub_lt u0 (by omega), (hsub_lt (C.parA w0) (by have := C.parA_lt w0; omega)).symm,
              (hsub_lt (C.parC w0) (by have := C.parC_lt w0; omega)).symm⟩
          · have hne : w ≠ w0 := fun h => hw0_not_K (h ▸ hwK)
            simp only [Function.update_of_ne hne]
            exact hsub_kept w hwK
        · intro w hw hnotK'
          have hne : w ≠ w0 := fun h => hnotK' (h ▸ Finset.mem_insert_self _ _)
          have hnotK : w ∉ K := fun h => hnotK' (Finset.mem_insert_of_mem h)
          exact hsub_byp w (by have : w.val ≠ w0.val := fun h => hne (Fin.ext h); simp [w0] at this; omega) hnotK
      · -- Bypass w0: u0 ∉ marked and E_inc.card ≤ 1!
        push Not at hkeep
        rcases hkeep with ⟨hnotM, hEinc1⟩
        have hw0_not_K : w0 ∉ K := fun h => by have := hK_ge w0 h; simp [w0] at this; omega
        have hex_p0 : ∃ p0 : Fin (3 + L), (p0 = C.parA w0 ∨ p0 = C.parC w0) ∧
            ∀ e ∈ E_inc, p0 ∉ e := by
          by_cases hemp : E_inc = ∅
          · exact ⟨C.parA w0, Or.inl rfl, by simp [hemp]⟩
          · have hcard1 : E_inc.card = 1 := by
              have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hemp); omega
            obtain ⟨e0, he0⟩ := Finset.card_eq_one.mp hcard1
            have he0_mem : e0 ∈ E_inc := by rw [he0]; exact Finset.mem_singleton_self e0
            have he0_E : e0 ∈ E := (Finset.mem_filter.mp he0_mem).1
            have hu0_e0 : u0 ∈ e0 := (Finset.mem_filter.mp he0_mem).2
            have he0_card2 : e0.card = 2 := (hE_inv e0 he0_E).1
            by_cases hA_in : C.parA w0 ∈ e0
            · refine ⟨C.parC w0, Or.inr rfl, fun e he hC_in => ?_⟩
              rw [he0, Finset.mem_singleton] at he; subst he
              have hne1 : u0 ≠ C.parA w0 := fun h => by have := C.parA_lt w0; rw [← h] at this; simp [u0] at this
              have hne2 : u0 ≠ C.parC w0 := fun h => by have := C.parC_lt w0; rw [← h] at this; simp [u0] at this
              have hsub : ({u0, C.parA w0, C.parC w0} : Finset _) ⊆ e := by
                intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl | rfl <;> assumption
              have hcard3 : ({u0, C.parA w0, C.parC w0} : Finset _).card = 3 := by
                rw [Finset.card_insert_of_notMem, Finset.card_pair (C.par_ne w0)]
                simp [hne1, hne2]
              have := Finset.card_le_card hsub; omega
            · exact ⟨C.parA w0, Or.inl rfl, fun e he hA => hA_in ((Finset.mem_singleton.mp (he0 ▸ he)) ▸ hA)⟩
        rcases hex_p0 with ⟨p0, hp0_par, hp0_av⟩
        have hp0_lt : p0.val < 3 + w0.val := by
          rcases hp0_par with rfl | rfl; exact C.parA_lt w0; exact C.parC_lt w0
        let subPair : Finset (Fin (3 + L)) → Finset (Fin (3 + L)) := fun e =>
          e.image fun x => if x = u0 then p0 else x
        let E' := E.image subPair
        let curA' : Fin L → Fin (3 + L) := fun w => if curA w = u0 then p0 else curA w
        let curC' : Fin L → Fin (3 + L) := fun w => if curC w = u0 then p0 else curC w
        let substMap' : Fin (3 + L) → Fin (3 + L) := fun x => if substMap x = u0 then p0 else substMap x
        refine ⟨K, E', curA', curC', substMap', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro w hw; have := hK_ge w hw; omega
        · intro w hw hm
          by_cases hww0 : w = w0
          · subst hww0; exact absurd hm hnotM
          · exact hK_mark w (by have : w.val ≠ w0.val := fun h => hww0 (Fin.ext h); simp [w0] at this; omega) hm
        · intro e' he'
          rcases Finset.mem_image.mp he' with ⟨e, heE, rfl⟩
          refine ⟨?_, ?_⟩
          · rw [Finset.card_image_of_injOn]
            · exact (hE_inv e heE).1
            · intro x hx y hy hxy
              by_cases hxu : x = u0 <;> by_cases hyu : y = u0
              · rw [hxu, hyu]
              · exfalso
                simp only [hxu, hyu, ↓reduceIte] at hxy
                exact hp0_av e (Finset.mem_filter.mpr ⟨heE, hxu ▸ hx⟩) (hxy ▸ hy)
              · exfalso
                simp only [hxu, hyu, ↓reduceIte] at hxy
                exact hp0_av e (Finset.mem_filter.mpr ⟨heE, hyu ▸ hy⟩) (hxy.symm ▸ hx)
              · simpa [hxu, hyu] using hxy
          · intro x hx
            rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
            by_cases hyu : y = u0
            · simpa [hyu, w0] using hp0_lt
            · simp only [hyu, ↓reduceIte]
              have hlt := (hE_inv e heE).2 y hy
              have hne : y.val ≠ u0.val := fun h => hyu (Fin.ext h)
              simp [u0, w0] at hne ht_eq; omega
        · exact le_trans (Nat.add_le_add_left Finset.card_image_le _) hpot
        · intro w hwK
          rcases hcur w hwK with ⟨hneAC, hAlt, hClt, hAok, hCok, hAE⟩
          have hw_gt : w0.val < w.val := by
            have h1 := hK_ge w hwK; omega
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · dsimp only [curA', curC']
            by_cases hA0 : curA w = u0 <;> by_cases hC0 : curC w = u0
            · exact absurd (hA0.trans hC0.symm) hneAC
            · simp only [hA0, hC0, ↓reduceIte]
              intro hEq
              have hmemE := hAE (by rw [hA0]; omega) (by rw [← hEq]; omega)
              exact hp0_av _ (Finset.mem_filter.mpr ⟨hmemE, by simp [hA0]⟩) (by simp [hEq])
            · simp only [hA0, hC0, ↓reduceIte]
              intro hEq
              have hmemE := hAE (by rw [hEq]; omega) (by rw [hC0]; omega)
              exact hp0_av _ (Finset.mem_filter.mpr ⟨hmemE, by simp [hC0]⟩) (by simp [hEq])
            · simpa [hA0, hC0] using hneAC
          · dsimp only [curA']; split_ifs
            · omega
            · exact hAlt
          · dsimp only [curC']; split_ifs
            · omega
            · exact hClt
          · dsimp only [curA']; split_ifs with hA0
            · exact Or.inl hp0_lt
            · rcases hAok with hlt | hkept
              · left; have : (curA w).val ≠ u0.val := fun h => hA0 (Fin.ext h); omega
              · exact Or.inr hkept
          · dsimp only [curC']; split_ifs with hC0
            · exact Or.inl hp0_lt
            · rcases hCok with hlt | hkept
              · left; have : (curC w).val ≠ u0.val := fun h => hC0 (Fin.ext h); omega
              · exact Or.inr hkept
          · intro hA'_lt hC'_lt
            have hA_lt : (curA w).val < 3 + (L - d) := by
              dsimp only [curA'] at hA'_lt; split_ifs at hA'_lt with hA0
              · rw [hA0]; omega
              · omega
            have hC_lt : (curC w).val < 3 + (L - d) := by
              dsimp only [curC'] at hC'_lt; split_ifs at hC'_lt with hC0
              · rw [hC0]; omega
              · omega
            have hmemE := hAE hA_lt hC_lt
            refine Finset.mem_image.mpr ⟨{curA w, curC w}, hmemE, ?_⟩
            ext x; simp [subPair, curA', curC']
        · intro u hu
          have hsu : substMap u = u := hsub_lt u (by omega)
          have hne : u ≠ u0 := fun h => by rw [h] at hu; omega
          dsimp only [substMap']; rw [hsu, if_neg hne]
        · intro w hwK
          rcases hsub_kept w hwK with ⟨hfix, hAeq, hCeq⟩
          have hne : (⟨3 + w.val, by omega⟩ : Fin (3 + L)) ≠ u0 := fun h => by
            have hval : (⟨3 + w.val, by omega⟩ : Fin (3 + L)).val = u0.val := congr_arg Fin.val h
            have := hK_ge w hwK; dsimp only at hval; omega
          refine ⟨by dsimp only [substMap']; rw [hfix, if_neg hne],
            by dsimp only [curA', substMap']; rw [hAeq],
            by dsimp only [curC', substMap']; rw [hCeq]⟩
        · intro w hw hnotK
          by_cases hww0 : w = w0
          · subst hww0
            have hsu0 : substMap u0 = u0 := hsub_lt u0 (by omega)
            have hsp0 : substMap p0 = p0 := hsub_lt p0 (by simp [w0] at hp0_lt; omega)
            have hp0_ne : p0 ≠ u0 := fun h => by rw [h] at hp0_lt; simp [u0] at hp0_lt
            have hleft : substMap' u0 = p0 := by dsimp only [substMap']; rw [hsu0, if_pos rfl]
            have hright : substMap' p0 = p0 := by dsimp only [substMap']; rw [hsp0, if_neg hp0_ne]
            rcases hp0_par with h | h
            · left; change substMap' u0 = substMap' (C.parA w0); rw [hleft, ← h, hright]
            · right; change substMap' u0 = substMap' (C.parC w0); rw [hleft, ← h, hright]
          · have hge : L - d ≤ w.val := by
              have : w.val ≠ w0.val := fun h => hww0 (Fin.ext h); simp [w0] at this; omega
            rcases hsub_byp w hge hnotK with h | h
            · left; dsimp only [substMap']; rw [h]
            · right; dsimp only [substMap']; rw [h]
  -- Extract result at d = L (t = 0)!
  obtain ⟨K, E, curA, curC, substMap, _, hK_mark, _, hpot, hcur, hsub_lt, hsub_kept, hsub_byp⟩ :=
    hsweep L (le_refl L)
  have hK_card : K.card ≤ 2 * marked.card := by
    have hsplit : (K.filter fun w => (⟨3 + w.val, by omega⟩ : Fin (3 + L)) ∈ marked).card +
        (K.filter fun w => (⟨3 + w.val, by omega⟩ : Fin (3 + L)) ∉ marked).card = K.card :=
      Finset.card_filter_add_card_filter_not _
    have hmark_le : (K.filter fun w => (⟨3 + w.val, by omega⟩ : Fin (3 + L)) ∈ marked).card ≤ marked.card := by
      let f : Fin L → Fin (3 + L) := fun w => ⟨3 + w.val, by omega⟩
      have hf_inj : Function.Injective f := fun a b h => Fin.ext (by have := congr_arg Fin.val h; simp [f] at this; omega)
      calc (K.filter fun w => f w ∈ marked).card
          = ((K.filter fun w => f w ∈ marked).image f).card := (Finset.card_image_of_injective _ hf_inj).symm
        _ ≤ marked.card := Finset.card_le_card (Finset.image_subset_iff.mpr fun w hw => (Finset.mem_filter.mp hw).2)
    omega
  refine ⟨K, substMap, hK_card, ?_, fun w hm => hK_mark w (by simp) hm, ?_,
    fun w hnotK => hsub_byp w (by simp) hnotK⟩
  · intro u hu
    by_cases hu3 : u.val < 3
    · exact hsub_lt u (by omega)
    · let w : Fin L := ⟨u.val - 3, by omega⟩
      have hu_eq : u = ⟨3 + w.val, by omega⟩ := Fin.ext (by simp [w]; omega)
      rw [hu_eq] at hu ⊢
      exact (hsub_kept w (hK_mark w (by simp) hu)).1
  · intro w hwK
    rcases hcur w hwK with ⟨hneAC, hAlt, hClt, hAok, hCok, _⟩
    rcases hsub_kept w hwK with ⟨hfix, hAeq, hCeq⟩
    rw [hAeq] at hneAC hAlt hAok
    rw [hCeq] at hneAC hClt hCok
    exact ⟨hfix, hneAC, hAlt, hClt, by simpa using hAok, by simpa using hCok⟩

/-! ### Lemma 6, Part (3): Degeneracy `k`-Coloring of `G_conf` -/

/-- Any finite simple graph on `V` with at most `E` undirected edges (represented as a finite set
of 2-element subsets `edges : Finset (Finset α)`) is `k`-colorable whenever `2 * E < k * (k + 1)`.
In particular, `k = 1 + Nat.sqrt (2 * E)` suffices. -/
theorem degeneracy_coloring {α : Type*} [DecidableEq α]
    (V : Finset α) (edges : Finset (Finset α))
    (hedges : ∀ e ∈ edges, e.card = 2 ∧ e ⊆ V)
    (k : ℕ) (hk : 2 * edges.card < k * (k + 1)) :
    ∃ col : α → Fin k, ∀ e ∈ edges, ∀ x ∈ e, ∀ y ∈ e, x ≠ y → col x ≠ col y := by
  classical
  have hk_pos : 0 < k := by
    by_contra h0
    have : k = 0 := by omega
    subst this; simp at hk
  induction hn : V.card using Nat.strong_induction_on generalizing V edges with
  | ind n ih =>
    by_cases hemp : V = ∅
    · subst hemp
      refine ⟨fun _ => ⟨0, hk_pos⟩, fun e he x hx => ?_⟩
      exact absurd ((hedges e he).2 hx) (Finset.notMem_empty x)
    · -- Show ∃ v ∈ V with degree ≤ k - 1!
      have hex_low : ∃ v ∈ V, (edges.filter fun e => v ∈ e).card < k := by
        by_contra hno; push Not at hno
        -- Handshaking lemma: ∑_{v ∈ V} deg(v) = 2 * edges.card!
        have hshake : ∑ v ∈ V, (edges.filter fun e => v ∈ e).card = 2 * edges.card := by
          simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
          rw [Finset.sum_comm]
          have hper : ∀ e ∈ edges, ∑ v ∈ V, (if v ∈ e then 1 else 0) = 2 := by
            intro e he
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hedges e he).2]
            simp [(hedges e he).1]
          rw [Finset.sum_congr rfl hper]
          simp [mul_comm]
        -- Also V.card ≥ k + 1 (since some v ∈ V has ≥ k incident edges, giving ≥ k distinct neighbors + v)!
        obtain ⟨v0, hv0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        have hV_ge : k + 1 ≤ V.card := by
          let inc0 := edges.filter fun e => v0 ∈ e
          have hinc_ge : k ≤ inc0.card := hno v0 hv0
          -- Each e ∈ inc0 has a unique neighbor y ≠ v0 in e ⊆ V \ {v0}, and the map e ↦ y is injective!
          have hpick : ∀ e ∈ inc0, ∃ y ∈ V.erase v0, e = {v0, y} := by
            intro e he
            have heE := (Finset.mem_filter.mp he).1
            have hv0e := (Finset.mem_filter.mp he).2
            have hcard2 := (hedges e heE).1
            rw [Finset.card_eq_two] at hcard2
            rcases hcard2 with ⟨a, b, hab, rfl⟩
            rcases Finset.mem_insert.mp hv0e with rfl | hb
            · exact ⟨b, Finset.mem_erase.mpr ⟨hab.symm, (hedges _ heE).2 (by simp)⟩, rfl⟩
            · rw [Finset.mem_singleton.mp hb]
              exact ⟨a, Finset.mem_erase.mpr ⟨hab, (hedges _ heE).2 (by simp)⟩, by ext z; simp; tauto⟩
          choose f hfV hfeq using hpick
          have hinj : ∀ e1 (h1 : e1 ∈ inc0), ∀ e2 (h2 : e2 ∈ inc0), f e1 h1 = f e2 h2 → e1 = e2 := by
            intro e1 h1 e2 h2 heq
            rw [hfeq e1 h1, hfeq e2 h2, heq]
          have hle : inc0.card ≤ (V.erase v0).card := by
            calc inc0.card = (inc0.attach.image fun e => f e.1 e.2).card := by
                  rw [Finset.card_image_of_injective]; · simp
                  · intro ⟨e1, h1⟩ ⟨e2, h2⟩ heq; exact Subtype.ext (hinj e1 h1 e2 h2 heq)
              _ ≤ (V.erase v0).card := Finset.card_le_card (Finset.image_subset_iff.mpr fun e _ => hfV e.1 e.2)
          rw [Finset.card_erase_of_mem hv0] at hle
          have hVpos : 1 ≤ V.card := Finset.card_pos.mpr ⟨v0, hv0⟩
          omega
        have hsum_ge : V.card * k ≤ ∑ v ∈ V, (edges.filter fun e => v ∈ e).card := by
          calc V.card * k = ∑ _v ∈ V, k := by simp
            _ ≤ ∑ v ∈ V, (edges.filter fun e => v ∈ e).card := Finset.sum_le_sum hno
        have hmul : (k + 1) * k ≤ V.card * k := Nat.mul_le_mul_right k hV_ge
        have hcomm : (k + 1) * k = k * (k + 1) := mul_comm _ _
        omega
      rcases hex_low with ⟨v, hvV, hdeg_lt⟩
      let V' := V.erase v
      let edges' := edges.filter fun e => v ∉ e
      have hV'lt : V'.card < n := by rw [← hn]; exact Finset.card_erase_lt_of_mem hvV
      have hedges' : ∀ e ∈ edges', e.card = 2 ∧ e ⊆ V' := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heE, hnotv⟩
        refine ⟨(hedges e heE).1, fun x hx => Finset.mem_erase.mpr ⟨fun h => hnotv (h ▸ hx), (hedges e heE).2 hx⟩⟩
      have hk' : 2 * edges'.card < k * (k + 1) :=
        lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Finset.card_filter_le _ _)) hk
      obtain ⟨col', hcol'⟩ := ih V'.card hV'lt V' edges' hedges' hk' rfl
      -- Forbidden colors for v: colors of neighbors of v across edges.filter (v ∈ ·)
      let incV := edges.filter fun e => v ∈ e
      let forbCol : Finset (Fin k) := incV.biUnion fun e => (e.erase v).image col'
      have hforb_le : forbCol.card ≤ incV.card := by
        calc forbCol.card ≤ ∑ e ∈ incV, ((e.erase v).image col').card := Finset.card_biUnion_le
          _ ≤ ∑ e ∈ incV, (e.erase v).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
          _ = ∑ _e ∈ incV, 1 := Finset.sum_congr rfl fun e he => by
              rw [Finset.card_erase_of_mem (Finset.mem_filter.mp he).2, (hedges e (Finset.mem_filter.mp he).1).1]
          _ = incV.card := by simp
      have hne_col : (Finset.univ \ forbCol).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp'
        have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp')
        rw [Finset.card_univ, Fintype.card_fin] at this
        have hinc_lt : incV.card < k := hdeg_lt
        omega
      rcases hne_col with ⟨c0, hc0⟩
      have hc0_not : c0 ∉ forbCol := (Finset.mem_sdiff.mp hc0).2
      refine ⟨Function.update col' v c0, fun e he x hx y hy hxy => ?_⟩
      by_cases hve : v ∈ e
      · have he_inc : e ∈ incV := Finset.mem_filter.mpr ⟨he, hve⟩
        by_cases hxv : x = v
        · subst hxv
          rw [Function.update_self, Function.update_of_ne hxy.symm]
          intro heq
          exact hc0_not (Finset.mem_biUnion.mpr ⟨e, he_inc, Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨hxy.symm, hy⟩, heq.symm⟩⟩)
        · by_cases hyv : y = v
          · subst hyv
            rw [Function.update_self, Function.update_of_ne hxv]
            intro heq
            exact hc0_not (Finset.mem_biUnion.mpr ⟨e, he_inc, Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hxv, hx⟩, heq⟩⟩)
          · -- e has 3 distinct elements v, x, y, impossible since e.card = 2!
            exfalso
            have hsub : ({v, x, y} : Finset α) ⊆ e := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl <;> assumption
            have hcard3 : ({v, x, y} : Finset α).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_pair hxy]
              simp [Ne.symm hxv, Ne.symm hyv]
            have := Finset.card_le_card hsub
            have := (hedges e he).1
            omega
      · have hxv : x ≠ v := fun h => hve (h ▸ hx)
        have hyv : y ≠ v := fun h => hve (h ▸ hy)
        rw [Function.update_of_ne hxv, Function.update_of_ne hyv]
        exact hcol' e (Finset.mem_filter.mpr ⟨he, hve⟩) x hx y hy hxy

/-! ### Integral-Domain Projective Incidence Lemma (Cross-Product Identity) -/

/-- Over any integral domain, if three vectors `x, y, z ∈ R³` are all orthogonal to a nonzero
normal `n ∈ R³`, then `det(x, y, z) = 0`. -/
lemma det3_eq_zero_of_dot_eq_zero {R : Type*} [CommRing R] [IsDomain R]
    {n x y z : Fin 3 → R} (hn : n ≠ 0)
    (hx : n 0 * x 0 + n 1 * x 1 + n 2 * x 2 = 0)
    (hy : n 0 * y 0 + n 1 * y 1 + n 2 * y 2 = 0)
    (hz : n 0 * z 0 + n 1 * z 1 + n 2 * z 2 = 0) :
    Matrix.det (Matrix.of ![x, y, z]) = 0 := by
  rw [det3_eq]
  have hn_ex : n 0 ≠ 0 ∨ n 1 ≠ 0 ∨ n 2 ≠ 0 := by
    by_contra hno; push Not at hno
    apply hn; ext k; fin_cases k <;> simp [hno]
  rcases hn_ex with h0 | h1 | h2
  · apply mul_left_cancel₀ h0; rw [mul_zero]
    linear_combination (y 1 * z 2 - y 2 * z 1) * hx + (z 1 * x 2 - z 2 * x 1) * hy + (x 1 * y 2 - x 2 * y 1) * hz
  · apply mul_left_cancel₀ h1; rw [mul_zero]
    linear_combination (y 2 * z 0 - y 0 * z 2) * hx + (z 2 * x 0 - z 0 * x 2) * hy + (x 2 * y 0 - x 0 * y 2) * hz
  · apply mul_left_cancel₀ h2; rw [mul_zero]
    linear_combination (y 0 * z 1 - y 1 * z 0) * hx + (z 0 * x 1 - z 1 * x 0) * hy + (x 0 * y 1 - x 1 * y 0) * hz

/-- If `u ≠ v` in `C` and `x, y, z` are all symbolically collinear with `(u, v)`, then `x, y, z`
are symbolically collinear. -/
lemma GenericBinaryCircuit.symCollinear_of_on_line {N L : ℕ} (C : GenericBinaryCircuit N L)
    {u v x y z : Fin (3 + L)} (huv : u ≠ v)
    (hx : C.SymCollinear u v x) (hy : C.SymCollinear u v y) (hz : C.SymCollinear u v z) :
    C.SymCollinear x y z := by
  have hnp := (lemma6_part1_distinct_and_lines C).1 u v huv
  let n : Fin 3 → MvPolynomial (Fin L) ℚ :=
    ![C.symVec u 1 * C.symVec v 2 - C.symVec u 2 * C.symVec v 1,
      C.symVec u 2 * C.symVec v 0 - C.symVec u 0 * C.symVec v 2,
      C.symVec u 0 * C.symVec v 1 - C.symVec u 1 * C.symVec v 0]
  have hn : n ≠ 0 := by
    intro h0
    apply hnp
    refine ⟨sub_eq_zero.mp (congr_fun h0 2), ?_, sub_eq_zero.mp (congr_fun h0 0)⟩
    have h1 := congr_fun h0 1
    simp only [n, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply] at h1
    linear_combination -h1
  have hdot : ∀ t : Fin (3 + L), C.SymCollinear u v t →
      n 0 * C.symVec t 0 + n 1 * C.symVec t 1 + n 2 * C.symVec t 2 = 0 := by
    intro t ht
    unfold GenericBinaryCircuit.SymCollinear at ht
    rw [det3_eq] at ht
    simp only [n, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linear_combination ht
  exact det3_eq_zero_of_dot_eq_zero hn (hdot x hx) (hdot y hy) (hdot z hz)

lemma GenericBinaryCircuit.symCollinear_perm {N L : ℕ} (C : GenericBinaryCircuit N L)
    {a b c : Fin (3 + L)} (h : C.SymCollinear a b c) :
    C.SymCollinear a c b ∧ C.SymCollinear b a c ∧ C.SymCollinear b c a ∧
    C.SymCollinear c a b ∧ C.SymCollinear c b a := by
  unfold GenericBinaryCircuit.SymCollinear at h ⊢
  rw [det3_eq] at h
  refine ⟨by rw [det3_eq]; linear_combination -h,
    by rw [det3_eq]; linear_combination -h,
    by rw [det3_eq]; linear_combination h,
    by rw [det3_eq]; linear_combination h,
    by rw [det3_eq]; linear_combination -h⟩

lemma GenericBinaryCircuit.onGateLine_parA {N L : ℕ} (C : GenericBinaryCircuit N L) (w : Fin L) :
    C.OnGateLine w (C.parA w) := by
  unfold GenericBinaryCircuit.OnGateLine GenericBinaryCircuit.SymCollinear
  rw [det3_eq]; ring

lemma GenericBinaryCircuit.onGateLine_parC {N L : ℕ} (C : GenericBinaryCircuit N L) (w : Fin L) :
    C.OnGateLine w (C.parC w) := by
  unfold GenericBinaryCircuit.OnGateLine GenericBinaryCircuit.SymCollinear
  rw [det3_eq]; ring

lemma GenericBinaryCircuit.onGateLine_self {N L : ℕ} (C : GenericBinaryCircuit N L) (w : Fin L) :
    C.OnGateLine w ⟨3 + w.val, by omega⟩ := by
  unfold GenericBinaryCircuit.OnGateLine GenericBinaryCircuit.SymCollinear
  rw [C.symVec_gate w, det3_eq]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma GenericBinaryCircuit.sameLine_symm {N L : ℕ} (C : GenericBinaryCircuit N L)
    {w₁ w₂ : Fin L} (h : C.SameLine w₁ w₂) : C.SameLine w₂ w₁ := by
  have h1 : C.SymCollinear (C.parA w₂) (C.parC w₂) (C.parA w₁) :=
    C.symCollinear_of_on_line (C.par_ne w₁) h.1 h.2 (C.onGateLine_parA w₁)
  have h2 : C.SymCollinear (C.parA w₂) (C.parC w₂) (C.parC w₁) :=
    C.symCollinear_of_on_line (C.par_ne w₁) h.1 h.2 (C.onGateLine_parC w₁)
  exact ⟨h1, h2⟩

lemma GenericBinaryCircuit.sameLine_trans {N L : ℕ} (C : GenericBinaryCircuit N L)
    {w₁ w₂ w₃ : Fin L} (h12 : C.SameLine w₁ w₂) (h23 : C.SameLine w₂ w₃) : C.SameLine w₁ w₃ := by
  have h12' := C.sameLine_symm h12
  refine ⟨?_, ?_⟩
  · exact C.symCollinear_of_on_line (C.par_ne w₂) h12'.1 h12'.2 h23.1
  · exact C.symCollinear_of_on_line (C.par_ne w₂) h12'.1 h12'.2 h23.2

lemma GenericBinaryCircuit.onGateLine_of_sameLine {N L : ℕ} (C : GenericBinaryCircuit N L)
    {w₁ w₂ : Fin L} (h : C.SameLine w₁ w₂) {u : Fin (3 + L)} (hu : C.OnGateLine w₂ u) :
    C.OnGateLine w₁ u := by
  have h' := C.sameLine_symm h
  exact C.symCollinear_of_on_line (C.par_ne w₂) h'.1 h'.2 hu

/-! ### Bounded Mixing-Line Condition and Lemma 6(1b) + 6(3) -/

/-- A generic binary mixing circuit `C` uses at most `r` distinct mixing lines if its gates'
generating lines are represented by `r' ≤ r` pairwise distinct representative gates `rep : Fin r' → Fin L`. -/
def GenericBinaryCircuit.UsesAtMostLines {N L : ℕ} (C : GenericBinaryCircuit N L) (r : ℕ) : Prop :=
  ∃ (r' : ℕ) (_ : r' ≤ r) (rep : Fin r' → Fin L),
    (∀ i j : Fin r', i ≠ j → ¬ C.SameLine (rep i) (rep j)) ∧
    (∀ w : Fin L, ∃ i : Fin r', C.SameLine (rep i) w)

/-- **Lemma 6(1b)** (`lem:prune`): Given `r' ≥ 1` pairwise distinct mixing-line representatives
`rep : Fin r' → Fin L` covering all gates of `C`, there exist an anchor set `𝒜` and per-line
anchor pairs `(anch1 i, anch2 i)` such that:
1. `{0, 1, 2} ⊆ 𝒜` and `|𝒜| ≤ 3 + 2 * r'`;
2. `anch1 i, anch2 i ∈ 𝒜`, `anch1 i < anch2 i`, and both lie on line `rep i`;
3. every generated nonanchor `w` (`3 + w ∉ 𝒜`) lies on a UNIQUE mixing line `i` (namely its own);
4. every generated anchor `w` (`3 + w ∈ 𝒜`) has `anch1 i < anch2 i < 3 + w` on its own line `i`. -/
theorem lemma6_part1_anchors {N L r' : ℕ} (C : GenericBinaryCircuit N L)
    (rep : Fin r' → Fin L)
    (hdist_lines : ∀ i j : Fin r', i ≠ j → ¬ C.SameLine (rep i) (rep j))
    (hcover : ∀ w : Fin L, ∃ i : Fin r', C.SameLine (rep i) w) :
    ∃ (𝒜 : Finset (Fin (3 + L)))
      (anch1 anch2 : Fin r' → Fin (3 + L))
      (lineOf : Fin L → Fin r'),
      (∀ u : Fin (3 + L), u.val < 3 → u ∈ 𝒜) ∧
      𝒜.card ≤ 3 + 2 * r' ∧
      (∀ w : Fin L, C.SameLine (rep (lineOf w)) w) ∧
      (∀ i : Fin r', anch1 i ∈ 𝒜 ∧ anch2 i ∈ 𝒜 ∧ (anch1 i).val < (anch2 i).val ∧
        C.OnGateLine (rep i) (anch1 i) ∧ C.OnGateLine (rep i) (anch2 i)) ∧
      (∀ (w : Fin L), (⟨3 + w.val, by omega⟩ : Fin (3 + L)) ∉ 𝒜 →
        ∀ j : Fin r', C.OnGateLine (rep j) ⟨3 + w.val, by omega⟩ → j = lineOf w) ∧
      (∀ (w : Fin L), (anch1 (lineOf w)).val < 3 + w.val ∧ (anch2 (lineOf w)).val < 3 + w.val) ∧
      (∀ i u, C.OnGateLine (rep i) u → anch1 i ≤ u ∧ (u ≠ anch1 i → anch2 i ≤ u)) ∧
      𝒜 = (Finset.univ.filter fun u => u.val < 3) ∪ Finset.univ.image anch1 ∪
        Finset.univ.image anch2 := by
  classical
  choose lineOf hlineOf using hcover
  -- For each line i, onLine i = {u : Fin (3 + L) | C.OnGateLine (rep i) u} has ≥ 2 elements!
  let onLine : Fin r' → Finset (Fin (3 + L)) := fun i =>
    Finset.univ.filter fun u => C.OnGateLine (rep i) u
  have honLine_ne : ∀ i : Fin r', (onLine i).Nonempty := fun i =>
    ⟨C.parA (rep i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.onGateLine_parA (rep i)⟩⟩
  let anch1 : Fin r' → Fin (3 + L) := fun i => (onLine i).min' (honLine_ne i)
  have honLine2_ne : ∀ i : Fin r', ((onLine i).erase (anch1 i)).Nonempty := by
    intro i
    by_cases hA : C.parA (rep i) = anch1 i
    · refine ⟨C.parC (rep i), Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.onGateLine_parC (rep i)⟩⟩⟩
      rw [← hA]; exact (C.par_ne (rep i)).symm
    · exact ⟨C.parA (rep i), Finset.mem_erase.mpr ⟨hA, Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.onGateLine_parA (rep i)⟩⟩⟩
  let anch2 : Fin r' → Fin (3 + L) := fun i => ((onLine i).erase (anch1 i)).min' (honLine2_ne i)
  let srcSet : Finset (Fin (3 + L)) := Finset.univ.filter fun u => u.val < 3
  let 𝒜 : Finset (Fin (3 + L)) := srcSet ∪ Finset.univ.image anch1 ∪ Finset.univ.image anch2
  have hanch1_mem : ∀ i, anch1 i ∈ onLine i := fun i => Finset.min'_mem _ _
  have hanch2_mem_er : ∀ i, anch2 i ∈ (onLine i).erase (anch1 i) := fun i => Finset.min'_mem _ _
  have hanch2_mem : ∀ i, anch2 i ∈ onLine i := fun i => Finset.mem_of_mem_erase (hanch2_mem_er i)
  have hanch_lt : ∀ i, (anch1 i).val < (anch2 i).val := by
    intro i
    have hle : anch1 i ≤ anch2 i := Finset.min'_le _ _ (hanch2_mem i)
    have hne : anch2 i ≠ anch1 i := Finset.ne_of_mem_erase (hanch2_mem_er i)
    exact lt_of_le_of_ne hle (fun h => hne (Fin.ext h.symm))
  have hanch_le_of_two : ∀ (i : Fin r') (x y : Fin (3 + L)), x ≠ y → x ∈ onLine i → y ∈ onLine i →
      (anch1 i).val < max x.val y.val + 1 ∧ (anch2 i).val ≤ max x.val y.val := by
    intro i x y hxy hx hy
    have h1 : anch1 i ≤ x := Finset.min'_le _ _ hx
    have h2 : anch1 i ≤ y := Finset.min'_le _ _ hy
    have h2_le : (anch2 i).val ≤ max x.val y.val := by
      by_cases hx1 : x = anch1 i
      · have hy1 : y ≠ anch1 i := fun h => hxy (hx1.trans h.symm)
        have : anch2 i ≤ y := Finset.min'_le _ _ (Finset.mem_erase.mpr ⟨hy1, hy⟩)
        exact le_trans this (le_max_right _ _)
      · have : anch2 i ≤ x := Finset.min'_le _ _ (Finset.mem_erase.mpr ⟨hx1, hx⟩)
        exact le_trans this (le_max_left _ _)
    exact ⟨by have := hanch_lt i; omega, h2_le⟩
  refine ⟨𝒜, anch1, anch2, lineOf, ?_, ?_, hlineOf, ?_, ?_, ?_, ?_, rfl⟩
  · intro u hu
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩))
  · have hsrc_card : srcSet.card ≤ 3 := by
      let f : Fin 3 → Fin (3 + L) := fun k => ⟨k.val, by omega⟩
      have hsub : srcSet ⊆ Finset.univ.image f := by
        intro u hu
        have hlt := (Finset.mem_filter.mp hu).2
        exact Finset.mem_image.mpr ⟨⟨u.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      calc srcSet.card ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_image_le
        _ = 3 := by simp
    calc 𝒜.card ≤ (srcSet ∪ Finset.univ.image anch1).card + (Finset.univ.image anch2).card := Finset.card_union_le _ _
      _ ≤ srcSet.card + (Finset.univ.image anch1).card + (Finset.univ.image anch2).card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ 3 + r' + r' := by
          have h1 : (Finset.univ.image anch1).card ≤ r' := by simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin r'))) (f := anch1)
          have h2 : (Finset.univ.image anch2).card ≤ r' := by simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin r'))) (f := anch2)
          omega
      _ = 3 + 2 * r' := by omega
  · intro i
    refine ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
      hanch_lt i, (Finset.mem_filter.mp (hanch1_mem i)).2, (Finset.mem_filter.mp (hanch2_mem i)).2⟩
  · -- Unique line membership for nonanchors!
    intro w hnotA j honj
    let u : Fin (3 + L) := ⟨3 + w.val, by omega⟩
    have hu_on : u ∈ onLine j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, honj⟩
    have hu_ne1 : u ≠ anch1 j := fun h =>
      hnotA (by change u ∈ 𝒜; rw [h]; exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
    have hu_ne2 : u ≠ anch2 j := fun h =>
      hnotA (by change u ∈ 𝒜; rw [h]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    have h1_lt : (anch1 j).val < 3 + w.val :=
      lt_of_le_of_ne (Finset.min'_le _ _ hu_on) (fun h => hu_ne1 (Fin.ext h.symm))
    have h2_lt : (anch2 j).val < 3 + w.val :=
      lt_of_le_of_ne (Finset.min'_le _ _ (Finset.mem_erase.mpr ⟨hu_ne1, hu_on⟩)) (fun h => hu_ne2 (Fin.ext h.symm))
    have hcol_u : C.SymCollinear (anch1 j) (anch2 j) u :=
      C.symCollinear_of_on_line (C.par_ne (rep j)) (Finset.mem_filter.mp (hanch1_mem j)).2
        (Finset.mem_filter.mp (hanch2_mem j)).2 honj
    have hpar_col := (lemma6_part1_distinct_and_lines C).2 w (anch1 j) (anch2 j) h1_lt h2_lt hcol_u
    have ha12_ne : anch1 j ≠ anch2 j := fun h => by have := hanch_lt j; rw [h] at this; omega
    -- Both parA w and parC w lie on line (anch1 j, anch2 j) = line (rep j)!
    have hparA_on : C.OnGateLine (rep j) (C.parA w) := by
      have h1 : C.SymCollinear (anch1 j) (anch2 j) (C.parA (rep j)) :=
        C.symCollinear_of_on_line (C.par_ne (rep j)) (Finset.mem_filter.mp (hanch1_mem j)).2
          (Finset.mem_filter.mp (hanch2_mem j)).2 (C.onGateLine_parA (rep j))
      have h2 : C.SymCollinear (anch1 j) (anch2 j) (C.parC (rep j)) :=
        C.symCollinear_of_on_line (C.par_ne (rep j)) (Finset.mem_filter.mp (hanch1_mem j)).2
          (Finset.mem_filter.mp (hanch2_mem j)).2 (C.onGateLine_parC (rep j))
      exact C.symCollinear_of_on_line ha12_ne h1 h2 hpar_col.1
    have hparC_on : C.OnGateLine (rep j) (C.parC w) := by
      have h1 : C.SymCollinear (anch1 j) (anch2 j) (C.parA (rep j)) :=
        C.symCollinear_of_on_line (C.par_ne (rep j)) (Finset.mem_filter.mp (hanch1_mem j)).2
          (Finset.mem_filter.mp (hanch2_mem j)).2 (C.onGateLine_parA (rep j))
      have h2 : C.SymCollinear (anch1 j) (anch2 j) (C.parC (rep j)) :=
        C.symCollinear_of_on_line (C.par_ne (rep j)) (Finset.mem_filter.mp (hanch1_mem j)).2
          (Finset.mem_filter.mp (hanch2_mem j)).2 (C.onGateLine_parC (rep j))
      exact C.symCollinear_of_on_line ha12_ne h1 h2 hpar_col.2
    have hsame_jw : C.SameLine (rep j) w := ⟨hparA_on, hparC_on⟩
    have hsame_ji : C.SameLine (rep j) (rep (lineOf w)) :=
      C.sameLine_trans hsame_jw (C.sameLine_symm (hlineOf w))
    by_contra hne
    exact hdist_lines j (lineOf w) hne hsame_ji
  · -- Every gate w (in particular every generated anchor) has anch1 (lineOf w) < anch2 (lineOf w) < 3 + w!
    intro w
    have hA_on : C.parA w ∈ onLine (lineOf w) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hlineOf w).1⟩
    have hC_on : C.parC w ∈ onLine (lineOf w) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hlineOf w).2⟩
    have hbound := hanch_le_of_two (lineOf w) (C.parA w) (C.parC w) (C.par_ne w) hA_on hC_on
    have hAlt := C.parA_lt w
    have hClt := C.parC_lt w
    have hlt := hanch_lt (lineOf w)
    omega
  · intro i u hu
    have hmem : u ∈ onLine i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
    exact ⟨Finset.min'_le _ _ hmem,
      fun hne => Finset.min'_le _ _ (Finset.mem_erase.mpr ⟨hne, hmem⟩)⟩

/-- The backward-pruning substitutions preserve every mixing-line membership. Each
unkept gate copies a strictly earlier label on its own line. -/
theorem lemma6_part2_pruning_lines {N L r : ℕ} (C : GenericBinaryCircuit N L)
    (rep : Fin r → Fin L) (lineOf : Fin L → Fin r)
    (hline : ∀ w, C.SameLine (rep (lineOf w)) w)
    (kept : Finset (Fin L)) (route : Fin (3 + L) → Fin (3 + L))
    (hsource : ∀ u, u.val < 3 → route u = u)
    (hkeep : ∀ w ∈ kept, route ⟨3 + w.val, by omega⟩ = ⟨3 + w.val, by omega⟩)
    (hunique : ∀ w : Fin L, w ∉ kept → ∀ i,
      C.OnGateLine (rep i) ⟨3 + w.val, by omega⟩ → i = lineOf w)
    (hcopy : ∀ w : Fin L, w ∉ kept →
      route ⟨3 + w.val, by omega⟩ = route (C.parA w) ∨
      route ⟨3 + w.val, by omega⟩ = route (C.parC w)) :
    (∀ u i, C.OnGateLine (rep i) u → C.OnGateLine (rep i) (route u)) ∧
    (∀ w : Fin L, w ∉ kept →
      (route ⟨3 + w.val, by omega⟩).val < 3 + w.val ∧
      C.OnGateLine (rep (lineOf w)) (route ⟨3 + w.val, by omega⟩)) := by
  have hroute (u : Fin (3 + L)) : (route u).val ≤ u.val ∧
      ∀ i, C.OnGateLine (rep i) u → C.OnGateLine (rep i) (route u) := by
    induction hu : u.val using Nat.strong_induction_on generalizing u with
    | ind k ih =>
      rw [← hu]
      by_cases hsrc : u.val < 3
      · rw [hsource u hsrc]
        exact ⟨le_rfl, fun _ h => h⟩
      let w : Fin L := ⟨u.val - 3, by omega⟩
      have heq : u = ⟨3 + w.val, by omega⟩ := Fin.ext (by dsimp [w]; omega)
      by_cases hw : w ∈ kept
      · rw [heq, hkeep w hw]
        exact ⟨le_rfl, fun _ h => h⟩
      have step (p : Fin (3 + L)) (hlt : p.val < 3 + w.val)
          (hon : C.OnGateLine (rep (lineOf w)) p)
          (hstep : route ⟨3 + w.val, by omega⟩ = route p) :
          (route u).val ≤ u.val ∧ ∀ i, C.OnGateLine (rep i) u →
            C.OnGateLine (rep i) (route u) := by
        have hp := ih p.val (by rw [← hu, heq]; exact hlt) p rfl
        refine ⟨?_, ?_⟩
        · rw [heq, hstep]
          exact hp.1.trans (le_of_lt hlt)
        · intro i hi
          have hi' := hunique w hw i (heq ▸ hi)
          rw [hi', heq, hstep]
          exact hp.2 _ hon
      rcases hcopy w hw with ha | hc
      · exact step _ (C.parA_lt w) (hline w).1 ha
      · exact step _ (C.parC_lt w) (hline w).2 hc
  refine ⟨fun u => (hroute u).2, ?_⟩
  intro w hw
  refine ⟨?_, (hroute _).2 _ (C.onGateLine_of_sameLine (hline w) (C.onGateLine_self w))⟩
  rcases hcopy w hw with ha | hc
  · rw [ha]
    exact lt_of_le_of_lt (hroute _).1 (C.parA_lt w)
  · rw [hc]
    exact lt_of_le_of_lt (hroute _).1 (C.parC_lt w)

/-- Lemma 6(2), with the geometric constraints on the retained parents and the copied
labels included in the pruning witness. `marked` contains the anchors and sink labels. -/
theorem lemma6_part2_geometric_pruning {N L r : ℕ} (C : GenericBinaryCircuit N L)
    (rep : Fin r → Fin L) (lineOf : Fin L → Fin r)
    (hline : ∀ w, C.SameLine (rep (lineOf w)) w)
    (marked : Finset (Fin (3 + L)))
    (hsource : ∀ u, u.val < 3 → u ∈ marked)
    (hunique : ∀ w : Fin L, (⟨3 + w.val, by omega⟩ : Fin (3 + L)) ∉ marked → ∀ i,
      C.OnGateLine (rep i) ⟨3 + w.val, by omega⟩ → i = lineOf w) :
    ∃ (kept : Finset (Fin L)) (route : Fin (3 + L) → Fin (3 + L)),
      kept.card ≤ 2 * marked.card ∧
      (∀ u ∈ marked, route u = u) ∧
      (∀ w : Fin L, (⟨3 + w.val, by omega⟩ : Fin (3 + L)) ∈ marked → w ∈ kept) ∧
      (∀ w ∈ kept,
        let a := route (C.parA w)
        let c := route (C.parC w)
        route ⟨3 + w.val, by omega⟩ = ⟨3 + w.val, by omega⟩ ∧ a ≠ c ∧
        a.val < 3 + w.val ∧ c.val < 3 + w.val ∧
        (a.val < 3 ∨ ∃ w' ∈ kept, a = ⟨3 + w'.val, by omega⟩) ∧
        (c.val < 3 ∨ ∃ w' ∈ kept, c = ⟨3 + w'.val, by omega⟩) ∧
        C.OnGateLine (rep (lineOf w)) a ∧ C.OnGateLine (rep (lineOf w)) c) ∧
      (∀ w : Fin L, w ∉ kept →
        let u := route ⟨3 + w.val, by omega⟩
        u.val < 3 + w.val ∧ C.OnGateLine (rep (lineOf w)) u ∧
        (u = route (C.parA w) ∨ u = route (C.parC w))) := by
  obtain ⟨kept, route, hcard, hmark, hmarkedKept, hkept, hcopy⟩ :=
    lemma6_part2_backward_pruning C marked hsource
  obtain ⟨hpreserve, hearlier⟩ := lemma6_part2_pruning_lines C rep lineOf hline kept route
    (fun u hu => hmark u (hsource u hu)) (fun w hw => (hkept w hw).1)
    (fun w hw => hunique w (fun hm => hw (hmarkedKept w hm))) hcopy
  refine ⟨kept, route, hcard, hmark, hmarkedKept, ?_, ?_⟩
  · intro w hw
    obtain ⟨hfixed, hne, hltA, hltC, hretA, hretC⟩ := hkept w hw
    exact ⟨hfixed, hne, hltA, hltC, hretA, hretC,
      hpreserve _ _ (hline w).1, hpreserve _ _ (hline w).2⟩
  · intro w hw
    exact ⟨(hearlier w hw).1, (hearlier w hw).2, hcopy w hw⟩

/-- **Lemma 6(3)** (`lem:prune`): The conflict graph `G_conf` on `{0, 1, 2} ∪ K_kept` whose edges
are `{a_fin w, c_fin w}` (`w ∈ K_kept`) and the 3 pairs of each sink triple has at most
`9*N + 4*r + 6` edges and is `k`-colorable with `k = 1 + Nat.sqrt (18 * N + 8 * r + 12)`. -/
theorem lemma6_part3_conflict_coloring {N L r : ℕ} (C : GenericBinaryCircuit N L)
    (hfeas : C.IsFeasible)
    (K_kept : Finset (Fin L)) (subst : Fin (3 + L) → Fin (3 + L))
    (hK_le : K_kept.card ≤ 2 * (3 + 2 * r + 3 * N))
    (hpar_ne : ∀ w ∈ K_kept, subst (C.parA w) ≠ subst (C.parC w)) :
    let k := 1 + Nat.sqrt (18 * N + 8 * r + 12)
    ∃ col : Fin (3 + L) → Fin k,
      (∀ w ∈ K_kept, col (subst (C.parA w)) ≠ col (subst (C.parC w))) ∧
      (∀ j : Fin N, ∀ a b : Fin 3, a ≠ b → col (C.sinks j a) ≠ col (C.sinks j b)) := by
  classical
  intro k
  let ePar : Finset (Finset (Fin (3 + L))) := K_kept.image fun w => {subst (C.parA w), subst (C.parC w)}
  let eSink01 : Finset (Finset (Fin (3 + L))) := Finset.univ.image fun j : Fin N => {C.sinks j 0, C.sinks j 1}
  let eSink02 : Finset (Finset (Fin (3 + L))) := Finset.univ.image fun j : Fin N => {C.sinks j 0, C.sinks j 2}
  let eSink12 : Finset (Finset (Fin (3 + L))) := Finset.univ.image fun j : Fin N => {C.sinks j 1, C.sinks j 2}
  let edges : Finset (Finset (Fin (3 + L))) := ePar ∪ eSink01 ∪ eSink02 ∪ eSink12
  have hsink_ne : ∀ j : Fin N, ∀ a b : Fin 3, a ≠ b → C.sinks j a ≠ C.sinks j b := by
    intro j a b hab heq
    apply hfeas j
    unfold GenericBinaryCircuit.SymCollinear
    rw [det3_eq]
    fin_cases a <;> fin_cases b <;> simp_all <;> ring
  have hedges : ∀ e ∈ edges, e.card = 2 ∧ e ⊆ Finset.univ := by
    intro e he
    refine ⟨?_, Finset.subset_univ _⟩
    simp only [edges, Finset.mem_union] at he
    rcases he with ((he | he) | he) | he
    · rcases Finset.mem_image.mp he with ⟨w, hw, rfl⟩; exact Finset.card_pair (hpar_ne w hw)
    · rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩; exact Finset.card_pair (hsink_ne j 0 1 (by decide))
    · rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩; exact Finset.card_pair (hsink_ne j 0 2 (by decide))
    · rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩; exact Finset.card_pair (hsink_ne j 1 2 (by decide))
  have hE_le : edges.card ≤ 9 * N + 4 * r + 6 := by
    have h1 : ePar.card ≤ K_kept.card := Finset.card_image_le
    have h2 : eSink01.card ≤ N := by simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin N))) (f := fun j => ({C.sinks j 0, C.sinks j 1} : Finset _))
    have h3 : eSink02.card ≤ N := by simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin N))) (f := fun j => ({C.sinks j 0, C.sinks j 2} : Finset _))
    have h4 : eSink12.card ≤ N := by simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin N))) (f := fun j => ({C.sinks j 1, C.sinks j 2} : Finset _))
    calc edges.card ≤ (ePar ∪ eSink01 ∪ eSink02).card + eSink12.card := Finset.card_union_le _ _
      _ ≤ (ePar ∪ eSink01).card + eSink02.card + eSink12.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ ePar.card + eSink01.card + eSink02.card + eSink12.card := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
      _ ≤ 9 * N + 4 * r + 6 := by omega
  have hk_lt : 2 * edges.card < k * (k + 1) := by
    have hsq : 18 * N + 8 * r + 12 < (Nat.sqrt (18 * N + 8 * r + 12) + 1) * (Nat.sqrt (18 * N + 8 * r + 12) + 1) := by
      simpa [sq] using Nat.lt_succ_sqrt' (18 * N + 8 * r + 12)
    have hk_eq : k = Nat.sqrt (18 * N + 8 * r + 12) + 1 := by omega
    rw [hk_eq]
    nlinarith
  obtain ⟨col, hcol⟩ := degeneracy_coloring Finset.univ edges hedges k hk_lt
  refine ⟨col, ?_, ?_⟩
  · intro w hw
    exact hcol {subst (C.parA w), subst (C.parC w)}
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hw))))
      _ (by simp) _ (by simp) (hpar_ne w hw)
  · intro j a b hab
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact hcol {C.sinks j 0, C.sinks j 1}
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))))
        _ (by simp) _ (by simp) (hsink_ne j 0 1 (by decide))
    · exact hcol {C.sinks j 0, C.sinks j 2}
        (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
        _ (by simp) _ (by simp) (hsink_ne j 0 2 (by decide))
    · exact (hcol {C.sinks j 0, C.sinks j 1}
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))))
        _ (by simp) _ (by simp) (hsink_ne j 0 1 (by decide))).symm
    · exact absurd rfl hab
    · exact hcol {C.sinks j 1, C.sinks j 2}
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
        _ (by simp) _ (by simp) (hsink_ne j 1 2 (by decide))
    · exact (hcol {C.sinks j 0, C.sinks j 2}
        (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
        _ (by simp) _ (by simp) (hsink_ne j 0 2 (by decide))).symm
    · exact (hcol {C.sinks j 1, C.sinks j 2}
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
        _ (by simp) _ (by simp) (hsink_ne j 1 2 (by decide))).symm
    · exact absurd rfl hab

end InfoTheory.PaperProofs.MulticastNetworkCodeFieldSize
