import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.InfoCore
import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.SplitNoisePeeling

/-!
# The Split-Noise Probability Space of a Noisy Circuit

For a circuit `C`, an input `x` and a coordinate `i`, the probability space is a product of
independent bits: the selector `sel` (uniform; chooses between `x` and `x` with bit `i` flipped)
and, for each gate `g`, the two noise bits `n1 g ~ Bern(d₁)` and `n2 g ~ Bern(d₂)`. The physical
flip of gate `g` is `n1 g ⊕ n2 g ~ Bern(d₁ + d₂ - 2 d₁ d₂)`.

* `wireV` is the fully noised wire `W_v`, evaluated by the circuit semantics `evalWire`.
* `halfV` is the half-noised gate output `Ŵ_v = φ_v(W_{pa(v)}) ⊕ n1 v`.
* `obs σ` is the observation `(Ŵ_A, W_B, X_I)` of a frontier state `σ = (A, B, I)`.
* `tM σ = ∑_i I(U^{(i)}; Ŵ_A, W_B, X_I)`.

The file proves the peeling rules for `tM` on the actual circuit, the terminal bound, and the
Pinsker step that turns a bound on `tM` into a bound on the squared sensitivity.
-/

open scoped BigOperators
open InfoTheory
open InfoTheory.Problems.VonNeumannNoisyCircuitThreshold

namespace InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

/-! ## Unfolding the circuit semantics -/

lemma evalWire_primary {n K G : ℕ} (C : BoolCircuit n K G) (x : Fin n → Bool) (η : Fin G → Bool)
    (w : ℕ) (hw : w < n + G) (h : w < n) : evalWire C x η w hw = x ⟨w, h⟩ := by
  unfold evalWire
  rw [dif_pos h]

lemma evalWire_gate {n K G : ℕ} (C : BoolCircuit n K G) (x : Fin n → Bool) (η : Fin G → Bool)
    (g : Fin G) (hw : n + g.1 < n + G) :
    evalWire C x η (n + g.1) hw =
      xor (C.gateFn g (fun j => evalWire C x η (C.inputs g j).1
        (by have := (C.inputs g j).2; omega))) (η g) := by
  have key : ∀ g' : Fin G, g' = g →
      xor (C.gateFn g' (fun j => evalWire C x η (C.inputs g' j).1
        (by have := (C.inputs g' j).2; omega))) (η g') =
      xor (C.gateFn g (fun j => evalWire C x η (C.inputs g j).1
        (by have := (C.inputs g j).2; omega))) (η g) := by
    intro g' h; subst h; rfl
  conv_lhs => unfold evalWire
  rw [dif_neg (by omega)]
  exact key ⟨n + g.1 - n, by omega⟩ (Fin.ext (by simp))

/-- Value of wire `w`. -/
def wv {n K G : ℕ} (C : BoolCircuit n K G) (x : Fin n → Bool) (η : Fin G → Bool)
    (w : Fin (n + G)) : Bool := evalWire C x η w.1 w.2

/-- The wire feeding slot `j` of gate `v`. -/
def pw {n K G : ℕ} (C : BoolCircuit n K G) (v : Fin G) (j : Fin K) : Fin (n + G) :=
  ⟨(C.inputs v j).1, by have := (C.inputs v j).2; omega⟩

/-- The output wire of gate `g`. -/
def gw {n G : ℕ} (g : Fin G) : Fin (n + G) := ⟨n + g.1, by omega⟩

/-- Primary input `k` as a wire. -/
def primW {n G : ℕ} (k : Fin n) : Fin (n + G) := ⟨k.1, by omega⟩

lemma gw_inj {n G : ℕ} {g g' : Fin G} (h : (gw g : Fin (n + G)) = gw g') : g = g' := by
  have := congrArg Fin.val h; simp only [gw] at this; exact Fin.ext (by omega)

lemma primW_inj {n G : ℕ} {k k' : Fin n} (h : (primW k : Fin (n + G)) = primW k') : k = k' := by
  have := congrArg Fin.val h; simp only [primW] at this; exact Fin.ext this

lemma wire_cases {n G : ℕ} (w : Fin (n + G)) : (∃ k : Fin n, w = primW k) ∨ ∃ g : Fin G, w = gw g := by
  by_cases h : w.1 < n
  · exact Or.inl ⟨⟨w.1, h⟩, rfl⟩
  · exact Or.inr ⟨⟨w.1 - n, by omega⟩, Fin.ext (by simp only [gw]; omega)⟩

lemma wv_gate {n K G : ℕ} (C : BoolCircuit n K G) (x : Fin n → Bool) (η : Fin G → Bool)
    (g : Fin G) : wv C x η (gw g) = xor (C.gateFn g (fun j => wv C x η (pw C g j))) (η g) :=
  evalWire_gate C x η g _

lemma wv_prim {n K G : ℕ} (C : BoolCircuit n K G) (x : Fin n → Bool) (η : Fin G → Bool)
    (k : Fin n) : wv C x η (primW k) = x k :=
  evalWire_primary C x η k.1 _ k.2

/-- Gate `g` is an ancestor of wire `w`, or `w` is its output. -/
def AncW {n K G : ℕ} (C : BoolCircuit n K G) (g : Fin G) (w : Fin (n + G)) : Prop :=
  w = gw g ∨ ∃ g' : Fin G, w = gw g' ∧ ProperAnc C g g'

lemma ancW_gate {n K G : ℕ} {C : BoolCircuit n K G} {g g' : Fin G} :
    AncW C g (gw g') ↔ g = g' ∨ ProperAnc C g g' := by
  constructor
  · rintro (h | ⟨g'', h, ha⟩)
    · exact Or.inl (gw_inj h).symm
    · rw [gw_inj h]; exact Or.inr ha
  · rintro (rfl | h)
    · exact Or.inl rfl
    · exact Or.inr ⟨g', rfl, h⟩

lemma not_ancW_prim {n K G : ℕ} {C : BoolCircuit n K G} {g : Fin G} {k : Fin n} :
    ¬ AncW C g (primW k) := by
  rintro (h | ⟨g', h, -⟩) <;>
  · have := congrArg Fin.val h; simp only [gw, primW] at this; omega

lemma isDirect_iff {n K G : ℕ} {C : BoolCircuit n K G} {g v : Fin G} :
    IsDirectGateParent C g v ↔ ∃ j, pw C v j = gw g := by
  unfold IsDirectGateParent
  exact exists_congr fun j => ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩

lemma properAnc_of_ancW_pw {n K G : ℕ} {C : BoolCircuit n K G} {g v : Fin G} {j : Fin K}
    (h : AncW C g (pw C v j)) : ProperAnc C g v := by
  rcases h with h | ⟨g', h, ha⟩
  · exact Relation.TransGen.single (isDirect_iff.mpr ⟨j, h⟩)
  · exact Relation.TransGen.tail ha (isDirect_iff.mpr ⟨j, h⟩)

lemma ancW_pw_of_properAnc {n K G : ℕ} {C : BoolCircuit n K G} {g v : Fin G}
    (h : ProperAnc C g v) : ∃ j, AncW C g (pw C v j) := by
  rcases Relation.TransGen.tail'_iff.mp h with ⟨g', hr, hd⟩
  obtain ⟨j, hj⟩ := isDirect_iff.mp hd
  refine ⟨j, ?_⟩
  rw [hj, ancW_gate]
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp hr with h | h
  · exact Or.inl h.symm
  · exact Or.inr h

lemma not_properAnc_self {n K G : ℕ} {C : BoolCircuit n K G} (g : Fin G) : ¬ ProperAnc C g g :=
  fun h => lt_irrefl _ (gateHeight_lt_of_properAnc C h)

/-- A wire value depends only on the flips of its ancestors. -/
lemma wv_congr {n K G : ℕ} (C : BoolCircuit n K G) (x : Fin n → Bool) {η η' : Fin G → Bool}
    (w : Fin (n + G)) (h : ∀ g, AncW C g w → η g = η' g) : wv C x η w = wv C x η' w := by
  obtain ⟨m, hm⟩ : ∃ m, w.1 = m := ⟨_, rfl⟩
  induction m using Nat.strong_induction_on generalizing w with
  | ind m ih =>
    rcases wire_cases w with ⟨k, rfl⟩ | ⟨g, rfl⟩
    · rw [wv_prim, wv_prim]
    · rw [wv_gate, wv_gate, h g (Or.inl rfl)]
      congr 2
      funext j
      refine ih (pw C g j).1 ?_ (pw C g j) (fun g' hg' => ?_) rfl
      · rw [← hm]; exact (C.inputs g j).2
      · exact h g' (ancW_gate.mpr (Or.inr (properAnc_of_ancW_pw hg')))

/-! ## The split-noise space -/

/-- Coordinates of the split-noise space: the input selector and two noise bits per gate. -/
inductive NC (G : ℕ) : Type
  | sel : NC G
  | n1 : Fin G → NC G
  | n2 : Fin G → NC G
  deriving DecidableEq, Fintype

/-- An exact split of the gate noise into `BSC(d₁)` followed by `BSC(d₂)`. -/
structure NoiseSplit where
  d₁ : ℝ
  d₂ : ℝ
  h10 : 0 ≤ d₁
  h11 : d₁ ≤ 1 / 2
  h20 : 0 ≤ d₂
  h21 : d₂ ≤ 1 / 2

namespace NoiseSplit

/-- `η₁ = (1 - 2 d₁)²`. -/
def η₁ (s : NoiseSplit) : ℝ := (1 - 2 * s.d₁) ^ 2
/-- `η₂ = (1 - 2 d₂)²`. -/
def η₂ (s : NoiseSplit) : ℝ := (1 - 2 * s.d₂) ^ 2
/-- Total gate noise `δ₀ = d₁ + d₂ - 2 d₁ d₂`. -/
def δ (s : NoiseSplit) : ℝ := s.d₁ + s.d₂ - 2 * s.d₁ * s.d₂

lemma h11' (s : NoiseSplit) : s.d₁ ≤ 1 := by linarith [s.h11]
lemma h21' (s : NoiseSplit) : s.d₂ ≤ 1 := by linarith [s.h21]
lemma η₁_nonneg (s : NoiseSplit) : 0 ≤ s.η₁ := sq_nonneg _
lemma η₂_nonneg (s : NoiseSplit) : 0 ≤ s.η₂ := sq_nonneg _
lemma η₁_le_one (s : NoiseSplit) : s.η₁ ≤ 1 := by
  unfold η₁; nlinarith [s.h10, s.h11]
lemma η₂_le_one (s : NoiseSplit) : s.η₂ ≤ 1 := by
  unfold η₂; nlinarith [s.h20, s.h21]

end NoiseSplit

/-- Success probabilities of the coordinates. -/
noncomputable def ncθ {G : ℕ} (s : NoiseSplit) : NC G → ℝ
  | .sel => 1 / 2
  | .n1 _ => s.d₁
  | .n2 _ => s.d₂

lemma ncθ_nonneg {G : ℕ} (s : NoiseSplit) (k : NC G) : 0 ≤ ncθ s k := by
  cases k <;> simp [ncθ, s.h10, s.h20]

lemma ncθ_le_one {G : ℕ} (s : NoiseSplit) (k : NC G) : ncθ s k ≤ 1 := by
  cases k
  · simp only [ncθ]; norm_num
  · exact s.h11'
  · exact s.h21'

/-- The split-noise probability space of a `G`-gate circuit. -/
noncomputable def circP {G : ℕ} (s : NoiseSplit) : ProbDist (NC G → Bool) :=
  prodBern (ncθ s) (ncθ_nonneg s) (ncθ_le_one s)

/-- Physical gate flips `n1 ⊕ n2`. -/
def gn {G : ℕ} (ω : NC G → Bool) (g : Fin G) : Bool := xor (ω (.n1 g)) (ω (.n2 g))

/-- The circuit input selected by the bit `b`. -/
def inAt {n : ℕ} (x : Fin n → Bool) (i : Fin n) (b : Bool) : Fin n → Bool :=
  if b then flipInput x i else x

/-- Fully noised wire `W_w`. -/
def wireV {n K G : ℕ} (C : BoolCircuit n K G) (x : Fin n → Bool) (i : Fin n) (ω : NC G → Bool)
    (w : Fin (n + G)) : Bool := wv C (inAt x i (ω .sel)) (gn ω) w

/-- Half-noised gate output `Ŵ_g = φ_g(W_{pa(g)}) ⊕ n1 g`. -/
def halfV {n K G : ℕ} (C : BoolCircuit n K G) (x : Fin n → Bool) (i : Fin n) (ω : NC G → Bool)
    (g : Fin G) : Bool := xor (C.gateFn g (fun j => wireV C x i ω (pw C g j))) (ω (.n1 g))

lemma wireV_gate {n K G : ℕ} (C : BoolCircuit n K G) (x : Fin n → Bool) (i : Fin n)
    (ω : NC G → Bool) (g : Fin G) :
    wireV C x i ω (gw g) = xor (halfV C x i ω g) (ω (.n2 g)) := by
  unfold wireV halfV
  rw [wv_gate, gn, Bool.xor_assoc]
  rfl

lemma wireV_prim {n K G : ℕ} (C : BoolCircuit n K G) (x : Fin n → Bool) (i : Fin n)
    (ω : NC G → Bool) (k : Fin n) : wireV C x i ω (primW k) = inAt x i (ω .sel) k :=
  wv_prim _ _ _ _

lemma wireV_indep {n K G : ℕ} (C : BoolCircuit n K G) (x : Fin n → Bool) (i : Fin n)
    (N : Set (NC G)) (hs : .sel ∉ N) (w : Fin (n + G))
    (h : ∀ g, AncW C g w → .n1 g ∉ N ∧ .n2 g ∉ N) : IndepOf N (fun ω => wireV C x i ω w) := by
  intro ω ω' hω
  simp only [wireV, hω _ hs]
  apply wv_congr
  intro g hg
  simp only [gn, hω _ (h g hg).1, hω _ (h g hg).2]

lemma halfV_indep {n K G : ℕ} (C : BoolCircuit n K G) (x : Fin n → Bool) (i : Fin n)
    (N : Set (NC G)) (hs : .sel ∉ N) (v : Fin G) (hv : .n1 v ∉ N)
    (h : ∀ g, ProperAnc C g v → .n1 g ∉ N ∧ .n2 g ∉ N) :
    IndepOf N (fun ω => halfV C x i ω v) := by
  intro ω ω' hω
  simp only [halfV, hω _ hv]
  congr 2
  funext j
  exact wireV_indep C x i N hs (pw C v j) (fun g hg => h g (properAnc_of_ancW_pw hg)) ω ω' hω

/-! ## Observations and the frontier functional -/

/-- Observation `(Ŵ_A, W_B, X_I)` (entries outside the frontier are masked by `false`). -/
def obs {n K G : ℕ} (C : BoolCircuit n K G) (x : Fin n → Bool) (i : Fin n)
    (σ : FrontierState n G) (ω : NC G → Bool) :
    (Fin G → Bool) × (Fin G → Bool) × (Fin n → Bool) :=
  (fun g => if g ∈ σ.A then halfV C x i ω g else false,
   fun g => if g ∈ σ.B then wireV C x i ω (gw g) else false,
   fun k => if k ∈ σ.I then inAt x i (ω .sel) k else false)

lemma obs_eq_iff {n K G : ℕ} (C : BoolCircuit n K G) (x : Fin n → Bool) (i : Fin n)
    (σ : FrontierState n G) (ω ω' : NC G → Bool) :
    obs C x i σ ω = obs C x i σ ω' ↔
      (∀ g ∈ σ.A, halfV C x i ω g = halfV C x i ω' g) ∧
      (∀ g ∈ σ.B, wireV C x i ω (gw g) = wireV C x i ω' (gw g)) ∧
      (∀ k ∈ σ.I, inAt x i (ω .sel) k = inAt x i (ω' .sel) k) := by
  unfold obs
  simp only [Prod.mk.injEq, funext_iff]
  refine and_congr ?_ (and_congr ?_ ?_) <;>
  · constructor
    · intro h g hg; have := h g; simpa [hg] using this
    · intro h g; split_ifs with hg
      · exact h g hg
      · rfl

lemma obs_indep {n K G : ℕ} (C : BoolCircuit n K G) (x : Fin n → Bool) (i : Fin n)
    (σ : FrontierState n G) (N : Set (NC G)) (hs : .sel ∉ N)
    (hA : ∀ a ∈ σ.A, .n1 a ∉ N ∧ ∀ g, ProperAnc C g a → .n1 g ∉ N ∧ .n2 g ∉ N)
    (hB : ∀ b ∈ σ.B, ∀ g, AncW C g (gw b) → .n1 g ∉ N ∧ .n2 g ∉ N) :
    IndepOf N (obs C x i σ) := by
  intro ω ω' hω
  rw [obs_eq_iff]
  refine ⟨fun a ha => ?_, fun b hb => ?_, fun k _ => by rw [hω _ hs]⟩
  · exact halfV_indep C x i N hs a (hA a ha).1 (hA a ha).2 ω ω' hω
  · exact wireV_indep C x i N hs (gw b) (hB b hb) ω ω' hω

/-- `∑_i I(U^{(i)}; Ŵ_A, W_B, X_I)` in nats. -/
noncomputable def tM {n K G : ℕ} (s : NoiseSplit) (C : BoolCircuit n K G) (x : Fin n → Bool)
    (σ : FrontierState n G) : ℝ :=
  ∑ i : Fin n, miRV (circP s) (fun ω => ω .sel) (obs C x i σ)

lemma tM_nonneg {n K G : ℕ} (s : NoiseSplit) (C : BoolCircuit n K G) (x : Fin n → Bool)
    (σ : FrontierState n G) : 0 ≤ tM s C x σ :=
  Finset.sum_nonneg (fun _ _ => miRV_nonneg _ _ _)

/-- Data processing between frontiers. -/
lemma tM_le_of_determines {n K G : ℕ} (s : NoiseSplit) (C : BoolCircuit n K G) (x : Fin n → Bool)
    {σ τ : FrontierState n G}
    (h : ∀ i ω ω', obs C x i τ ω = obs C x i τ ω' → obs C x i σ ω = obs C x i σ ω') :
    tM s C x σ ≤ tM s C x τ :=
  Finset.sum_le_sum (fun i _ => miRV_mono _ _ (h i))

lemma tM_mono {n K G : ℕ} (s : NoiseSplit) (C : BoolCircuit n K G) (x : Fin n → Bool)
    {σ τ : FrontierState n G} (hA : σ.A ⊆ τ.A) (hB : σ.B ⊆ τ.B) (hI : σ.I ⊆ τ.I) :
    tM s C x σ ≤ tM s C x τ := by
  apply tM_le_of_determines
  intro i ω ω' h
  rw [obs_eq_iff] at h ⊢
  exact ⟨fun g hg => h.1 g (hA hg), fun g hg => h.2.1 g (hB hg), fun k hk => h.2.2 k (hI hk)⟩

/-- Circuit form of the peeling inequality, summed over the flipped coordinate. -/
lemma tM_peel {n K G : ℕ} (s : NoiseSplit) (C : BoolCircuit n K G) (x : Fin n → Bool)
    {𝒴 𝒱 ι : Type} [Fintype 𝒴] [Fintype 𝒱] [Fintype ι] {𝒲 : ι → Type*} [∀ k, Fintype (𝒲 k)]
    (σ σ' : FrontierState n G) (τ : ι → FrontierState n G) (N : Set (NC G)) (hs : .sel ∉ N)
    (Y : Fin n → (NC G → Bool) → 𝒴) (V : Fin n → (NC G → Bool) → 𝒱)
    (g : Fin n → (Fin G → Bool) × (Fin G → Bool) × (Fin n → Bool) → 𝒴 → (NC G → Bool) → 𝒱)
    (hZ : ∀ i, IndepOf N (obs C x i σ')) (hY : ∀ i, IndepOf N (Y i))
    (hg : ∀ i z y, DependsOnlyOn N (g i z y))
    (hV : ∀ i ω, V i ω = g i (obs C x i σ' ω) (Y i ω) ω)
    (α : ι → ℝ) (hα : ∀ k, 0 ≤ α k) (f : (k : ι) → 𝒴 → 𝒲 k)
    (hS : ∀ i z, FamilySdpi (fun y => (circP s).map (g i z y)) α f)
    (hσ : ∀ i ω ω', obs C x i σ' ω = obs C x i σ' ω' → V i ω = V i ω' →
      obs C x i σ ω = obs C x i σ ω')
    (hτ : ∀ k i ω ω', obs C x i (τ k) ω = obs C x i (τ k) ω' →
      obs C x i σ' ω = obs C x i σ' ω' ∧ f k (Y i ω) = f k (Y i ω')) :
    tM s C x σ ≤ (1 - ∑ k, α k) * tM s C x σ' + ∑ k, α k * tM s C x (τ k) := by
  have hstep : ∀ i, miRV (circP s) (fun ω => ω .sel) (obs C x i σ) ≤
      (1 - ∑ k, α k) * miRV (circP s) (fun ω => ω .sel) (obs C x i σ') +
        ∑ k, α k * miRV (circP s) (fun ω => ω .sel) (obs C x i (τ k)) := by
    intro i
    have h1 : miRV (circP s) (fun ω => ω .sel) (obs C x i σ) ≤
        miRV (circP s) (fun ω => ω .sel) (fun ω => (obs C x i σ' ω, V i ω)) := by
      apply miRV_mono
      intro ω ω' h
      simp only [Prod.mk.injEq] at h
      exact hσ i ω ω' h.1 h.2
    have h2 := miRV_peel (ncθ s) (ncθ_nonneg s) (ncθ_le_one s) N (fun ω : NC G → Bool => ω .sel)
      (obs C x i σ') (Y i) (V i) (g i) (fun ω ω' h => h _ hs) (hZ i) (hY i) (hg i) (hV i) α f (hS i)
    refine h1.trans (h2.trans ?_)
    have h3 : ∀ k, miRV (circP s) (fun ω => ω .sel) (fun ω => (obs C x i σ' ω, f k (Y i ω))) ≤
        miRV (circP s) (fun ω => ω .sel) (obs C x i (τ k)) := by
      intro k
      apply miRV_mono
      intro ω ω' h
      have := hτ k i ω ω' h
      simp only [Prod.mk.injEq]
      exact this
    exact add_le_add le_rfl (Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (h3 k) (hα k)))
  unfold tM
  calc _ ≤ ∑ i, ((1 - ∑ k, α k) * miRV (circP s) (fun ω => ω .sel) (obs C x i σ') +
        ∑ k, α k * miRV (circP s) (fun ω => ω .sel) (obs C x i (τ k))) :=
        Finset.sum_le_sum (fun i _ => hstep i)
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
        congr 1
        apply Finset.sum_congr rfl; intro k _; rw [Finset.mul_sum]

end InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport
