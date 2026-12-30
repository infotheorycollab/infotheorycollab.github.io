import InfoTheory.Core.Entropy
import InfoTheory.Known.EntropyRegion
import InfoTheory.Bridge.CoverThomas

/-!
# Wiretap Network Model, Secrecy Capacities, and Almost-Entropic Geometry

Formalizes Section II of *Secure Network Coding for General Wiretap Collections*:
- Unit-capacity directed acyclic wiretap networks `(G, T, Z)` (`WiretapDAG`)
- Source-only-randomness, deterministic-relay wiretap network codes (`WiretapCode`)
- Weak, zero-error strong, and perfect secrecy achievability and capacities
  (`weakSecrecyCap`, `zeroErrorStrongSecrecyCap`, `perfectSecrecyCap`)
- Bounded almost-entropic slices `K_m(b)`, matroids, independent-closure dependence pairs,
  `ℓ_∞` distance to `K_a`, and Hausdorff distance `d_H`.
-/

open scoped BigOperators
open Filter Topology

namespace InfoTheory.PaperProofs.SecureNetworkCodingWiretap

open InfoTheory InfoTheory.Bridge

/-! ### 1. Wiretap Network Model -/

/-- A finite unit-capacity directed acyclic multigraph with distinguished source,
nonempty sink set, nonempty explicit wiretap collection, and a topological ordering. -/
structure WiretapDAG where
  numV : ℕ
  numE : ℕ
  tail : Fin numE → Fin numV
  head : Fin numE → Fin numV
  source : Fin numV
  sinks : Finset (Fin numV)
  wiretaps : Finset (Finset (Fin numE))
  topoOrd : Fin numV → ℕ
  acyclic : ∀ e : Fin numE, topoOrd (tail e) < topoOrd (head e)
  sinks_nonempty : sinks.Nonempty
  source_not_sink : source ∉ sinks
  wiretaps_nonempty : wiretaps.Nonempty

namespace WiretapDAG

/-- Edges entering vertex `v`. -/
def inEdges (G : WiretapDAG) (v : Fin G.numV) : Finset (Fin G.numE) :=
  Finset.univ.filter (fun e => G.head e = v)

/-- Edges leaving vertex `v`. -/
def outEdges (G : WiretapDAG) (v : Fin G.numV) : Finset (Fin G.numE) :=
  Finset.univ.filter (fun e => G.tail e = v)

/-- A DAG is simple if no two distinct edges share both tail and head. -/
def IsSimple (G : WiretapDAG) : Prop :=
  ∀ e₁ e₂ : Fin G.numE, G.tail e₁ = G.tail e₂ → G.head e₁ = G.head e₂ → e₁ = e₂

/-- Add the empty wiretap set `∅` to `G.wiretaps`. -/
def withEmptyTap (G : WiretapDAG) : WiretapDAG where
  numV := G.numV
  numE := G.numE
  tail := G.tail
  head := G.head
  source := G.source
  sinks := G.sinks
  wiretaps := insert ∅ G.wiretaps
  topoOrd := G.topoOrd
  acyclic := G.acyclic
  sinks_nonempty := G.sinks_nonempty
  source_not_sink := G.source_not_sink
  wiretaps_nonempty := ⟨∅, Finset.mem_insert_self _ _⟩

end WiretapDAG

/-! ### 2. Wiretap Network Codes (Definition 1) -/

/-- A blocklength-`n`, message-size-`K` wiretap network code with source-only private
randomness and deterministic relays. -/
structure WiretapCode (G : WiretapDAG) (n K : ℕ) where
  K_pos : 0 < K
  numRand : ℕ
  numRand_pos : 0 < numRand
  randDist : ProbDist (Fin numRand)
  sourceEnc : Fin K → Fin numRand → (e : Fin G.numE) → G.tail e = G.source → (Fin n → Bool)
  relay : (e : Fin G.numE) → G.tail e ≠ G.source →
    ((e' : Fin G.numE) → G.head e' = G.tail e → (Fin n → Bool)) → (Fin n → Bool)
  dec : (t : Fin G.numV) → t ∈ G.sinks →
    ((e' : Fin G.numE) → G.head e' = t → (Fin n → Bool)) → Fin K

/-- Extensionality for `ProbDist`: two distributions with equal pmfs are equal. -/
@[ext]
lemma probDist_ext {α : Type*} [Fintype α] {P Q : ProbDist α}
    (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P; cases Q; congr; exact funext h

namespace WiretapCode

variable {G : WiretapDAG} {n K : ℕ}

/-- Evaluate the symbol carried on edge `e` by well-founded induction along `G.topoOrd (G.tail e)`. -/
def evalEdge (c : WiretapCode G n K) (m : Fin K) (r : Fin c.numRand) :
    Fin G.numE → (Fin n → Bool) :=
  WellFounded.fix (InvImage.wf (fun e => G.topoOrd (G.tail e)) wellFounded_lt)
    (fun e rec =>
      if h : G.tail e = G.source then
        c.sourceEnc m r e h
      else
        c.relay e h (fun e' he' => rec e' (by
          show G.topoOrd (G.tail e') < G.topoOrd (G.tail e)
          rw [← he']
          exact G.acyclic e')))

lemma evalEdge_source (c : WiretapCode G n K) (m : Fin K) (r : Fin c.numRand)
    (e : Fin G.numE) (h : G.tail e = G.source) :
    c.evalEdge m r e = c.sourceEnc m r e h := by
  unfold evalEdge
  rw [WellFounded.fix_eq]
  simp [h]

lemma evalEdge_relay (c : WiretapCode G n K) (m : Fin K) (r : Fin c.numRand)
    (e : Fin G.numE) (h : G.tail e ≠ G.source) :
    c.evalEdge m r e = c.relay e h (fun e' _ => c.evalEdge m r e') := by
  unfold evalEdge
  rw [WellFounded.fix_eq]
  simp [h]

/-- Joint distribution of uniform message `M ∈ Fin K` and independent source randomness `Θ`. -/
noncomputable def inputDist (c : WiretapCode G n K) : ProbDist (Fin K × Fin c.numRand) :=
  letI : Nonempty (Fin K) := ⟨⟨0, c.K_pos⟩⟩
  ProbDist.uniform.prod c.randDist

/-- Decoding estimate at sink `t`. -/
def decodeAt (c : WiretapCode G n K) (t : Fin G.numV) (ht : t ∈ G.sinks)
    (m : Fin K) (r : Fin c.numRand) : Fin K :=
  c.dec t ht (fun e' _ => c.evalEdge m r e')

/-- Error probability `Pr[M̂_t ≠ M]` at sink `t`. -/
noncomputable def sinkErrorProb (c : WiretapCode G n K) (t : Fin G.numV) (ht : t ∈ G.sinks) : ℝ :=
  ∑ p : Fin K × Fin c.numRand, if c.decodeAt t ht p.1 p.2 ≠ p.1 then c.inputDist.pmf p else 0

lemma sinkErrorProb_nonneg (c : WiretapCode G n K) (t : Fin G.numV) (ht : t ∈ G.sinks) :
    0 ≤ c.sinkErrorProb t ht :=
  Finset.sum_nonneg (fun p _ => by split_ifs; exact c.inputDist.nonneg p; exact le_rfl)

/-- Joint distribution of `(M, Y_Z)` for a wiretap edge subset `Z`. -/
noncomputable def tapJointDist (c : WiretapCode G n K) (Z : Finset (Fin G.numE)) :
    ProbDist (Fin K × ({ e : Fin G.numE // e ∈ Z } → (Fin n → Bool))) :=
  c.inputDist.map (fun p => (p.1, fun e => c.evalEdge p.1 p.2 e.1))

/-- Total wiretap leakage `I(M; Y_Z)` in bits. -/
noncomputable def wiretapLeakage (c : WiretapCode G n K) (Z : Finset (Fin G.numE)) : ℝ :=
  mutualInfo (c.tapJointDist Z)

lemma wiretapLeakage_nonneg (c : WiretapCode G n K) (Z : Finset (Fin G.numE)) :
    0 ≤ c.wiretapLeakage Z :=
  mutualInfo_nonneg (c.tapJointDist Z)

lemma wiretapLeakage_empty (c : WiretapCode G n K) : c.wiretapLeakage ∅ = 0 := by
  unfold wiretapLeakage mutualInfo
  have hsub : Subsingleton ({ e : Fin G.numE // e ∈ (∅ : Finset (Fin G.numE)) } → (Fin n → Bool)) :=
    ⟨fun f g => funext (fun ⟨_, h⟩ => absurd h (Finset.notMem_empty _))⟩
  have hcard : Fintype.card ({ e : Fin G.numE // e ∈ (∅ : Finset (Fin G.numE)) } → (Fin n → Bool)) = 1 :=
    Fintype.card_unique
  have h1 : shannonEntropy (c.tapJointDist ∅).snd = 0 := by
    unfold shannonEntropy
    have huniq : Unique ({ e : Fin G.numE // e ∈ (∅ : Finset (Fin G.numE)) } → (Fin n → Bool)) :=
      ⟨⟨fun x => absurd x.2 (Finset.notMem_empty _)⟩, fun f => hsub.elim f _⟩
    have hsum := (c.tapJointDist ∅).snd.sum_one
    rw [Fintype.sum_unique] at hsum ⊢
    rw [hsum]
    simp [negPLogP, log2]
  have h2 : shannonEntropy (c.tapJointDist ∅) = shannonEntropy (c.tapJointDist ∅).fst := by
    have huniq : Unique ({ e : Fin G.numE // e ∈ (∅ : Finset (Fin G.numE)) } → (Fin n → Bool)) :=
      ⟨⟨fun x => absurd x.2 (Finset.notMem_empty _)⟩, fun f => hsub.elim f _⟩
    let e : (Fin K × ({ e : Fin G.numE // e ∈ (∅ : Finset (Fin G.numE)) } → (Fin n → Bool))) ≃ Fin K :=
      Equiv.prodUnique _ _
    have hmap : (c.tapJointDist ∅).map e = (c.tapJointDist ∅).fst := by
      apply probDist_ext; intro a
      simp only [ProbDist.map, ProbDist.fst, e]
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_unique, Equiv.prodUnique_apply]
      rw [Finset.sum_eq_single a]
      · simp
      · intro x _ hx; simp [hx]
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [← hmap, shannonEntropy_map_equiv]
  linarith

/-- Trivial rate-0 code with `K = 1` (zero error and zero leakage at any blocklength `n`). -/
noncomputable def trivialCode (G : WiretapDAG) (n : ℕ) : WiretapCode G n 1 where
  K_pos := Nat.one_pos
  numRand := 1
  numRand_pos := Nat.one_pos
  randDist := ProbDist.uniform
  sourceEnc := fun _ _ _ _ _ => false
  relay := fun _ _ _ _ => false
  dec := fun _ _ _ => ⟨0, Nat.one_pos⟩

lemma trivialCode_error_zero (G : WiretapDAG) (n : ℕ) (t : Fin G.numV) (ht : t ∈ G.sinks) :
    (trivialCode G n).sinkErrorProb t ht = 0 := by
  unfold sinkErrorProb
  refine Finset.sum_eq_zero (fun p _ => ?_)
  have : (trivialCode G n).decodeAt t ht p.1 p.2 = p.1 := Subsingleton.elim _ _
  simp [this]

lemma trivialCode_leakage_zero (G : WiretapDAG) (n : ℕ) (Z : Finset (Fin G.numE)) :
    (trivialCode G n).wiretapLeakage Z = 0 := by
  unfold wiretapLeakage mutualInfo
  have h1 : shannonEntropy ((trivialCode G n).tapJointDist Z).fst = 0 := by
    unfold shannonEntropy
    have hsum := ((trivialCode G n).tapJointDist Z).fst.sum_one
    rw [Fintype.sum_unique] at hsum ⊢
    rw [hsum]; simp [negPLogP, log2]
  have h2 : shannonEntropy ((trivialCode G n).tapJointDist Z) =
      shannonEntropy ((trivialCode G n).tapJointDist Z).snd := by
    let e : (Fin 1 × ({ e : Fin G.numE // e ∈ Z } → (Fin n → Bool))) ≃
        ({ e : Fin G.numE // e ∈ Z } → (Fin n → Bool)) := Equiv.uniqueProd _ _
    have hmap : ((trivialCode G n).tapJointDist Z).map e = ((trivialCode G n).tapJointDist Z).snd := by
      apply probDist_ext; intro b
      simp only [ProbDist.map, ProbDist.snd, e]
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_unique, Equiv.uniqueProd_apply]
      rw [Finset.sum_eq_single b]
      · simp
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ b) h
    rw [← hmap, shannonEntropy_map_equiv]
  linarith

/-- Transport a `WiretapCode G n K` to `G.withEmptyTap` (same graph, only adds `∅` to `wiretaps`). -/
def toWithEmptyTap (c : WiretapCode G n K) : WiretapCode G.withEmptyTap n K where
  K_pos := c.K_pos
  numRand := c.numRand
  numRand_pos := c.numRand_pos
  randDist := c.randDist
  sourceEnc := c.sourceEnc
  relay := c.relay
  dec := c.dec

/-- Transport a `WiretapCode G.withEmptyTap n K` back to `G`. -/
def ofWithEmptyTap (c : WiretapCode G.withEmptyTap n K) : WiretapCode G n K where
  K_pos := c.K_pos
  numRand := c.numRand
  numRand_pos := c.numRand_pos
  randDist := c.randDist
  sourceEnc := c.sourceEnc
  relay := c.relay
  dec := c.dec

lemma evalEdge_toWithEmptyTap (c : WiretapCode G n K) (m : Fin K) (r : Fin c.numRand) (e : Fin G.numE) :
    c.toWithEmptyTap.evalEdge m r e = c.evalEdge m r e := rfl

lemma evalEdge_ofWithEmptyTap (c : WiretapCode G.withEmptyTap n K) (m : Fin K) (r : Fin c.numRand)
    (e : Fin G.numE) : c.ofWithEmptyTap.evalEdge m r e = c.evalEdge m r e := rfl

lemma sinkErrorProb_toWithEmptyTap (c : WiretapCode G n K) (t : Fin G.numV) (ht : t ∈ G.sinks) :
    c.toWithEmptyTap.sinkErrorProb t ht = c.sinkErrorProb t ht := rfl

lemma sinkErrorProb_ofWithEmptyTap (c : WiretapCode G.withEmptyTap n K) (t : Fin G.numV)
    (ht : t ∈ G.sinks) : c.ofWithEmptyTap.sinkErrorProb t ht = c.sinkErrorProb t ht := rfl

lemma wiretapLeakage_toWithEmptyTap (c : WiretapCode G n K) (Z : Finset (Fin G.numE)) :
    c.toWithEmptyTap.wiretapLeakage Z = c.wiretapLeakage Z := rfl

lemma wiretapLeakage_ofWithEmptyTap (c : WiretapCode G.withEmptyTap n K) (Z : Finset (Fin G.numE)) :
    c.ofWithEmptyTap.wiretapLeakage Z = c.wiretapLeakage Z := rfl

end WiretapCode

/-! ### 3. Achievability and Secrecy Capacities (Definition 2) -/

/-- Weakly securely achievable rate (Definition 2(1)). -/
def WeaklyAchievable (G : WiretapDAG) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∃ (n : ℕ → ℕ), Tendsto n atTop atTop ∧
    ∃ (c : ∀ j, WiretapCode G (n j) (2 ^ Nat.ceil ((n j : ℝ) * R))),
      (∀ t (ht : t ∈ G.sinks), Tendsto (fun j => (c j).sinkErrorProb t ht) atTop (nhds 0)) ∧
      (∀ Z ∈ G.wiretaps, Tendsto (fun j => (c j).wiretapLeakage Z / (n j : ℝ)) atTop (nhds 0))

/-- Zero-error strongly securely achievable rate (Definition 2(2)). -/
def ZeroErrorStronglyAchievable (G : WiretapDAG) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∃ (n : ℕ → ℕ), Tendsto n atTop atTop ∧
    ∃ (c : ∀ j, WiretapCode G (n j) (2 ^ Nat.ceil ((n j : ℝ) * R))),
      (∀ j t (ht : t ∈ G.sinks), (c j).sinkErrorProb t ht = 0) ∧
      (∀ Z ∈ G.wiretaps, Tendsto (fun j => (c j).wiretapLeakage Z) atTop (nhds 0))

/-- Perfectly securely achievable rate (Definition 2(3)). -/
def PerfectlyAchievable (G : WiretapDAG) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∃ (n K : ℕ → ℕ), Tendsto n atTop atTop ∧
    Tendsto (fun j => log2 (K j : ℝ) / (n j : ℝ)) atTop (nhds R) ∧
    ∃ (c : ∀ j, WiretapCode G (n j) (K j)),
      (∀ j t (ht : t ∈ G.sinks), (c j).sinkErrorProb t ht = 0) ∧
      (∀ j, ∀ Z ∈ G.wiretaps, (c j).wiretapLeakage Z = 0)

/-- Weak secrecy capacity `C_s^w(G, T, Z)`. -/
noncomputable def weakSecrecyCap (G : WiretapDAG) : ℝ :=
  sSup { R : ℝ | WeaklyAchievable G R }

/-- Zero-error strong secrecy capacity `C_s^zs(G, T, Z)`. -/
noncomputable def zeroErrorStrongSecrecyCap (G : WiretapDAG) : ℝ :=
  sSup { R : ℝ | ZeroErrorStronglyAchievable G R }

/-- Perfect secrecy capacity `C_s^p(G, T, Z)`. -/
noncomputable def perfectSecrecyCap (G : WiretapDAG) : ℝ :=
  sSup { R : ℝ | PerfectlyAchievable G R }

lemma zero_perfectlyAchievable (G : WiretapDAG) : PerfectlyAchievable G 0 := by
  refine ⟨le_rfl, fun j => j + 1, fun _ => 1, ?_, ?_, fun j => WiretapCode.trivialCode G (j + 1), ?_, ?_⟩
  · exact tendsto_add_atTop_nat 1
  · simp [log2]
  · intro j t ht; exact WiretapCode.trivialCode_error_zero G (j + 1) t ht
  · intro j Z _; exact WiretapCode.trivialCode_leakage_zero G (j + 1) Z

lemma zero_zeroErrorStronglyAchievable (G : WiretapDAG) : ZeroErrorStronglyAchievable G 0 := by
  have hK : ∀ j : ℕ, 2 ^ Nat.ceil (((j + 1 : ℕ) : ℝ) * 0) = 1 := fun j => by simp
  refine ⟨le_rfl, fun j => j + 1, tendsto_add_atTop_nat 1,
    fun j => (hK j).symm ▸ WiretapCode.trivialCode G (j + 1), ?_, ?_⟩
  · intro j t ht
    have h1 := WiretapCode.trivialCode_error_zero G (j + 1) t ht
    have hEq : ∀ (K : ℕ) (h : K = 1),
        (h.symm ▸ WiretapCode.trivialCode G (j + 1) : WiretapCode G (j + 1) K).sinkErrorProb t ht = 0 := by
      intro K h; subst h; exact h1
    exact hEq _ (hK j)
  · intro Z _
    have hzero : ∀ j : ℕ,
        ((hK j).symm ▸ WiretapCode.trivialCode G (j + 1) :
          WiretapCode G (j + 1) (2 ^ Nat.ceil (((j + 1 : ℕ) : ℝ) * 0))).wiretapLeakage Z = 0 := by
      intro j
      have h1 := WiretapCode.trivialCode_leakage_zero G (j + 1) Z
      have hEq : ∀ (K : ℕ) (h : K = 1),
          (h.symm ▸ WiretapCode.trivialCode G (j + 1) : WiretapCode G (j + 1) K).wiretapLeakage Z = 0 := by
        intro K h; subst h; exact h1
      exact hEq _ (hK j)
    simp_rw [hzero]; exact tendsto_const_nhds

lemma zeroErrorStronglyAchievable_imp_weakly (G : WiretapDAG) {R : ℝ}
    (h : ZeroErrorStronglyAchievable G R) : WeaklyAchievable G R := by
  obtain ⟨hR, n, hn, c, herr, hleak⟩ := h
  refine ⟨hR, n, hn, c, ?_, ?_⟩
  · intro t ht
    have : (fun j => (c j).sinkErrorProb t ht) = fun _ => 0 := funext (fun j => herr j t ht)
    rw [this]; exact tendsto_const_nhds
  · intro Z hZ
    have hinv : Tendsto (fun j => ((n j : ℝ))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hn)
    have := (hleak Z hZ).mul hinv
    simpa [div_eq_mul_inv] using this

lemma zero_weaklyAchievable (G : WiretapDAG) : WeaklyAchievable G 0 :=
  zeroErrorStronglyAchievable_imp_weakly G (zero_zeroErrorStronglyAchievable G)

lemma weaklyAchievable_withEmptyTap (G : WiretapDAG) (R : ℝ) :
    WeaklyAchievable G.withEmptyTap R ↔ WeaklyAchievable G R := by
  constructor
  · rintro ⟨hR, n, hn, c, herr, hleak⟩
    exact ⟨hR, n, hn, fun j => (c j).ofWithEmptyTap, herr,
      fun Z hZ => hleak Z (Finset.mem_insert_of_mem hZ)⟩
  · rintro ⟨hR, n, hn, c, herr, hleak⟩
    refine ⟨hR, n, hn, fun j => (c j).toWithEmptyTap, herr, fun Z hZ => ?_⟩
    rcases Finset.mem_insert.mp hZ with hZ0 | hZ'
    · subst hZ0
      refine tendsto_const_nhds.congr (fun j => ?_)
      symm
      change (c j).toWithEmptyTap.wiretapLeakage (∅ : Finset (Fin G.withEmptyTap.numE)) / (n j : ℝ) = 0
      rw [WiretapCode.wiretapLeakage_empty, zero_div]
    · exact hleak Z hZ'

lemma weakSecrecyCap_withEmptyTap (G : WiretapDAG) :
    weakSecrecyCap G.withEmptyTap = weakSecrecyCap G := by
  unfold weakSecrecyCap
  congr 1; ext R; exact weaklyAchievable_withEmptyTap G R

lemma zeroErrorStronglyAchievable_withEmptyTap (G : WiretapDAG) (R : ℝ) :
    ZeroErrorStronglyAchievable G.withEmptyTap R ↔ ZeroErrorStronglyAchievable G R := by
  constructor
  · rintro ⟨hR, n, hn, c, herr, hleak⟩
    exact ⟨hR, n, hn, fun j => (c j).ofWithEmptyTap, herr,
      fun Z hZ => hleak Z (Finset.mem_insert_of_mem hZ)⟩
  · rintro ⟨hR, n, hn, c, herr, hleak⟩
    refine ⟨hR, n, hn, fun j => (c j).toWithEmptyTap, herr, fun Z hZ => ?_⟩
    rcases Finset.mem_insert.mp hZ with hZ0 | hZ'
    · subst hZ0
      refine tendsto_const_nhds.congr (fun j => ?_)
      symm
      exact WiretapCode.wiretapLeakage_empty (c j).toWithEmptyTap
    · exact hleak Z hZ'

lemma zeroErrorStrongSecrecyCap_withEmptyTap (G : WiretapDAG) :
    zeroErrorStrongSecrecyCap G.withEmptyTap = zeroErrorStrongSecrecyCap G := by
  unfold zeroErrorStrongSecrecyCap
  congr 1; ext R; exact zeroErrorStronglyAchievable_withEmptyTap G R

lemma perfectlyAchievable_withEmptyTap (G : WiretapDAG) (R : ℝ) :
    PerfectlyAchievable G.withEmptyTap R ↔ PerfectlyAchievable G R := by
  constructor
  · rintro ⟨hR, n, K, hn, hrate, c, herr, hleak⟩
    exact ⟨hR, n, K, hn, hrate, fun j => (c j).ofWithEmptyTap, herr,
      fun j Z hZ => hleak j Z (Finset.mem_insert_of_mem hZ)⟩
  · rintro ⟨hR, n, K, hn, hrate, c, herr, hleak⟩
    refine ⟨hR, n, K, hn, hrate, fun j => (c j).toWithEmptyTap, herr, fun j Z hZ => ?_⟩
    rcases Finset.mem_insert.mp hZ with rfl | hZ'
    · exact WiretapCode.wiretapLeakage_empty _
    · exact hleak j Z hZ'

lemma perfectSecrecyCap_withEmptyTap (G : WiretapDAG) :
    perfectSecrecyCap G.withEmptyTap = perfectSecrecyCap G := by
  unfold perfectSecrecyCap
  congr 1; ext R; exact perfectlyAchievable_withEmptyTap G R

/-! ### 4. Bounded Almost-Entropic Slices, Matroids, and Hausdorff Distance -/

/-- Conditional entropy notation `h(A | B) = h(A ∪ B) - h(B)` for set functions. -/
def condSetFn {α : Type*} [DecidableEq α] (h : Finset α → ℝ) (A B : Finset α) : ℝ :=
  h (A ∪ B) - h B

/-- Mutual information notation `I_h(A; B) = h(A) + h(B) - h(A ∪ B)`. -/
def miSetFn {α : Type*} [DecidableEq α] (h : Finset α → ℝ) (A B : Finset α) : ℝ :=
  h A + h B - h (A ∪ B)

/-- Conditional mutual information `I_h(A; B | C) = h(A ∪ C) + h(B ∪ C) - h(A ∪ B ∪ C) - h(C)`. -/
def cmiSetFn {α : Type*} [DecidableEq α] (h : Finset α → ℝ) (A B C : Finset α) : ℝ :=
  h (A ∪ C) + h (B ∪ C) - h (A ∪ B ∪ C) - h C

/-- Compact bounded almost-entropic slice `K_m(b) = { h ∈ K_m : h([m]) ≤ b }`. -/
def KmSlice (m : ℕ) (b : ℝ) : Set (Finset (Fin m) → ℝ) :=
  { h | InAlmostEntropicCone m h ∧ h Finset.univ ≤ b }

/-- Sup-norm distance `‖u - v‖_∞ = max_{A} |u A - v A|` on `Finset (Fin m) → ℝ`. -/
noncomputable def supDist {m : ℕ} (u v : Finset (Fin m) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun A => |u A - v A|)

lemma supDist_nonneg {m : ℕ} (u v : Finset (Fin m) → ℝ) : 0 ≤ supDist u v :=
  le_trans (abs_nonneg (u ∅ - v ∅)) (Finset.le_sup' (fun A => |u A - v A|) (Finset.mem_univ ∅))

lemma abs_sub_le_supDist {m : ℕ} (u v : Finset (Fin m) → ℝ) (A : Finset (Fin m)) :
    |u A - v A| ≤ supDist u v :=
  Finset.le_sup' (fun S => |u S - v S|) (Finset.mem_univ A)

lemma supDist_le_iff {m : ℕ} {u v : Finset (Fin m) → ℝ} {c : ℝ} :
    supDist u v ≤ c ↔ ∀ A : Finset (Fin m), |u A - v A| ≤ c := by
  unfold supDist
  simp [Finset.sup'_le_iff]

lemma supDist_comm {m : ℕ} (u v : Finset (Fin m) → ℝ) : supDist u v = supDist v u := by
  unfold supDist
  congr 1; funext A; exact abs_sub_comm (u A) (v A)

lemma supDist_triangle {m : ℕ} (u v w : Finset (Fin m) → ℝ) :
    supDist u w ≤ supDist u v + supDist v w := by
  rw [supDist_le_iff]
  intro A
  calc |u A - w A| = |(u A - v A) + (v A - w A)| := by ring_nf
    _ ≤ |u A - v A| + |v A - w A| := abs_add_le _ _
    _ ≤ supDist u v + supDist v w := add_le_add (abs_sub_le_supDist u v A) (abs_sub_le_supDist v w A)

/-- Point-to-set `ℓ_∞` distance `dist_∞(v, S) = inf_{u ∈ S} ‖v - u‖_∞`. -/
noncomputable def distInf {m : ℕ} (v : Finset (Fin m) → ℝ) (S : Set (Finset (Fin m) → ℝ)) : ℝ :=
  sInf { r : ℝ | ∃ u ∈ S, r = supDist v u }

/-- Hausdorff distance `d_H(X, Y)` with respect to `supDist`. -/
noncomputable def hausdorffDist {m : ℕ} (X Y : Set (Finset (Fin m) → ℝ)) : ℝ :=
  max (sSup { r : ℝ | ∃ x ∈ X, r = distInf x Y }) (sSup { r : ℝ | ∃ y ∈ Y, r = distInf y X })

/-- A finite matroid `M = ([a], ρ)` given by its integer-valued rank function `ρ : Finset (Fin a) → ℕ`. -/
structure FiniteMatroid (a : ℕ) where
  rank : Finset (Fin a) → ℕ
  rank_empty : rank ∅ = 0
  rank_mono : ∀ {S T : Finset (Fin a)}, S ⊆ T → rank S ≤ rank T
  rank_submod : ∀ S T : Finset (Fin a), rank (S ∪ T) + rank (S ∩ T) ≤ rank S + rank T
  rank_singleton_le : ∀ i : Fin a, rank {i} ≤ 1

namespace FiniteMatroid

/-- Real-valued rank vector `ρ : Finset (Fin a) → ℝ`. -/
def rankReal {a : ℕ} (M : FiniteMatroid a) : Finset (Fin a) → ℝ :=
  fun S => (M.rank S : ℝ)

/-- Total rank `r = ρ([a])`. -/
def totalRank {a : ℕ} (M : FiniteMatroid a) : ℕ :=
  M.rank Finset.univ

/-- `M` is loopless if `ρ({i}) = 1` for every element `i`. -/
def IsLoopless {a : ℕ} (M : FiniteMatroid a) : Prop :=
  ∀ i : Fin a, M.rank {i} = 1

/-- `J` is independent if `ρ(J) = |J|`. -/
def IsIndependent {a : ℕ} (M : FiniteMatroid a) (J : Finset (Fin a)) : Prop :=
  M.rank J = J.card

/-- `F` is a basis if it is independent of cardinality `totalRank`. -/
def IsBasis {a : ℕ} (M : FiniteMatroid a) (F : Finset (Fin a)) : Prop :=
  M.IsIndependent F ∧ F.card = M.totalRank

/-- Independent-closure dependence pairs `P_dep(M)`. -/
def depPairs {a : ℕ} (M : FiniteMatroid a) : Finset (Fin a × Finset (Fin a)) :=
  Finset.univ.filter (fun p => M.rank p.2 = p.2.card ∧ p.1 ∉ p.2 ∧ M.rank (insert p.1 p.2) = p.2.card)

/-- `M` is almost entropic if its real rank vector lies in `K_a`. -/
def IsAlmostEntropic {a : ℕ} (M : FiniteMatroid a) : Prop :=
  InAlmostEntropicCone a M.rankReal

/-- `ℓ_∞` distance `d = dist_∞(ρ, K_a)`. -/
noncomputable def distToKm {a : ℕ} (M : FiniteMatroid a) : ℝ :=
  distInf M.rankReal { h | InAlmostEntropicCone a h }

end FiniteMatroid

end InfoTheory.PaperProofs.SecureNetworkCodingWiretap
