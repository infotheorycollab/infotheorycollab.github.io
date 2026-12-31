import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.Prelim

/-!
# Linear Secure Aggregation Schemes and Same-Field Time-Sharing

Reusable achievability infrastructure for `secure-aggregation-groupwise-keys-capacity`:
1. `LinearSecAgg F H U T`: additive/linear encoders over a finite field `F` with uniform
   `F^{keyDim e}` keys, automatically inducing a `SecAggScheme H U T`.
2. `isDecodable_of_decoder`: deterministic zero-error recovery implies `IsDecodable`.
3. `isSecure_of_keyShift`: additive key-shift cancellation implies delayed-dropout security
   `IsSecure` (via `security_iff_law_eq` from `Prelim.lean`).
4. `achievesRates_of_valid`: vector-length rate bounds `xDim k / L ≤ R1`, `yDim / L ≤ R2`,
   `keyDim e / L ≤ Re e` imply `AchievesRates`.
5. `timeShare`: parallel concatenation of `a` copies of `S₁` and `b` copies of `S₂` over the
   same field `F`, preserving decodability and security and yielding closure convexity for
   `JointCapacityRegion`, `JointCommonCapacityRegion`, and `CommCapacityRegion`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacity

/-- An additive (in particular, `F`-linear) two-round secure aggregation scheme over a finite
    field `F` with uniform `F^{keyDim e}` edge keys. -/
structure LinearSecAgg (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {K : ℕ} (H : Hypergraph K) (U T : ℕ) where
  L : ℕ
  hL : 0 < L
  keyDim : {e // e ∈ H.edges} → ℕ
  xDim : Fin K → ℕ
  yDim : (U1 : Finset (Fin K)) → U ≤ U1.card → Fin K → ℕ
  enc1 : (k : Fin K) → (Fin L → F) →
    (∀ e : {e : {e // e ∈ H.edges} // k ∈ e.1}, Fin (keyDim e.1) → F) → (Fin (xDim k) → F)
  enc2 : (U1 : Finset (Fin K)) → (hU1 : U ≤ U1.card) → (k : Fin K) → k ∈ U1 →
    (Fin L → F) → (∀ e : {e : {e // e ∈ H.edges} // k ∈ e.1}, Fin (keyDim e.1) → F) →
    (Fin (yDim U1 hU1 k) → F)
  enc1_add : ∀ k w₁ w₂ z₁ z₂,
    enc1 k (w₁ + w₂) (z₁ + z₂) = enc1 k w₁ z₁ + enc1 k w₂ z₂
  enc2_add : ∀ U1 hU1 k hk w₁ w₂ z₁ z₂,
    enc2 U1 hU1 k hk (w₁ + w₂) (z₁ + z₂) = enc2 U1 hU1 k hk w₁ z₁ + enc2 U1 hU1 k hk w₂ z₂

namespace LinearSecAgg

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {K U T : ℕ} {H : Hypergraph K} (S : LinearSecAgg F H U T)

/-- Convert a `LinearSecAgg` into a `SecAggScheme` with uniform `F^{keyDim e}` edge keys. -/
noncomputable def toSecAggScheme : SecAggScheme H U T where
  F := F
  L := S.L
  hL := S.hL
  KeyType := fun e => Fin (S.keyDim e) → F
  keyDist := fun e => ProbDist.uniform (α := Fin (S.keyDim e) → F)
  XType := fun k => Fin (S.xDim k) → F
  YType := fun U1 hU1 k => Fin (S.yDim U1 hU1 k) → F
  enc1 := S.enc1
  enc2 := S.enc2

omit [DecidableEq F] in
lemma Hq_le_dim {Ω : Type*} [Fintype Ω] (P : ProbDist Ω) {d : ℕ} (f : Ω → (Fin d → F)) :
    Hq (Fintype.card F) P f ≤ (d : ℝ) := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hqpos : 0 < log2 (Fintype.card F) := log2_pos_of_two_le hq
  unfold Hq
  rw [div_le_iff₀ hqpos]
  have hle : H2 P f ≤ log2 (Fintype.card (Fin d → F)) := shannonEntropy_le_log2_card (P.map f)
  have hcard : Fintype.card (Fin d → F) = (Fintype.card F) ^ d := by simp
  rw [hcard] at hle
  have hlog : log2 ((Fintype.card F) ^ d : ℕ) = (d : ℝ) * log2 (Fintype.card F) := by
    unfold log2
    rw [Nat.cast_pow, Real.log_pow, mul_div_assoc]
  linarith

lemma Hq_Z_le_keyDim (e : {e // e ∈ H.edges}) :
    Hq S.toSecAggScheme.q S.toSecAggScheme.dist (S.toSecAggScheme.Z e) ≤ (S.keyDim e : ℝ) :=
  Hq_le_dim S.toSecAggScheme.dist (S.toSecAggScheme.Z e)

lemma achievesRates_of_valid {R1 R2 : ℝ} {Re : {e // e ∈ H.edges} → ℝ}
    (hvalid : S.toSecAggScheme.IsValid)
    (hR1 : ∀ k : Fin K, (S.xDim k : ℝ) / (S.L : ℝ) ≤ R1)
    (hR2 : ∀ (U1 : Finset (Fin K)) (hU1 : U ≤ U1.card) (k : Fin K), k ∈ U1 →
      (S.yDim U1 hU1 k : ℝ) / (S.L : ℝ) ≤ R2)
    (hRe : ∀ e : {e // e ∈ H.edges}, (S.keyDim e : ℝ) / (S.L : ℝ) ≤ Re e) :
    S.toSecAggScheme.AchievesRates R1 R2 Re := by
  have hLpos : (0 : ℝ) < (S.L : ℝ) := Nat.cast_pos.mpr S.hL
  refine ⟨hvalid, ?_, ?_, ?_⟩
  · intro k
    have h1 : Hq S.toSecAggScheme.q S.toSecAggScheme.dist (S.toSecAggScheme.X k) ≤ (S.xDim k : ℝ) :=
      Hq_le_dim S.toSecAggScheme.dist (S.toSecAggScheme.X k)
    exact (div_le_div_of_nonneg_right h1 hLpos.le).trans (hR1 k)
  · intro U1 hU1 k hk
    have h1 : Hq S.toSecAggScheme.q S.toSecAggScheme.dist (S.toSecAggScheme.Y U1 hU1 k hk) ≤
        (S.yDim U1 hU1 k : ℝ) :=
      Hq_le_dim S.toSecAggScheme.dist (S.toSecAggScheme.Y U1 hU1 k hk)
    exact (div_le_div_of_nonneg_right h1 hLpos.le).trans (hR2 U1 hU1 k hk)
  · intro e
    exact (div_le_div_of_nonneg_right (S.Hq_Z_le_keyDim e) hLpos.le).trans (hRe e)

/-- Helper: `H_2(f(X) | X) = 0`. -/
lemma H2Cond_comp_self_eq_zero {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    (P : ProbDist Ω) (X : Ω → α) (f : α → β) :
    H2Cond P (f ∘ X) X = 0 := by
  have hge := H2Cond_nonneg P (f ∘ X) X
  have hle : H2Cond P (f ∘ X) X ≤ H2Cond P X X := H2Cond_comp_left_le P X f X
  have hself : H2Cond P X X = 0 := by
    unfold H2Cond
    have hpair : H2 P (fun ω => (X ω, X ω)) = H2 P X := by
      apply le_antisymm
      · exact H2_comp_le P X (fun x => (x, x))
      · exact H2_comp_le P (fun ω => (X ω, X ω)) Prod.fst
    linarith
  linarith

/-- Deterministic zero-error decoding implies `IsDecodable`. -/
lemma isDecodable_of_decoder
    (hdec : ∀ (U1 U2 : Finset (Fin K)) (hU1 : U ≤ U1.card) (hsub : U2 ⊆ U1), U ≤ U2.card →
      ∃ dec : ((∀ k : ↥U1, Fin (S.xDim k.1) → F) × (∀ k : ↥U2, Fin (S.yDim U1 hU1 k.1) → F)) →
          (Fin S.L → F),
        ∀ ω : S.toSecAggScheme.Omega,
          dec (S.toSecAggScheme.XSet U1 ω, S.toSecAggScheme.YSet U1 U2 hU1 hsub ω) =
            S.toSecAggScheme.Sigma U1 ω) :
    S.toSecAggScheme.IsDecodable := by
  intro U1 U2 hU1 hsub hU2
  rcases hdec U1 U2 hU1 hsub hU2 with ⟨dec, hrec⟩
  let obs : S.toSecAggScheme.Omega →
      ((∀ k : ↥U1, Fin (S.xDim k.1) → F) × (∀ k : ↥U2, Fin (S.yDim U1 hU1 k.1) → F)) :=
    fun ω => (S.toSecAggScheme.XSet U1 ω, S.toSecAggScheme.YSet U1 U2 hU1 hsub ω)
  have hcomp : (S.toSecAggScheme.Sigma U1 : S.toSecAggScheme.Omega → Fin S.L → F) = dec ∘ obs := by
    funext ω; exact (hrec ω).symm
  unfold HqCond
  have h0 : H2Cond S.toSecAggScheme.dist (dec ∘ obs) obs = 0 :=
    H2Cond_comp_self_eq_zero S.toSecAggScheme.dist obs dec
  have heq : H2Cond S.toSecAggScheme.dist (S.toSecAggScheme.Sigma U1) obs =
      H2Cond S.toSecAggScheme.dist (dec ∘ obs) obs :=
    congrArg (fun g => H2Cond S.toSecAggScheme.dist g obs) hcomp
  change H2Cond S.toSecAggScheme.dist (S.toSecAggScheme.Sigma U1) obs / log2 S.toSecAggScheme.q = 0
  rw [heq, h0, zero_div]

/-- Additive key-shift cancellation implies delayed-dropout security `IsSecure`. -/
lemma isSecure_of_keyShift
    (hshift : ∀ (U1 C : Finset (Fin K)) (hU1 : U ≤ U1.card), C.card ≤ T →
      ∀ (Δw : Fin K → Fin S.L → F),
        (∀ k ∈ C, Δw k = 0) →
        (∀ l : Fin S.L, ∑ k ∈ U1 \ C, Δw k l = 0) →
        ∃ (Δz : ∀ e : {e // e ∈ H.edges}, Fin (S.keyDim e) → F),
          (∀ e, ¬ Disjoint e.1 C → Δz e = 0) ∧
          (∀ k : Fin K, S.enc1 k (Δw k) (fun e => Δz e.1) = 0) ∧
          (∀ k : Fin K, ∀ hk : k ∈ U1, S.enc2 U1 hU1 k hk (Δw k) (fun e => Δz e.1) = 0)) :
    S.toSecAggScheme.IsSecure := by
  intro U1 C hU1 hCT
  unfold IqCond
  suffices h0 : I2Cond S.toSecAggScheme.dist (S.toSecAggScheme.WSet (Hypergraph.honestUsers C))
      (fun ω => (S.toSecAggScheme.XAll ω, S.toSecAggScheme.YSet U1 U1 hU1 Finset.Subset.rfl ω))
      (fun ω => (S.toSecAggScheme.Sigma (U1 \ C) ω, S.toSecAggScheme.D C ω)) = 0 by
    rw [h0, zero_div]
  rw [S.toSecAggScheme.security_iff_law_eq U1 C hU1]
  intro w w' hagree hsum
  let w0 : Fin K → Fin S.L → F := w
  let w0' : Fin K → Fin S.L → F := w'
  let Δw : Fin K → Fin S.L → F := fun k l => w0' k l - w0 k l
  have hΔwC : ∀ k ∈ C, Δw k = 0 := by
    intro k hk; funext l; dsimp [Δw, w0, w0']; rw [hagree k hk]; exact sub_self _
  have hΔwSum : ∀ l : Fin S.L, ∑ k ∈ U1 \ C, Δw k l = 0 := by
    intro l
    have h1 : (∑ k ∈ U1 \ C, w0' k l) = ∑ k ∈ U1 \ C, w0 k l := (congrFun hsum l).symm
    change ∑ k ∈ U1 \ C, (w0' k l - w0 k l) = 0
    rw [Finset.sum_sub_distrib, h1, sub_self]
  obtain ⟨Δz, hΔzC, hΔz1, hΔz2⟩ := hshift U1 C hU1 hCT Δw hΔwC hΔwSum
  let shift : (∀ e : {e // e ∈ H.edges}, Fin (S.keyDim e) → F) ≃
      (∀ e : {e // e ∈ H.edges}, Fin (S.keyDim e) → F) :=
    { toFun := fun z e => z e + Δz e
      invFun := fun z e => z e - Δz e
      left_inv := fun z => by funext e l; simp
      right_inv := fun z => by funext e l; simp }
  have hpmf_const : ∀ z₁ z₂,
      S.toSecAggScheme.keyProductDist.pmf z₁ = S.toSecAggScheme.keyProductDist.pmf z₂ := by
    intro z₁ z₂
    unfold SecAggScheme.keyProductDist piDist
    dsimp [toSecAggScheme]
    refine Finset.prod_congr rfl fun e _ => ?_
    simp [ProbDist.uniform]
  let f (ww : Fin K → Fin S.L → F) (z : ∀ e : {e // e ∈ H.edges}, Fin (S.keyDim e) → F) :=
    ((S.toSecAggScheme.XAll (S.toSecAggScheme.splitOmega.symm (ww, z)),
      S.toSecAggScheme.YSet U1 U1 hU1 Finset.Subset.rfl (S.toSecAggScheme.splitOmega.symm (ww, z))),
     S.toSecAggScheme.ZEdges (H.colludingEdges C) (S.toSecAggScheme.splitOmega.symm (ww, z)))
  have hcomp : ∀ z, f w' (shift z) = f w z := by
    intro z
    have hw'_eq : ∀ k, w0' k = w0 k + Δw k :=
      fun k => by funext l; dsimp [Δw, Pi.add_apply]; ring
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · funext k
      change S.enc1 k (w0' k) (fun e => z e.1 + Δz e.1) = S.enc1 k (w0 k) (fun e => z e.1)
      rw [hw'_eq k]
      have hadd := S.enc1_add k (w0 k) (Δw k) (fun e => z e.1) (fun e => Δz e.1)
      rw [hΔz1 k, add_zero] at hadd
      exact hadd
    · funext k
      change S.enc2 U1 hU1 k.1 k.2 (w0' k.1) (fun e => z e.1 + Δz e.1) =
        S.enc2 U1 hU1 k.1 k.2 (w0 k.1) (fun e => z e.1)
      rw [hw'_eq k.1]
      have hadd := S.enc2_add U1 hU1 k.1 k.2 (w0 k.1) (Δw k.1) (fun e => z e.1) (fun e => Δz e.1)
      rw [hΔz2 k.1 k.2, add_zero] at hadd
      exact hadd
    · funext e
      change z e.1 + Δz e.1 = z e.1
      have hnd : ¬ Disjoint e.1.1 C := (Finset.mem_filter.mp e.2).2
      rw [hΔzC e.1 hnd, add_zero]
  change S.toSecAggScheme.keyProductDist.map (f w) = S.toSecAggScheme.keyProductDist.map (f w')
  cases hK : S.toSecAggScheme.keyProductDist with
  | mk pmf hnn hsum1 =>
    unfold ProbDist.map
    congr; funext y
    refine Finset.sum_bij (fun z _ => shift z) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => shift.injective h)
      (fun z _ => ⟨shift.symm z, Finset.mem_univ _, shift.apply_symm_apply z⟩) ?_
    intro z _
    have hpc := hpmf_const z (shift z)
    rw [hK] at hpc
    rw [hcomp z, hpc]

/-! ### Parallel Concatenation (Time-Sharing) over a Fixed Finite Field `F` -/

/-- Index splitting equivalence for parallel time-sharing of `a` copies of dimension `d₁` and
    `b` copies of dimension `d₂`. -/
def tsEquiv (a d₁ b d₂ : ℕ) : Fin (a * d₁ + b * d₂) ≃ (Fin a × Fin d₁) ⊕ (Fin b × Fin d₂) :=
  (finSumFinEquiv.symm).trans (Equiv.sumCongr finProdFinEquiv.symm finProdFinEquiv.symm)

/-- Parallel concatenation of `a` copies of `S₁` and `b` copies of `S₂` over the same field `F`. -/
def timeShare (S₁ S₂ : LinearSecAgg F H U T) (a b : ℕ) (hab : 0 < a * S₁.L + b * S₂.L) :
    LinearSecAgg F H U T :=
  { L := a * S₁.L + b * S₂.L
    hL := hab
    keyDim := fun e => a * S₁.keyDim e + b * S₂.keyDim e
    xDim := fun k => a * S₁.xDim k + b * S₂.xDim k
    yDim := fun U1 hU1 k => a * S₁.yDim U1 hU1 k + b * S₂.yDim U1 hU1 k
    enc1 := fun k w z idx =>
      match tsEquiv a (S₁.xDim k) b (S₂.xDim k) idx with
      | Sum.inl (ia, j) =>
          S₁.enc1 k (fun l => w ((tsEquiv a S₁.L b S₂.L).symm (Sum.inl (ia, l))))
            (fun e l => z e ((tsEquiv a (S₁.keyDim e.1) b (S₂.keyDim e.1)).symm (Sum.inl (ia, l)))) j
      | Sum.inr (ib, j) =>
          S₂.enc1 k (fun l => w ((tsEquiv a S₁.L b S₂.L).symm (Sum.inr (ib, l))))
            (fun e l => z e ((tsEquiv a (S₁.keyDim e.1) b (S₂.keyDim e.1)).symm (Sum.inr (ib, l)))) j
    enc2 := fun U1 hU1 k hk w z idx =>
      match tsEquiv a (S₁.yDim U1 hU1 k) b (S₂.yDim U1 hU1 k) idx with
      | Sum.inl (ia, j) =>
          S₁.enc2 U1 hU1 k hk (fun l => w ((tsEquiv a S₁.L b S₂.L).symm (Sum.inl (ia, l))))
            (fun e l => z e ((tsEquiv a (S₁.keyDim e.1) b (S₂.keyDim e.1)).symm (Sum.inl (ia, l)))) j
      | Sum.inr (ib, j) =>
          S₂.enc2 U1 hU1 k hk (fun l => w ((tsEquiv a S₁.L b S₂.L).symm (Sum.inr (ib, l))))
            (fun e l => z e ((tsEquiv a (S₁.keyDim e.1) b (S₂.keyDim e.1)).symm (Sum.inr (ib, l)))) j
    enc1_add := fun k w₁ w₂ z₁ z₂ => by
      funext idx; dsimp only [Pi.add_apply]
      cases tsEquiv a (S₁.xDim k) b (S₂.xDim k) idx with
      | inl p =>
        exact congrFun (S₁.enc1_add k
          (fun l => w₁ ((tsEquiv a S₁.L b S₂.L).symm (Sum.inl (p.1, l))))
          (fun l => w₂ ((tsEquiv a S₁.L b S₂.L).symm (Sum.inl (p.1, l))))
          (fun e l => z₁ e ((tsEquiv a (S₁.keyDim e.1) b (S₂.keyDim e.1)).symm (Sum.inl (p.1, l))))
          (fun e l => z₂ e ((tsEquiv a (S₁.keyDim e.1) b (S₂.keyDim e.1)).symm (Sum.inl (p.1, l))))) p.2
      | inr p =>
        exact congrFun (S₂.enc1_add k
          (fun l => w₁ ((tsEquiv a S₁.L b S₂.L).symm (Sum.inr (p.1, l))))
          (fun l => w₂ ((tsEquiv a S₁.L b S₂.L).symm (Sum.inr (p.1, l))))
          (fun e l => z₁ e ((tsEquiv a (S₁.keyDim e.1) b (S₂.keyDim e.1)).symm (Sum.inr (p.1, l))))
          (fun e l => z₂ e ((tsEquiv a (S₁.keyDim e.1) b (S₂.keyDim e.1)).symm (Sum.inr (p.1, l))))) p.2
    enc2_add := fun U1 hU1 k hk w₁ w₂ z₁ z₂ => by
      funext idx; dsimp only [Pi.add_apply]
      cases tsEquiv a (S₁.yDim U1 hU1 k) b (S₂.yDim U1 hU1 k) idx with
      | inl p =>
        exact congrFun (S₁.enc2_add U1 hU1 k hk
          (fun l => w₁ ((tsEquiv a S₁.L b S₂.L).symm (Sum.inl (p.1, l))))
          (fun l => w₂ ((tsEquiv a S₁.L b S₂.L).symm (Sum.inl (p.1, l))))
          (fun e l => z₁ e ((tsEquiv a (S₁.keyDim e.1) b (S₂.keyDim e.1)).symm (Sum.inl (p.1, l))))
          (fun e l => z₂ e ((tsEquiv a (S₁.keyDim e.1) b (S₂.keyDim e.1)).symm (Sum.inl (p.1, l))))) p.2
      | inr p =>
        exact congrFun (S₂.enc2_add U1 hU1 k hk
          (fun l => w₁ ((tsEquiv a S₁.L b S₂.L).symm (Sum.inr (p.1, l))))
          (fun l => w₂ ((tsEquiv a S₁.L b S₂.L).symm (Sum.inr (p.1, l))))
          (fun e l => z₁ e ((tsEquiv a (S₁.keyDim e.1) b (S₂.keyDim e.1)).symm (Sum.inr (p.1, l))))
          (fun e l => z₂ e ((tsEquiv a (S₁.keyDim e.1) b (S₂.keyDim e.1)).symm (Sum.inr (p.1, l))))) p.2 }

/-- Time-sharing preserves deterministic decodability. -/
lemma timeShare_isDecodable (S₁ S₂ : LinearSecAgg F H U T) (a b : ℕ)
    (hab : 0 < a * S₁.L + b * S₂.L)
    (hdec₁ : ∀ (U1 U2 : Finset (Fin K)) (hU1 : U ≤ U1.card) (hsub : U2 ⊆ U1), U ≤ U2.card →
      ∃ dec : ((∀ k : ↥U1, Fin (S₁.xDim k.1) → F) × (∀ k : ↥U2, Fin (S₁.yDim U1 hU1 k.1) → F)) →
          (Fin S₁.L → F),
        ∀ ω : S₁.toSecAggScheme.Omega,
          dec (S₁.toSecAggScheme.XSet U1 ω, S₁.toSecAggScheme.YSet U1 U2 hU1 hsub ω) =
            S₁.toSecAggScheme.Sigma U1 ω)
    (hdec₂ : ∀ (U1 U2 : Finset (Fin K)) (hU1 : U ≤ U1.card) (hsub : U2 ⊆ U1), U ≤ U2.card →
      ∃ dec : ((∀ k : ↥U1, Fin (S₂.xDim k.1) → F) × (∀ k : ↥U2, Fin (S₂.yDim U1 hU1 k.1) → F)) →
          (Fin S₂.L → F),
        ∀ ω : S₂.toSecAggScheme.Omega,
          dec (S₂.toSecAggScheme.XSet U1 ω, S₂.toSecAggScheme.YSet U1 U2 hU1 hsub ω) =
            S₂.toSecAggScheme.Sigma U1 ω) :
    (timeShare S₁ S₂ a b hab).toSecAggScheme.IsDecodable := by
  apply isDecodable_of_decoder
  intro U1 U2 hU1 hsub hU2
  rcases hdec₁ U1 U2 hU1 hsub hU2 with ⟨dec₁, hrec₁⟩
  rcases hdec₂ U1 U2 hU1 hsub hU2 with ⟨dec₂, hrec₂⟩
  refine ⟨fun p idx => match tsEquiv a S₁.L b S₂.L idx with
    | Sum.inl (ia, l) =>
        dec₁ (fun k j => p.1 k ((tsEquiv a (S₁.xDim k.1) b (S₂.xDim k.1)).symm (Sum.inl (ia, j))),
              fun k j => p.2 k ((tsEquiv a (S₁.yDim U1 hU1 k.1) b (S₂.yDim U1 hU1 k.1)).symm (Sum.inl (ia, j)))) l
    | Sum.inr (ib, l) =>
        dec₂ (fun k j => p.1 k ((tsEquiv a (S₁.xDim k.1) b (S₂.xDim k.1)).symm (Sum.inr (ib, j))),
              fun k j => p.2 k ((tsEquiv a (S₁.yDim U1 hU1 k.1) b (S₂.yDim U1 hU1 k.1)).symm (Sum.inr (ib, j)))) l, ?_⟩
  intro ω
  funext idx
  dsimp only [SecAggScheme.Sigma, SecAggScheme.W]
  cases hidx : tsEquiv a S₁.L b S₂.L idx with
  | inl p =>
    rcases p with ⟨ia, l⟩
    dsimp only
    let ω₁ : S₁.toSecAggScheme.Omega := fun i => match i with
      | Sum.inl k => fun l' => ω (Sum.inl k) ((tsEquiv a S₁.L b S₂.L).symm (Sum.inl (ia, l')))
      | Sum.inr e => fun l' => ω (Sum.inr e) ((tsEquiv a (S₁.keyDim e) b (S₂.keyDim e)).symm (Sum.inl (ia, l')))
    have hr := congrFun (hrec₁ ω₁) l
    have heqX : (fun (k : ↥U1) j => ((timeShare S₁ S₂ a b hab).toSecAggScheme.XSet U1 ω k :
        Fin ((timeShare S₁ S₂ a b hab).xDim k.1) → F)
        ((tsEquiv a (S₁.xDim k.1) b (S₂.xDim k.1)).symm (Sum.inl (ia, j)))) =
        S₁.toSecAggScheme.XSet U1 ω₁ := by
      funext k j
      change (timeShare S₁ S₂ a b hab).enc1 k.1 (ω (Sum.inl k.1)) (fun e => ω (Sum.inr e.1))
        ((tsEquiv a (S₁.xDim k.1) b (S₂.xDim k.1)).symm (Sum.inl (ia, j))) = _
      dsimp only [timeShare]
      rw [Equiv.apply_symm_apply]; rfl
    have heqY : (fun (k : ↥U2) j => ((timeShare S₁ S₂ a b hab).toSecAggScheme.YSet U1 U2 hU1 hsub ω k :
        Fin ((timeShare S₁ S₂ a b hab).yDim U1 hU1 k.1) → F)
        ((tsEquiv a (S₁.yDim U1 hU1 k.1) b (S₂.yDim U1 hU1 k.1)).symm (Sum.inl (ia, j)))) =
        S₁.toSecAggScheme.YSet U1 U2 hU1 hsub ω₁ := by
      funext k j
      change (timeShare S₁ S₂ a b hab).enc2 U1 hU1 k.1 (hsub k.2) (ω (Sum.inl k.1))
        (fun e => ω (Sum.inr e.1))
        ((tsEquiv a (S₁.yDim U1 hU1 k.1) b (S₂.yDim U1 hU1 k.1)).symm (Sum.inl (ia, j))) = _
      dsimp only [timeShare]
      rw [Equiv.apply_symm_apply]; rfl
    rw [heqX, heqY, hr]
    dsimp [SecAggScheme.Sigma, SecAggScheme.W, ω₁]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact congrArg (ω (Sum.inl k)) (by rw [← hidx]; exact Equiv.symm_apply_apply (tsEquiv a S₁.L b S₂.L) idx)
  | inr p =>
    rcases p with ⟨ib, l⟩
    dsimp only
    let ω₂ : S₂.toSecAggScheme.Omega := fun i => match i with
      | Sum.inl k => fun l' => ω (Sum.inl k) ((tsEquiv a S₁.L b S₂.L).symm (Sum.inr (ib, l')))
      | Sum.inr e => fun l' => ω (Sum.inr e) ((tsEquiv a (S₁.keyDim e) b (S₂.keyDim e)).symm (Sum.inr (ib, l')))
    have hr := congrFun (hrec₂ ω₂) l
    have heqX : (fun (k : ↥U1) j => ((timeShare S₁ S₂ a b hab).toSecAggScheme.XSet U1 ω k :
        Fin ((timeShare S₁ S₂ a b hab).xDim k.1) → F)
        ((tsEquiv a (S₁.xDim k.1) b (S₂.xDim k.1)).symm (Sum.inr (ib, j)))) =
        S₂.toSecAggScheme.XSet U1 ω₂ := by
      funext k j
      change (timeShare S₁ S₂ a b hab).enc1 k.1 (ω (Sum.inl k.1)) (fun e => ω (Sum.inr e.1))
        ((tsEquiv a (S₁.xDim k.1) b (S₂.xDim k.1)).symm (Sum.inr (ib, j))) = _
      dsimp only [timeShare]
      rw [Equiv.apply_symm_apply]; rfl
    have heqY : (fun (k : ↥U2) j => ((timeShare S₁ S₂ a b hab).toSecAggScheme.YSet U1 U2 hU1 hsub ω k :
        Fin ((timeShare S₁ S₂ a b hab).yDim U1 hU1 k.1) → F)
        ((tsEquiv a (S₁.yDim U1 hU1 k.1) b (S₂.yDim U1 hU1 k.1)).symm (Sum.inr (ib, j)))) =
        S₂.toSecAggScheme.YSet U1 U2 hU1 hsub ω₂ := by
      funext k j
      change (timeShare S₁ S₂ a b hab).enc2 U1 hU1 k.1 (hsub k.2) (ω (Sum.inl k.1))
        (fun e => ω (Sum.inr e.1))
        ((tsEquiv a (S₁.yDim U1 hU1 k.1) b (S₂.yDim U1 hU1 k.1)).symm (Sum.inr (ib, j))) = _
      dsimp only [timeShare]
      rw [Equiv.apply_symm_apply]; rfl
    rw [heqX, heqY, hr]
    dsimp [SecAggScheme.Sigma, SecAggScheme.W, ω₂]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact congrArg (ω (Sum.inl k)) (by rw [← hidx]; exact Equiv.symm_apply_apply (tsEquiv a S₁.L b S₂.L) idx)

/-- Time-sharing preserves additive key-shift security. -/
lemma timeShare_isSecure (S₁ S₂ : LinearSecAgg F H U T) (a b : ℕ)
    (hab : 0 < a * S₁.L + b * S₂.L)
    (hsh₁ : ∀ (U1 C : Finset (Fin K)) (hU1 : U ≤ U1.card), C.card ≤ T →
      ∀ (Δw : Fin K → Fin S₁.L → F),
        (∀ k ∈ C, Δw k = 0) → (∀ l : Fin S₁.L, ∑ k ∈ U1 \ C, Δw k l = 0) →
        ∃ (Δz : ∀ e : {e // e ∈ H.edges}, Fin (S₁.keyDim e) → F),
          (∀ e, ¬ Disjoint e.1 C → Δz e = 0) ∧
          (∀ k : Fin K, S₁.enc1 k (Δw k) (fun e => Δz e.1) = 0) ∧
          (∀ k : Fin K, ∀ hk : k ∈ U1, S₁.enc2 U1 hU1 k hk (Δw k) (fun e => Δz e.1) = 0))
    (hsh₂ : ∀ (U1 C : Finset (Fin K)) (hU1 : U ≤ U1.card), C.card ≤ T →
      ∀ (Δw : Fin K → Fin S₂.L → F),
        (∀ k ∈ C, Δw k = 0) → (∀ l : Fin S₂.L, ∑ k ∈ U1 \ C, Δw k l = 0) →
        ∃ (Δz : ∀ e : {e // e ∈ H.edges}, Fin (S₂.keyDim e) → F),
          (∀ e, ¬ Disjoint e.1 C → Δz e = 0) ∧
          (∀ k : Fin K, S₂.enc1 k (Δw k) (fun e => Δz e.1) = 0) ∧
          (∀ k : Fin K, ∀ hk : k ∈ U1, S₂.enc2 U1 hU1 k hk (Δw k) (fun e => Δz e.1) = 0)) :
    (timeShare S₁ S₂ a b hab).toSecAggScheme.IsSecure := by
  apply isSecure_of_keyShift
  intro U1 C hU1 hCT Δw hΔwC hΔwSum
  have h1 : ∀ ia : Fin a, ∃ Δz : ∀ e : {e // e ∈ H.edges}, Fin (S₁.keyDim e) → F,
      (∀ e, ¬ Disjoint e.1 C → Δz e = 0) ∧
      (∀ k, S₁.enc1 k (fun l => Δw k ((tsEquiv a S₁.L b S₂.L).symm (Sum.inl (ia, l)))) (fun e => Δz e.1) = 0) ∧
      (∀ k (hk : k ∈ U1), S₁.enc2 U1 hU1 k hk
        (fun l => Δw k ((tsEquiv a S₁.L b S₂.L).symm (Sum.inl (ia, l)))) (fun e => Δz e.1) = 0) := fun ia =>
    hsh₁ U1 C hU1 hCT (fun k l => Δw k ((tsEquiv a S₁.L b S₂.L).symm (Sum.inl (ia, l))))
      (fun k hk => by funext l; exact congrFun (hΔwC k hk) _)
      (fun l => hΔwSum ((tsEquiv a S₁.L b S₂.L).symm (Sum.inl (ia, l))))
  have h2 : ∀ ib : Fin b, ∃ Δz : ∀ e : {e // e ∈ H.edges}, Fin (S₂.keyDim e) → F,
      (∀ e, ¬ Disjoint e.1 C → Δz e = 0) ∧
      (∀ k, S₂.enc1 k (fun l => Δw k ((tsEquiv a S₁.L b S₂.L).symm (Sum.inr (ib, l)))) (fun e => Δz e.1) = 0) ∧
      (∀ k (hk : k ∈ U1), S₂.enc2 U1 hU1 k hk
        (fun l => Δw k ((tsEquiv a S₁.L b S₂.L).symm (Sum.inr (ib, l)))) (fun e => Δz e.1) = 0) := fun ib =>
    hsh₂ U1 C hU1 hCT (fun k l => Δw k ((tsEquiv a S₁.L b S₂.L).symm (Sum.inr (ib, l))))
      (fun k hk => by funext l; exact congrFun (hΔwC k hk) _)
      (fun l => hΔwSum ((tsEquiv a S₁.L b S₂.L).symm (Sum.inr (ib, l))))
  choose Δz₁ hΔz₁C hΔz₁1 hΔz₁2 using h1
  choose Δz₂ hΔz₂C hΔz₂1 hΔz₂2 using h2
  refine ⟨fun e idx => match tsEquiv a (S₁.keyDim e) b (S₂.keyDim e) idx with
    | Sum.inl (ia, l) => Δz₁ ia e l
    | Sum.inr (ib, l) => Δz₂ ib e l, ?_, ?_, ?_⟩
  · intro e hnd; funext idx; dsimp only
    cases tsEquiv a (S₁.keyDim e) b (S₂.keyDim e) idx with
    | inl p => exact congrFun (hΔz₁C p.1 e hnd) p.2
    | inr p => exact congrFun (hΔz₂C p.1 e hnd) p.2
  · intro k; funext idx; dsimp only [timeShare]
    cases tsEquiv a (S₁.xDim k) b (S₂.xDim k) idx with
    | inl p =>
      dsimp only
      have harg : (fun (e : {e : ↥H.edges // k ∈ e.1}) l =>
          match tsEquiv a (S₁.keyDim e.1) b (S₂.keyDim e.1)
            ((tsEquiv a (S₁.keyDim e.1) b (S₂.keyDim e.1)).symm (Sum.inl (p.1, l))) with
          | Sum.inl (ia, l') => Δz₁ ia e.1 l' | Sum.inr (ib, l') => Δz₂ ib e.1 l') =
          (fun (e : {e : ↥H.edges // k ∈ e.1}) => Δz₁ p.1 e.1) := by funext e l; rw [Equiv.apply_symm_apply]
      simpa using (congrArg (fun g => S₁.enc1 k (fun l => Δw k ((tsEquiv a S₁.L b S₂.L).symm (Sum.inl (p.1, l)))) g p.2) harg).trans
        (congrFun (hΔz₁1 p.1 k) p.2)
    | inr p =>
      dsimp only
      have harg : (fun (e : {e : ↥H.edges // k ∈ e.1}) l =>
          match tsEquiv a (S₁.keyDim e.1) b (S₂.keyDim e.1)
            ((tsEquiv a (S₁.keyDim e.1) b (S₂.keyDim e.1)).symm (Sum.inr (p.1, l))) with
          | Sum.inl (ia, l') => Δz₁ ia e.1 l' | Sum.inr (ib, l') => Δz₂ ib e.1 l') =
          (fun (e : {e : ↥H.edges // k ∈ e.1}) => Δz₂ p.1 e.1) := by funext e l; rw [Equiv.apply_symm_apply]
      simpa using (congrArg (fun g => S₂.enc1 k (fun l => Δw k ((tsEquiv a S₁.L b S₂.L).symm (Sum.inr (p.1, l)))) g p.2) harg).trans
        (congrFun (hΔz₂1 p.1 k) p.2)
  · intro k hk; funext idx; dsimp only [timeShare]
    cases tsEquiv a (S₁.yDim U1 hU1 k) b (S₂.yDim U1 hU1 k) idx with
    | inl p =>
      dsimp only
      have harg : (fun (e : {e : ↥H.edges // k ∈ e.1}) l =>
          match tsEquiv a (S₁.keyDim e.1) b (S₂.keyDim e.1)
            ((tsEquiv a (S₁.keyDim e.1) b (S₂.keyDim e.1)).symm (Sum.inl (p.1, l))) with
          | Sum.inl (ia, l') => Δz₁ ia e.1 l' | Sum.inr (ib, l') => Δz₂ ib e.1 l') =
          (fun (e : {e : ↥H.edges // k ∈ e.1}) => Δz₁ p.1 e.1) := by funext e l; rw [Equiv.apply_symm_apply]
      simpa using (congrArg (fun g => S₁.enc2 U1 hU1 k hk (fun l => Δw k ((tsEquiv a S₁.L b S₂.L).symm (Sum.inl (p.1, l)))) g p.2) harg).trans
        (congrFun (hΔz₁2 p.1 k hk) p.2)
    | inr p =>
      dsimp only
      have harg : (fun (e : {e : ↥H.edges // k ∈ e.1}) l =>
          match tsEquiv a (S₁.keyDim e.1) b (S₂.keyDim e.1)
            ((tsEquiv a (S₁.keyDim e.1) b (S₂.keyDim e.1)).symm (Sum.inr (p.1, l))) with
          | Sum.inl (ia, l') => Δz₁ ia e.1 l' | Sum.inr (ib, l') => Δz₂ ib e.1 l') =
          (fun (e : {e : ↥H.edges // k ∈ e.1}) => Δz₂ p.1 e.1) := by funext e l; rw [Equiv.apply_symm_apply]
      simpa using (congrArg (fun g => S₂.enc2 U1 hU1 k hk (fun l => Δw k ((tsEquiv a S₁.L b S₂.L).symm (Sum.inr (p.1, l)))) g p.2) harg).trans
        (congrFun (hΔz₂2 p.1 k hk) p.2)

end LinearSecAgg

section Monotonicity

variable {K U T : ℕ} {H : Hypergraph K}

/-- Upward monotonicity of `AchievableJoint`. -/
lemma achievableJoint_mono {R1 R2 R1' R2' : ℝ} {Re Re' : {e // e ∈ H.edges} → ℝ}
    (h : (R1, R2, Re) ∈ AchievableJoint H U T)
    (h1 : R1 ≤ R1') (h2 : R2 ≤ R2') (he : ∀ e, Re e ≤ Re' e) :
    (R1', R2', Re') ∈ AchievableJoint H U T := by
  rcases h with ⟨S, hval, hR1, hR2, hRe⟩
  exact ⟨S, hval, fun k => (hR1 k).trans h1, fun U1 hU1 k hk => (hR2 U1 hU1 k hk).trans h2,
    fun e => (hRe e).trans (he e)⟩

/-- Upward monotonicity of `AchievableCommon`. -/
lemma achievableCommon_mono {R1 R2 RZ R1' R2' RZ' : ℝ}
    (h : (R1, R2, RZ) ∈ AchievableCommon H U T)
    (h1 : R1 ≤ R1') (h2 : R2 ≤ R2') (hZ : RZ ≤ RZ') :
    (R1', R2', RZ') ∈ AchievableCommon H U T := by
  rcases h with ⟨S, hval, hR1, hR2, hRe⟩
  exact ⟨S, hval, fun k => (hR1 k).trans h1, fun U1 hU1 k hk => (hR2 U1 hU1 k hk).trans h2,
    fun e => (hRe e).trans hZ⟩

/-- Upward monotonicity of `AchievableComm`. -/
lemma achievableComm_mono {R1 R2 R1' R2' : ℝ}
    (h : (R1, R2) ∈ AchievableComm H U T) (h1 : R1 ≤ R1') (h2 : R2 ≤ R2') :
    (R1', R2') ∈ AchievableComm H U T := by
  rcases h with ⟨S, Re, hval, hR1, hR2, hRe⟩
  exact ⟨S, Re, hval, fun k => (hR1 k).trans h1, fun U1 hU1 k hk => (hR2 U1 hU1 k hk).trans h2, hRe⟩

end Monotonicity

end InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacity
