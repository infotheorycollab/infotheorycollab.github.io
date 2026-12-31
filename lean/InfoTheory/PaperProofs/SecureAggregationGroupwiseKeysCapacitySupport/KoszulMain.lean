import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.KoszulScheme
import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.LinearScheme
import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.Prelim
import Mathlib.Algebra.Polynomial.Roots

/-!
# Koszul/Plücker Lemmas 3 & 4 and Theorem 3 Part 1

Formalizes:
- **Lemma 3** (`lem:r1-rank` / `lem_r1_rank`): Full Round-1 Privacy Rank of the Plücker
  generators `{v_{i,e} : i ∈ e, e ∩ C = ∅}` in `ExtPow F (d + m) (r + d)`.
- **Lemma 4** (`lem:koszul` / `lem_koszul`): Koszul Cancellation Identity
  `u(a_k) ∧ v_{i,e} = ∑_{t < T} a_k^{d + t} ω_{i,e,t}` for all `k ∉ e`.
- **Theorem 3, Part 1** (`thm:koszul-scheme` / `thm_koszul_scheme_part1`): Optimal
  deterministic exterior-algebra achievability in the low/intermediate regime `2 ≤ S ≤ K - U`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacity

/-! ### 0. Kernel-Decodability and Maximal-Coalition Key-Shift Helpers -/

section LinearHelpers

/-- For a linear scheme, decodability follows from showing that any `(w, z)` producing zero
    Round-1 messages on `A` and zero Round-2 messages on `U2` has `∑ i ∈ A, w i = 0`. -/
lemma LinearSecAgg.isDecodable_of_kernel {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {K U T : ℕ} {H : Hypergraph K} (S : LinearSecAgg F H U T)
    (hker : ∀ (A U2 : Finset (Fin K)) (hA : U ≤ A.card) (_hsub : U2 ⊆ A) (_hU2 : U ≤ U2.card)
      (w : Fin K → Fin S.L → F) (z : ∀ e : ↥H.edges, Fin (S.keyDim e) → F),
      (∀ i ∈ A, S.enc1 i (w i) (fun e => z e.1) = 0) →
      (∀ k (hk : k ∈ U2), S.enc2 A hA k (_hsub hk) (w k) (fun e => z e.1) = 0) →
      ∀ l : Fin S.L, ∑ i ∈ A, w i l = 0) :
    S.toSecAggScheme.IsDecodable := by
  apply S.isDecodable_of_decoder
  intro A U2 hA hsub hU2
  classical
  let obs (ω : S.toSecAggScheme.Omega) :=
    (S.toSecAggScheme.XSet A ω, S.toSecAggScheme.YSet A U2 hA hsub ω)
  let dec : ((∀ k : ↥A, S.toSecAggScheme.XType k.1) ×
             (∀ k : ↥U2, S.toSecAggScheme.YType A hA k.1)) →
            (Fin S.toSecAggScheme.L → S.toSecAggScheme.F) :=
    fun p => if h : ∃ ω, obs ω = p then S.toSecAggScheme.Sigma A (Classical.choose h) else 0
  refine ⟨dec, fun ω => ?_⟩
  have hex : ∃ ω', obs ω' = obs ω := ⟨ω, rfl⟩
  change (if h : ∃ ω', obs ω' = obs ω then S.toSecAggScheme.Sigma A (Classical.choose h) else 0) =
      S.toSecAggScheme.Sigma A ω
  simp only [hex, ↓reduceDIte]
  set ω' := Classical.choose hex
  have hobs : obs ω' = obs ω := Classical.choose_spec hex
  have hX : S.toSecAggScheme.XSet A ω' = S.toSecAggScheme.XSet A ω := congrArg Prod.fst hobs
  have hY : S.toSecAggScheme.YSet A U2 hA hsub ω' = S.toSecAggScheme.YSet A U2 hA hsub ω := congrArg Prod.snd hobs
  let w' : Fin K → Fin S.L → F := fun i l => ω' (Sum.inl i) l
  let w0 : Fin K → Fin S.L → F := fun i l => ω (Sum.inl i) l
  let z' : ∀ e : ↥H.edges, Fin (S.keyDim e) → F := fun e idx => ω' (Sum.inr e) idx
  let z0 : ∀ e : ↥H.edges, Fin (S.keyDim e) → F := fun e idx => ω (Sum.inr e) idx
  let dw : Fin K → Fin S.L → F := fun i l => w' i l - w0 i l
  let dz : ∀ e : ↥H.edges, Fin (S.keyDim e) → F := fun e idx => z' e idx - z0 e idx
  have hdwX : ∀ i ∈ A, S.enc1 i (dw i) (fun e => dz e.1) = 0 := by
    intro i hi
    have h1 : S.enc1 i (w' i) (fun e => z' e.1) = S.enc1 i (w0 i) (fun e => z0 e.1) := congrFun hX ⟨i, hi⟩
    have hadd := S.enc1_add i (dw i) (w0 i) (fun e => dz e.1) (fun e => z0 e.1)
    have hsumW : dw i + w0 i = w' i := by funext l; dsimp [dw]; ring
    have hsumZ : (fun e : {e : ↥H.edges // i ∈ e.1} => dz e.1) + (fun e : {e : ↥H.edges // i ∈ e.1} => z0 e.1) = (fun e : {e : ↥H.edges // i ∈ e.1} => z' e.1) := by
      funext e idx; dsimp [dz]; ring
    rw [hsumW, hsumZ, h1] at hadd
    funext idx
    have hi0 := congrFun hadd idx
    dsimp at hi0
    exact add_right_cancel (hi0.symm.trans (zero_add _).symm)
  have hdwY : ∀ k (hk : k ∈ U2), S.enc2 A hA k (hsub hk) (dw k) (fun e => dz e.1) = 0 := by
    intro k hk
    have h1 : S.enc2 A hA k (hsub hk) (w' k) (fun e => z' e.1) =
        S.enc2 A hA k (hsub hk) (w0 k) (fun e => z0 e.1) := congrFun hY ⟨k, hk⟩
    have hadd := S.enc2_add A hA k (hsub hk) (dw k) (w0 k) (fun e => dz e.1) (fun e => z0 e.1)
    have hsumW : dw k + w0 k = w' k := by funext l; dsimp [dw]; ring
    have hsumZ : (fun e : {e : ↥H.edges // k ∈ e.1} => dz e.1) + (fun e : {e : ↥H.edges // k ∈ e.1} => z0 e.1) = (fun e : {e : ↥H.edges // k ∈ e.1} => z' e.1) := by
      funext e idx; dsimp [dz]; ring
    rw [hsumW, hsumZ, h1] at hadd
    funext idx
    have hk0 := congrFun hadd idx
    dsimp at hk0
    exact add_right_cancel (hk0.symm.trans (zero_add _).symm)
  funext l
  have h0 := hker A U2 hA hsub hU2 dw dz hdwX hdwY l
  have hsub_sum : (∑ i ∈ A, w' i l) - (∑ i ∈ A, w0 i l) = 0 := by
    rw [← Finset.sum_sub_distrib]; exact h0
  exact sub_eq_zero.mp hsub_sum

/-- By Lemma 1 Part 3 (coalition chaining), a linear scheme is delayed-dropout secure for all
    `|C| ≤ T` once key-shift cancellation holds for every maximal coalition `|C| = T`. -/
lemma LinearSecAgg.isSecure_of_keyShift_max {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {K U T : ℕ} {H : Hypergraph K} (S : LinearSecAgg F H U T)
    (hTU : T < U) (hUK : U < K)
    (hshift : ∀ (A C : Finset (Fin K)) (hA : U ≤ A.card), C.card = T →
      ∀ (Δw : Fin K → Fin S.L → F),
        (∀ k ∈ C, Δw k = 0) →
        (∀ l : Fin S.L, ∑ k ∈ A \ C, Δw k l = 0) →
        ∃ (Δz : ∀ e : ↥H.edges, Fin (S.keyDim e) → F),
          (∀ e : ↥H.edges, ¬ Disjoint e.1 C → Δz e = 0) ∧
          (∀ i : Fin K, S.enc1 i (Δw i) (fun e => Δz e.1) = 0) ∧
          (∀ k (hk : k ∈ A), S.enc2 A hA k hk (Δw k) (fun e => Δz e.1) = 0)) :
    S.toSecAggScheme.IsSecure := by
  rw [S.toSecAggScheme.lem_prelim_coalition_chaining hTU hUK]
  intro U1 C hU1 hC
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
  obtain ⟨Δz, hΔzC, hΔz1, hΔz2⟩ := hshift U1 C hU1 hC Δw hΔwC hΔwSum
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
    dsimp [LinearSecAgg.toSecAggScheme]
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

end LinearHelpers

/-! ### 1. Confluent-Vandermonde Coalition Block and Lemmas 3 & 4 -/

section KoszulLemmas

variable {F : Type} [Field F]

/-- The `U × U` confluent Vandermonde submatrix on `{δ_0, ..., δ_{d-1}} ∪ {ev_c : c ∈ C}`
    for a coalition `C` of size `T = U - d`. -/
def cvCoalitionMatrix {K U d : ℕ} (a : Fin K → F) (C : Finset (Fin K)) :
    Matrix (Fin U) (Fin d ⊕ ↥C) F
  | row, Sum.inl s => if row.1 = s.1 then 1 else 0
  | row, Sum.inr c => a c.1 ^ row.1

/-- For distinct nonzero `a_k ∈ F^\times` and `|C| + d = U`, `cvCoalitionMatrix a C` is invertible
    (its `mulVec` is bijective). -/
lemma cvCoalition_bijective {K U d : ℕ} (hdU : d ≤ U)
    (a : Fin K → F) (ha_inj : Function.Injective a) (ha_nz : ∀ k, a k ≠ 0)
    (C : Finset (Fin K)) (hCd : d + C.card = U) :
    Function.Bijective (Matrix.mulVec (cvCoalitionMatrix (U := U) (d := d) a C)) := by
  have hcard : Fintype.card (Fin d ⊕ ↥C) = Fintype.card (Fin U) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, Fintype.card_fin, hCd]
  -- Prove injectivity; since domain and codomain have equal finite dimension, bijectivity follows!
  have hinj : Function.Injective (Matrix.mulVecLin (cvCoalitionMatrix (U := U) (d := d) a C)) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    -- Look at rows `d, d + 1, ..., U - 1` (size `T = C.card`): the `Fin d` columns vanish there!
    let T := C.card
    let eqC : Fin T ≃ ↥C := (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
    let aC : Fin T → F := fun j => a (eqC j).1
    let y : Fin T → F := fun j => aC j ^ d * x (Sum.inr (eqC j))
    have hV_zero : Matrix.mulVec (Matrix.vandermonde aC).transpose y = 0 := by
      funext t
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply, Pi.zero_apply]
      have hrow := congrFun hx ⟨d + t.1, by omega⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        cvCoalitionMatrix, Pi.zero_apply] at hrow
      have hleft : (∑ s : Fin d, (if d + t.1 = s.1 then (1 : F) else 0) * x (Sum.inl s)) = 0 :=
        Finset.sum_eq_zero fun s _ => by
          have hne : d + t.1 ≠ s.1 := by omega
          simp [hne]
      rw [hleft, zero_add] at hrow
      have h2 : (∑ j : Fin T, aC j ^ t.1 * y j) = ∑ c : ↥C, a c.1 ^ (d + t.1) * x (Sum.inr c) := by
        refine Fintype.sum_equiv eqC _ _ fun j => ?_
        dsimp only [y, aC]; rw [pow_add]; ring
      rw [h2]; exact hrow
    have hdet : (Matrix.vandermonde aC).transpose.det ≠ 0 := by
      rw [Matrix.det_transpose, Matrix.det_vandermonde]
      refine Finset.prod_ne_zero_iff.mpr fun j₁ _ => Finset.prod_ne_zero_iff.mpr fun j₂ hj₂ => ?_
      rw [Finset.mem_Ioi] at hj₂
      exact sub_ne_zero.mpr fun heq => ne_of_lt hj₂ (eqC.injective (Subtype.ext (ha_inj heq.symm)))
    have hy0 : y = 0 := by
      have hmul : Matrix.mulVec (Matrix.vandermonde aC).transpose⁻¹ (Matrix.mulVec (Matrix.vandermonde aC).transpose y) = y := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
      rw [hV_zero, Matrix.mulVec_zero] at hmul
      exact hmul.symm
    have hx_inr : ∀ c : ↥C, x (Sum.inr c) = 0 := by
      intro c
      have hj := congrFun hy0 (eqC.symm c)
      dsimp only [y, aC, Pi.zero_apply] at hj
      rw [eqC.apply_symm_apply] at hj
      exact (mul_eq_zero.mp hj).resolve_left (pow_ne_zero d (ha_nz c.1))
    funext idx
    cases idx with
    | inl s =>
      have hrow := congrFun hx ⟨s.1, lt_of_lt_of_le s.2 hdU⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        cvCoalitionMatrix, Pi.zero_apply] at hrow
      have hright : (∑ c : ↥C, a c.1 ^ s.1 * x (Sum.inr c)) = 0 :=
        Finset.sum_eq_zero fun c _ => by rw [hx_inr c, mul_zero]
      rw [hright, add_zero] at hrow
      rw [Finset.sum_eq_single s] at hrow
      · simpa using hrow
      · intro s' _ hne; have : s.1 ≠ s'.1 := fun h => hne (Fin.ext h).symm; simp [this]
      · intro h; exact absurd (Finset.mem_univ s) h
    | inr c => exact hx_inr c
  have hbij := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [hcard])).mp hinj
  exact ⟨hinj, hbij⟩

/-- Ambient vector `v(x) ∈ Fin (d + m) → F` having `x^{U+j}` in coordinate `d + j` and `0` on `Fin d`. -/
def koszulVVec {U d m : ℕ} (x : F) : Fin (d + m) → F :=
  fun idx => if idx.1 < d then 0 else x ^ (U + (idx.1 - d))

/-- Ambient vector `u(x) = ∑_{s<d} x^s e_s - v(x) ∈ Fin (d + m) → F`. -/
def koszulUVec {U d m : ℕ} (x : F) : Fin (d + m) → F :=
  fun idx => if idx.1 < d then x ^ idx.1 else -(x ^ (U + (idx.1 - d)))

/-- Lift `V̂_i` directly into `Fin (d + m) → F` via `finSumFinEquiv`. -/
def vHatFin {K U d m : ℕ} (a : Fin K → F) (i : Fin K)
    (η : Fin d ⊕ {k : Fin K // k ≠ i} → F) : Fin (d + m) → F :=
  fun idx => Matrix.mulVec (vHatMatrix (U := U) (d := d) (m := m) a i) η (finSumFinEquiv.symm idx)

lemma vHatFin_add {K U d m : ℕ} (a : Fin K → F) (i : Fin K) (η₁ η₂) :
    vHatFin (U := U) (d := d) (m := m) a i (η₁ + η₂) =
      vHatFin (U := U) (d := d) (m := m) a i η₁ + vHatFin (U := U) (d := d) (m := m) a i η₂ := by
  funext idx; dsimp [vHatFin]; rw [Matrix.mulVec_add]; rfl

lemma vHatFin_smul {K U d m : ℕ} (a : Fin K → F) (i : Fin K) (c : F) (η) :
    vHatFin (U := U) (d := d) (m := m) a i (c • η) =
      c • vHatFin (U := U) (d := d) (m := m) a i η := by
  funext idx; dsimp [vHatFin]; rw [Matrix.mulVec_smul]; rfl

/-- The linear map `vHatFin` as a `LinearMap`. -/
def vHatFinLin {K U d m : ℕ} (a : Fin K → F) (i : Fin K) :
    (Fin d ⊕ {k : Fin K // k ≠ i} → F) →ₗ[F] (Fin (d + m) → F) where
  toFun := vHatFin (U := U) (d := d) (m := m) a i
  map_add' := vHatFin_add a i
  map_smul' := vHatFin_smul a i

/-- Null relations `K_{i,e} ⊆ ker(CV_i)` supported on `{δ_0,...,δ_{d-1}} ∪ {ev_k : k ∉ e}`. -/
def koszulKerSub {K U d : ℕ} (a : Fin K → F) (i : Fin K) (e : Finset (Fin K)) :
    Submodule F (Fin d ⊕ {k : Fin K // k ≠ i} → F) where
  carrier := {η | Matrix.mulVec (cvMatrix (U := U) (d := d) a i) η = 0 ∧
                  ∀ k : {k : Fin K // k ≠ i}, k.1 ∈ e → η (Sum.inr k) = 0}
  add_mem' := by
    rintro η₁ η₂ ⟨h1, s1⟩ ⟨h2, s2⟩
    exact ⟨by rw [Matrix.mulVec_add, h1, h2, add_zero], fun k hk => by simp [s1 k hk, s2 k hk]⟩
  zero_mem' := ⟨Matrix.mulVec_zero _, fun _ _ => rfl⟩
  smul_mem' := by
    rintro c η ⟨h1, s1⟩
    exact ⟨by rw [Matrix.mulVec_smul, h1, smul_zero], fun k hk => by simp [s1 k hk]⟩

/-- The `(r + d)`-dimensional subspace `Ŵ_{i,e} := V̂_i(K_{i,e}) ⊆ F^{d + m}`. -/
def koszulWSub {K U d m : ℕ} (a : Fin K → F) (i : Fin K) (e : Finset (Fin K)) :
    Submodule F (Fin (d + m) → F) :=
  (koszulKerSub (U := U) (d := d) a i e).map (vHatFinLin (U := U) (d := d) (m := m) a i)

/-- For a coalition `C` (`|C| = T`, `i ∉ C`) and `j ∈ H_i = ([K] \ {i}) \ C`, the unique null
    relation `η^{(j)} ∈ ker(CV_i)` supported on `{δ_0,...,δ_{d-1}} ∪ C ∪ {j}` with coeff `1` at `j`. -/
noncomputable def coalitionRelation {K U d : ℕ} (hdU : d ≤ U)
    (a : Fin K → F) (ha_inj : Function.Injective a) (ha_nz : ∀ k, a k ≠ 0)
    (i : Fin K) (C : Finset (Fin K)) (hCd : d + C.card = U)
    (j : Fin K) :
    Fin d ⊕ {k : Fin K // k ≠ i} → F :=
  let rhs : Fin U → F := fun row => -(a j ^ row.1)
  let sol : Fin d ⊕ ↥C → F :=
    (Equiv.ofBijective _ (cvCoalition_bijective hdU a ha_inj ha_nz C hCd)).symm rhs
  fun idx => match idx with
    | Sum.inl s => sol (Sum.inl s)
    | Sum.inr k =>
      if hkC : k.1 ∈ C then sol (Sum.inr ⟨k.1, hkC⟩)
      else if k.1 = j then 1
      else 0

lemma coalitionRelation_mem_ker {K U d : ℕ} (hdU : d ≤ U)
    (a : Fin K → F) (ha_inj : Function.Injective a) (ha_nz : ∀ k, a k ≠ 0)
    (i : Fin K) (C : Finset (Fin K)) (hiC : i ∉ C) (hCd : d + C.card = U)
    (j : Fin K) (hji : j ≠ i) (hjC : j ∉ C) :
    Matrix.mulVec (cvMatrix (U := U) (d := d) a i)
      (coalitionRelation hdU a ha_inj ha_nz i C hCd j) = 0 := by
  let rhs : Fin U → F := fun row => -(a j ^ row.1)
  let eqv := Equiv.ofBijective _ (cvCoalition_bijective hdU a ha_inj ha_nz C hCd)
  let sol := eqv.symm rhs
  have hsol : Matrix.mulVec (cvCoalitionMatrix (U := U) (d := d) a C) sol = rhs :=
    eqv.apply_symm_apply rhs
  funext row
  have hrow := congrFun hsol row
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, cvMatrix, cvCoalitionMatrix,
    coalitionRelation, Pi.zero_apply] at hrow ⊢
  -- Split the `{k // k ≠ i}` sum into `C`, `{j}`, and the rest (0)
  have hsum : (∑ k : {k : Fin K // k ≠ i}, a k.1 ^ row.1 *
      (if hkC : k.1 ∈ C then sol (Sum.inr ⟨k.1, hkC⟩) else if k.1 = j then 1 else 0)) =
      (∑ c : ↥C, a c.1 ^ row.1 * sol (Sum.inr c)) + a j ^ row.1 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : {k : Fin K // k ≠ i} => k.1 ∈ C)]
    congr 1
    · refine Finset.sum_bij (fun (k : {k : Fin K // k ≠ i}) (hk : k ∈ Finset.univ.filter (fun k : {k : Fin K // k ≠ i} => k.1 ∈ C)) =>
          (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : ↥C))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Subtype.ext (congrArg (Subtype.val : ↥C → Fin K) h))
        (fun c _ => ⟨⟨c.1, fun h => hiC (h ▸ c.2)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩, rfl⟩)
        (fun k hk => by
          have hkC : k.1 ∈ C := (Finset.mem_filter.mp hk).2
          simp only [hkC, ↓reduceDIte])
    · rw [Finset.sum_eq_single ⟨j, hji⟩]
      · simp [hjC]
      · intro k hk hne
        have hkC : k.1 ∉ C := (Finset.mem_filter.mp hk).2
        have hkj : k.1 ≠ j := fun h => hne (Subtype.ext h)
        simp [hkC, hkj]
      · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨j, hji⟩ : {k : Fin K // k ≠ i}), hjC⟩) h
  rw [hsum, ← add_assoc, hrow]
  dsimp [rhs]; ring

lemma coalitionRelation_mem_koszulKer {K U d : ℕ} (hdU : d ≤ U)
    (a : Fin K → F) (ha_inj : Function.Injective a) (ha_nz : ∀ k, a k ≠ 0)
    (i : Fin K) (C : Finset (Fin K)) (hiC : i ∉ C) (hCd : d + C.card = U)
    (e : Finset (Fin K)) (heDisj : Disjoint e C)
    (j : Fin K) (hji : j ≠ i) (hjC : j ∉ C) (hje : j ∉ e) :
    coalitionRelation hdU a ha_inj ha_nz i C hCd j ∈ koszulKerSub (U := U) (d := d) a i e := by
  refine ⟨coalitionRelation_mem_ker hdU a ha_inj ha_nz i C hiC hCd j hji hjC, fun k hke => ?_⟩
  have hkC : k.1 ∉ C := Finset.disjoint_left.mp heDisj hke
  have hkj : k.1 ≠ j := fun h => hje (h ▸ hke)
  dsimp [coalitionRelation]; simp [hkC, hkj]

/-- The basis vectors `z_j := V̂_i(η^{(j)})` (`j ∈ H_i = ([K] \ {i}) \ C`) span `F^{d + m}` and
    satisfy `Ŵ_{i,e} = span {z_j : j ∈ H_i \ e}` for every `e ∋ i` disjoint from `C`. -/
lemma coalition_z_basis_and_span {K U d m : ℕ} (hUm : U + m = K - 1) (hdU : d ≤ U)
    (a : Fin K → F) (ha_inj : Function.Injective a) (ha_nz : ∀ k, a k ≠ 0)
    (i : Fin K) (C : Finset (Fin K)) (hiC : i ∉ C) (hCd : d + C.card = U) :
    let Hi := (Finset.univ.erase i) \ C
    have hHi_card : Hi.card = d + m := by
      have hCsub : C ⊆ Finset.univ.erase i := fun c hc => Finset.mem_erase.mpr ⟨fun h => hiC (h ▸ hc), Finset.mem_univ _⟩
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hCsub, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin]; omega
    let eqHi : Fin (d + m) ≃ ↥Hi := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hHi_card])).symm
    let zVec : Fin (d + m) → Fin (d + m) → F := fun idx =>
      vHatFin (U := U) (d := d) (m := m) a i (coalitionRelation hdU a ha_inj ha_nz i C hCd (eqHi idx).1)
    Submodule.span F (Set.range zVec) = ⊤ ∧
    ∀ e : Finset (Fin K), Disjoint e C →
      koszulWSub (U := U) (d := d) (m := m) a i e =
        Submodule.span F (zVec '' {idx : Fin (d + m) | (eqHi idx).1 ∉ e}) := by
  intro Hi hHi_card eqHi zVec
  -- First: any `η ∈ ker(CV_i)` is uniquely determined by its coordinates on `Hi`:
  -- `η = ∑ idx : Fin (d+m), η (Sum.inr ⟨(eqHi idx).1, _⟩) • η^{(eqHi idx)}`!
  have hker_decomp : ∀ η : Fin d ⊕ {k : Fin K // k ≠ i} → F,
      Matrix.mulVec (cvMatrix (U := U) (d := d) a i) η = 0 →
      η = ∑ idx : Fin (d + m),
        η (Sum.inr ⟨(eqHi idx).1, (Finset.mem_erase.mp (Finset.mem_sdiff.mp (eqHi idx).2).1).1⟩) •
          coalitionRelation hdU a ha_inj ha_nz i C hCd (eqHi idx).1 := by
    intro η hη
    let δ := η - ∑ idx : Fin (d + m),
      η (Sum.inr ⟨(eqHi idx).1, (Finset.mem_erase.mp (Finset.mem_sdiff.mp (eqHi idx).2).1).1⟩) •
        coalitionRelation hdU a ha_inj ha_nz i C hCd (eqHi idx).1
    have hδ_ker : Matrix.mulVec (cvMatrix (U := U) (d := d) a i) δ = 0 := by
      dsimp only [δ]; rw [Matrix.mulVec_sub, hη, zero_sub, neg_eq_zero]
      rw [Matrix.mulVec_sum]
      refine Finset.sum_eq_zero fun idx _ => ?_
      rw [Matrix.mulVec_smul, coalitionRelation_mem_ker hdU a ha_inj ha_nz i C hiC hCd (eqHi idx).1
        (Finset.mem_erase.mp (Finset.mem_sdiff.mp (eqHi idx).2).1).1 (Finset.mem_sdiff.mp (eqHi idx).2).2, smul_zero]
    have hδ_Hi : ∀ k : {k : Fin K // k ≠ i}, k.1 ∉ C → δ (Sum.inr k) = 0 := by
      intro k hkC
      have hkHi : k.1 ∈ Hi := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩, hkC⟩
      let idx0 := eqHi.symm ⟨k.1, hkHi⟩
      dsimp only [δ]; simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single idx0]
      · have h0 : (eqHi idx0).1 = k.1 := congrArg Subtype.val (eqHi.apply_symm_apply ⟨k.1, hkHi⟩)
        dsimp [coalitionRelation]; simp only [hkC, ↓reduceDIte, h0, ↓reduceIte, mul_one]
        simp [sub_self]
      · intro idx _ hne
        have h0 : (eqHi idx0).1 = k.1 := congrArg Subtype.val (eqHi.apply_symm_apply ⟨k.1, hkHi⟩)
        have hne1 : k.1 ≠ (eqHi idx).1 := fun h => hne (eqHi.injective (Subtype.ext (h0.trans h))).symm
        dsimp [coalitionRelation]; simp [hkC, hne1]
      · intro h; exact absurd (Finset.mem_univ idx0) h
    -- Now `δ` is supported on `Fin d ⊕ C` and satisfies `CV_i δ = 0`, so `cvCoalitionMatrix * δ|_{Fin d ⊕ C} = 0`!
    let δC : Fin d ⊕ ↥C → F := fun x => match x with
      | Sum.inl s => δ (Sum.inl s)
      | Sum.inr c => δ (Sum.inr ⟨c.1, fun h => hiC (h ▸ c.2)⟩)
    have hδC0 : Matrix.mulVec (cvCoalitionMatrix (U := U) (d := d) a C) δC = 0 := by
      funext row
      have hrow := congrFun hδ_ker row
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, cvMatrix, cvCoalitionMatrix,
        δC, Pi.zero_apply] at hrow ⊢
      refine Eq.trans ?_ hrow
      congr 1
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : {k : Fin K // k ≠ i} => k.1 ∈ C)]
      have hnotC : (∑ k ∈ Finset.univ.filter (fun k : {k : Fin K // k ≠ i} => k.1 ∉ C), a k.1 ^ row.1 * δ (Sum.inr k)) = 0 :=
        Finset.sum_eq_zero fun k hk => by rw [hδ_Hi k (Finset.mem_filter.mp hk).2, mul_zero]
      rw [hnotC, add_zero]
      refine (Finset.sum_bij (fun (k : {k : Fin K // k ≠ i}) (hk : k ∈ Finset.univ.filter (fun k : {k : Fin K // k ≠ i} => k.1 ∈ C)) =>
          (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : ↥C))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Subtype.ext (congrArg (Subtype.val : ↥C → Fin K) h))
        (fun c _ => ⟨⟨c.1, fun h => hiC (h ▸ c.2)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩, rfl⟩)
        (fun k hk => by
          have hsub : (⟨k.1, fun h => hiC (h ▸ (Finset.mem_filter.mp hk).2)⟩ : {k : Fin K // k ≠ i}) = k := Subtype.ext rfl
          rw [hsub])).symm
    have hδC_zero : δC = 0 :=
      (cvCoalition_bijective hdU a ha_inj ha_nz C hCd).1 (hδC0.trans (Matrix.mulVec_zero _).symm)
    have hδ_zero : δ = 0 := by
      funext x; cases x with
      | inl s => exact congrFun hδC_zero (Sum.inl s)
      | inr k =>
        by_cases hkC : k.1 ∈ C
        · exact congrFun hδC_zero (Sum.inr ⟨k.1, hkC⟩)
        · exact hδ_Hi k hkC
    exact sub_eq_zero.mp hδ_zero
  -- Now prove both conclusions!
  constructor
  · rw [eq_top_iff]
    intro v _
    -- By `lem_cv_iso`, there exists `η ∈ ker(CV_i)` with `vHatFin a i η = v`!
    have hsurj := (lem_cv_iso (U := U) (d := d) (m := m) hUm hdU a ha_inj i).2
    rcases hsurj (v ∘ finSumFinEquiv) with ⟨⟨η, hη⟩, hηv⟩
    have hv_eq : vHatFin (U := U) (d := d) (m := m) a i η = v := by
      funext idx; dsimp [vHatFin]; exact (congrFun hηv (finSumFinEquiv.symm idx)).trans (by simp)
    rw [← hv_eq, hker_decomp η hη, show vHatFin a i _ = vHatFinLin a i _ from rfl, map_sum]
    refine Submodule.sum_mem _ fun idx _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨idx, rfl⟩)
  · intro e heDisj
    apply le_antisymm
    · rintro v ⟨η, ⟨hη_ker, hη_supp⟩, rfl⟩
      rw [hker_decomp η hη_ker, map_sum]
      refine Submodule.sum_mem _ fun idx _ => ?_
      by_cases hmem : (eqHi idx).1 ∈ e
      · rw [hη_supp _ hmem, zero_smul, map_zero]; exact Submodule.zero_mem _
      · rw [map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨idx, hmem, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨idx, hnot, rfl⟩
      exact ⟨coalitionRelation hdU a ha_inj ha_nz i C hCd (eqHi idx).1,
        coalitionRelation_mem_koszulKer hdU a ha_inj ha_nz i C hiC hCd e heDisj (eqHi idx).1
          (Finset.mem_erase.mp (Finset.mem_sdiff.mp (eqHi idx).2).1).1 (Finset.mem_sdiff.mp (eqHi idx).2).2 hnot, rfl⟩

/-- Any `e ∈ ([K] choose S)` containing `i` has `finrank Ŵ_{i,e} = r + d`. -/
lemma finrank_koszulWSub {K U T S d m r : ℕ}
    (hTU : T < U) (hUK : U < K) (hS : 2 ≤ S) (hSK : S ≤ K - U)
    (hd : d = U - T) (hm : m = K - U - 1) (hr : r = K - U - S)
    (a : Fin K → F) (ha_inj : Function.Injective a) (ha_nz : ∀ k, a k ≠ 0)
    (i : Fin K) (e : Finset (Fin K)) (hie : i ∈ e) (heCard : e.card = S) :
    Module.finrank F (koszulWSub (U := U) (d := d) (m := m) a i e) = r + d := by
  -- Pick any coalition `C` of size `T` disjoint from `e` (possible since `K - S ≥ U > T`)
  have hrem : T ≤ (Finset.univ \ e).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, heCard]; omega
  rcases Finset.exists_subset_card_eq hrem with ⟨C, hCsub, hCcard⟩
  have heDisj : Disjoint e C := Finset.disjoint_left.mpr fun x hxe hxC => (Finset.mem_sdiff.mp (hCsub hxC)).2 hxe
  have hiC : i ∉ C := Finset.disjoint_left.mp heDisj hie
  have hUm : U + m = K - 1 := by omega
  have hdU : d ≤ U := by omega
  have hCd : d + C.card = U := by omega
  have hbas := coalition_z_basis_and_span hUm hdU a ha_inj ha_nz i C hiC hCd
  dsimp only at hbas
  set Hi := (Finset.univ.erase i) \ C
  have hHi_card : Hi.card = d + m := by
    have hCsub' : C ⊆ Finset.univ.erase i := fun c hc => Finset.mem_erase.mpr ⟨fun h => hiC (h ▸ hc), Finset.mem_univ _⟩
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hCsub', Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]; omega
  let eqHi : Fin (d + m) ≃ ↥Hi := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hHi_card])).symm
  let zVec : Fin (d + m) → Fin (d + m) → F := fun idx =>
    vHatFin (U := U) (d := d) (m := m) a i (coalitionRelation hdU a ha_inj ha_nz i C hCd (eqHi idx).1)
  have hspan_top : Submodule.span F (Set.range zVec) = ⊤ := hbas.1
  have hW_eq : koszulWSub (U := U) (d := d) (m := m) a i e =
      Submodule.span F (zVec '' {idx : Fin (d + m) | (eqHi idx).1 ∉ e}) := hbas.2 e heDisj
  -- `zVec` is linearly independent since `|Fin (d+m)| = finrank (Fin (d+m) → F)` and it spans `⊤`!
  have hli : LinearIndependent F zVec :=
    linearIndependent_of_top_le_span_of_card_eq_finrank (le_of_eq hspan_top.symm) (by simp)
  rw [hW_eq]
  let idxSet : Finset (Fin (d + m)) := Finset.univ.filter (fun idx => (eqHi idx).1 ∉ e)
  have himg : zVec '' {idx : Fin (d + m) | (eqHi idx).1 ∉ e} = Set.range (zVec ∘ (Subtype.val : ↥idxSet → Fin (d + m))) := by
    ext v; simp [idxSet]
  rw [himg, finrank_span_eq_card (hli.comp (Subtype.val : ↥idxSet → Fin (d + m)) Subtype.val_injective), Fintype.card_coe]
  -- Count `|idxSet| = |Hi \ e| = (d + m) - (S - 1) = r + d`!
  have he_er_sub : e.erase i ⊆ Hi := by
    intro x hx
    have h1 := Finset.mem_erase.mp hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨h1.1, Finset.mem_univ _⟩, Finset.disjoint_left.mp heDisj h1.2⟩
  have hcard_idx : idxSet.card = (Hi \ e.erase i).card := by
    refine Finset.card_bij (fun idx _ => (eqHi idx).1) ?_ ?_ ?_
    · intro idx hidx
      have hnot : (eqHi idx).1 ∉ e := (Finset.mem_filter.mp hidx).2
      exact Finset.mem_sdiff.mpr ⟨(eqHi idx).2, fun h => hnot (Finset.mem_of_mem_erase h)⟩
    · intro a _ b _ h; exact eqHi.injective (Subtype.ext h)
    · intro x hx
      have hx1 := Finset.mem_sdiff.mp hx
      have hxi : x ≠ i := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx1.1).1).1
      have hxne : x ∉ e := fun h => hx1.2 (Finset.mem_erase.mpr ⟨hxi, h⟩)
      exact ⟨eqHi.symm ⟨x, hx1.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hxne]⟩, by simp⟩
  rw [hcard_idx, Finset.card_sdiff, Finset.inter_eq_left.mpr he_er_sub, hHi_card,
      Finset.card_erase_of_mem hie, heCard]
  omega

/-- Pick a canonical `(r + d)`-tuple basis of `Ŵ_{i,e}` and form its Plücker generator
    `v_{i,e} ∈ ExtPow F (d + m) (r + d)`. -/
noncomputable def pluckerBasis {K U T S d m r : ℕ}
    (hTU : T < U) (hUK : U < K) (hS : 2 ≤ S) (hSK : S ≤ K - U)
    (hd : d = U - T) (hm : m = K - U - 1) (hr : r = K - U - S)
    (a : Fin K → F) (ha_inj : Function.Injective a) (ha_nz : ∀ k, a k ≠ 0)
    (i : Fin K) (e : Finset (Fin K)) (hie : i ∈ e) (heCard : e.card = S) :
    Module.Basis (Fin (r + d)) F (koszulWSub (U := U) (d := d) (m := m) a i e) :=
  (Module.finBasis F (koszulWSub (U := U) (d := d) (m := m) a i e)).reindex
    (finCongr (finrank_koszulWSub hTU hUK hS hSK hd hm hr a ha_inj ha_nz i e hie heCard))

/-- The Plücker generator `v_{i,e} ∈ ExtPow F (d + m) (r + d)` of `Ŵ_{i,e}`. -/
noncomputable def pluckerVec {K U T S d m r : ℕ}
    (hTU : T < U) (hUK : U < K) (hS : 2 ≤ S) (hSK : S ≤ K - U)
    (hd : d = U - T) (hm : m = K - U - 1) (hr : r = K - U - S)
    (a : Fin K → F) (ha_inj : Function.Injective a) (ha_nz : ∀ k, a k ≠ 0)
    (i : Fin K) (e : Finset (Fin K)) (hie : i ∈ e) (heCard : e.card = S) :
    ExtPow F (d + m) (r + d) :=
  wedgeFin (fun t => (pluckerBasis hTU hUK hS hSK hd hm hr a ha_inj ha_nz i e hie heCard t).1)

/-- **Lemma 3 (`lem:r1-rank`)**: Full Round-1 Privacy Rank.
    For every user `i` and size-`T` coalition `C ⊆ [K] \ {i}`, the `a` Plücker vectors
    `{v_{i,e} : |e| = S, i ∈ e, Disjoint e C}` form a basis of `ExtPow F (d + m) (r + d)`
    (linearly independent and spanning `⊤`). -/
theorem lem_r1_rank {K U T S d m r : ℕ}
    (hTU : T < U) (hUK : U < K) (hS : 2 ≤ S) (hSK : S ≤ K - U)
    (hd : d = U - T) (hm : m = K - U - 1) (hr : r = K - U - S)
    (a : Fin K → F) (ha_inj : Function.Injective a) (ha_nz : ∀ k, a k ≠ 0)
    (i : Fin K) (C : Finset (Fin K)) (hC : C.card = T) (hiC : i ∉ C) :
    let Eic := (Finset.univ.powersetCard S).filter (fun e => i ∈ e ∧ Disjoint e C)
    let v : ↥Eic → ExtPow F (d + m) (r + d) := fun e =>
      pluckerVec hTU hUK hS hSK hd hm hr a ha_inj ha_nz i e.1
        (Finset.mem_filter.mp e.2).2.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp e.2).1).2
    LinearIndependent F v ∧ Submodule.span F (Set.range v) = ⊤ := by
  intro Eic v
  have hUm : U + m = K - 1 := by omega
  have hdU : d ≤ U := by omega
  have hCd : d + C.card = U := by omega
  have hbas := coalition_z_basis_and_span hUm hdU a ha_inj ha_nz i C hiC hCd
  dsimp only at hbas
  set Hi := (Finset.univ.erase i) \ C
  have hHi_card : Hi.card = d + m := by
    have hCsub' : C ⊆ Finset.univ.erase i := fun c hc => Finset.mem_erase.mpr ⟨fun h => hiC (h ▸ hc), Finset.mem_univ _⟩
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hCsub', Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]; omega
  let eqHi : Fin (d + m) ≃ ↥Hi := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hHi_card])).symm
  let zVec : Fin (d + m) → Fin (d + m) → F := fun idx =>
    vHatFin (U := U) (d := d) (m := m) a i (coalitionRelation hdU a ha_inj ha_nz i C hCd (eqHi idx).1)
  have hspan_z : Submodule.span F (Set.range zVec) = ⊤ := hbas.1
  have hli_z : LinearIndependent F zVec :=
    linearIndependent_of_top_le_span_of_card_eq_finrank (le_of_eq hspan_z.symm) (by simp)
  -- For every `(r + d)`-subset `J ⊆ Fin (d + m)`, let `e(J) := insert i ((Finset.univ \ J).image (fun idx => (eqHi idx).1))`!
  -- Then `e(J) ∈ Eic`, and `v ⟨e(J), _⟩` is a nonzero scalar multiple of `wedgeSubset zVec J`!
  have hspan_top : Submodule.span F (Set.range v) = ⊤ := by
    apply le_antisymm le_top
    rw [← wedgeSubset_span_eq_top (k := r + d) zVec hspan_z]
    rw [Submodule.span_le]
    rintro _ ⟨J, rfl⟩
    let eJ : Finset (Fin K) := insert i ((Finset.univ \ J.1).image (fun idx => (eqHi idx).1))
    have hi_not_img : i ∉ (Finset.univ \ J.1).image (fun idx => (eqHi idx).1) := by
      simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and, not_exists, not_and]
      intro idx _ h; exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp (eqHi idx).2).1).1 h
    have heJ_card : eJ.card = S := by
      rw [Finset.card_insert_of_notMem hi_not_img,
          Finset.card_image_of_injective _ (fun a b h => eqHi.injective (Subtype.ext h)),
          Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, J.2]
      omega
    have heJ_disj : Disjoint eJ C := by
      rw [Finset.disjoint_insert_left]
      refine ⟨hiC, Finset.disjoint_left.mpr fun x hx => ?_⟩
      rcases Finset.mem_image.mp hx with ⟨idx, _, rfl⟩
      exact (Finset.mem_sdiff.mp (eqHi idx).2).2
    have heJ_mem : eJ ∈ Eic :=
      Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, heJ_card⟩,
        Finset.mem_insert_self _ _, heJ_disj⟩
    -- Compare the two bases of `Ŵ_{i, eJ}`: `pluckerBasis` vs `zVec ∘ J.orderEmbOfFin`!
    have hW_eq : koszulWSub (U := U) (d := d) (m := m) a i eJ =
        Submodule.span F (zVec '' {idx : Fin (d + m) | (eqHi idx).1 ∉ eJ}) := hbas.2 eJ heJ_disj
    have hset_eq : {idx : Fin (d + m) | (eqHi idx).1 ∉ eJ} = (J.1 : Set (Fin (d + m))) := by
      ext idx
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, eJ, Finset.mem_insert, Finset.mem_image,
        Finset.mem_sdiff, Finset.mem_univ, true_and, not_or, not_exists, not_and]
      constructor
      · rintro ⟨_, h2⟩; by_contra hnot; exact h2 idx hnot rfl
      · intro hJ
        refine ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp (eqHi idx).2).1).1, fun idx' hnot heq => ?_⟩
        exact hnot ((eqHi.injective (Subtype.ext heq)) ▸ hJ)
    let emb : Fin (r + d) ↪o Fin (d + m) := J.1.orderEmbOfFin J.2
    let b1 := pluckerBasis hTU hUK hS hSK hd hm hr a ha_inj ha_nz i eJ (Finset.mem_insert_self _ _) heJ_card
    have hz_mem : ∀ t : Fin (r + d), zVec (emb t) ∈ koszulWSub (U := U) (d := d) (m := m) a i eJ := by
      intro t; rw [hW_eq, hset_eq]
      exact Submodule.subset_span ⟨emb t, Finset.orderEmbOfFin_mem J.1 J.2 t, rfl⟩
    let b2_fun : Fin (r + d) → koszulWSub (U := U) (d := d) (m := m) a i eJ := fun t => ⟨zVec (emb t), hz_mem t⟩
    have hb2_li : LinearIndependent F b2_fun := by
      have hcomp := hli_z.comp emb emb.injective
      exact LinearIndependent.of_comp (koszulWSub (U := U) (d := d) (m := m) a i eJ).subtype hcomp
    have : Nonempty (Fin (r + d)) := ⟨⟨0, by omega⟩⟩
    let b2 : Module.Basis (Fin (r + d)) F (koszulWSub (U := U) (d := d) (m := m) a i eJ) :=
      basisOfLinearIndependentOfCardEqFinrank hb2_li (by
        rw [Fintype.card_fin, finrank_koszulWSub hTU hUK hS hSK hd hm hr a ha_inj ha_nz i eJ (Finset.mem_insert_self _ _) heJ_card])
    -- Change of basis matrix `A` from `b1` to `b2`: `b2 t = ∑ s, A t s • b1 s`, with `A.det ≠ 0`!
    let A : Matrix (Fin (r + d)) (Fin (r + d)) F := fun t s => b1.repr (b2 t) s
    have hA_eq : ∀ t : Fin (r + d), zVec (emb t) = fun x => ∑ s : Fin (r + d), A t s * (b1 s).1 x := by
      intro t
      have hrep := (b1.sum_repr (b2 t)).symm
      have hval := congrArg Subtype.val hrep
      rw [Submodule.coe_sum] at hval
      funext x
      have hx := congrFun hval x
      have hb2t : (b2 t).1 = zVec (emb t) := by
        dsimp [b2]; rw [coe_basisOfLinearIndependentOfCardEqFinrank]
      rw [hb2t, Finset.sum_apply] at hx
      rw [hx]
      refine Finset.sum_congr rfl fun s _ => by rw [SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
    have hdet_ne : A.det ≠ 0 := by
      let B : Matrix (Fin (r + d)) (Fin (r + d)) F := fun s t => b2.repr (b1 s) t
      have hAB : A * B = 1 := by
        ext t₁ t₂
        change (∑ s : Fin (r + d), b1.repr (b2 t₁) s * b2.repr (b1 s) t₂) = if t₁ = t₂ then 1 else 0
        have h1 : b2.repr (b2 t₁) t₂ = ∑ s : Fin (r + d), b1.repr (b2 t₁) s * b2.repr (b1 s) t₂ := by
          conv_lhs => rw [← b1.sum_repr (b2 t₁)]
          rw [map_sum, Finset.sum_apply']
          refine Finset.sum_congr rfl fun s _ => by rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
        rw [← h1, b2.repr_self]
        by_cases h : t₁ = t₂ <;> simp [h]
      intro h0
      have h1 := congrArg Matrix.det hAB
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
      exact zero_ne_one h1
    have hchg := wedgeFin_change_of_basis (v := fun s => (b1 s).1) (w := fun t => zVec (emb t)) A hA_eq
    -- `wedgeSubset zVec J = A.det • v ⟨eJ, heJ_mem⟩`, so `wedgeSubset zVec J ∈ span (range v)`!
    have hv_eq : wedgeFin (fun s => (b1 s).1) = v ⟨eJ, heJ_mem⟩ := rfl
    have hws_eq : wedgeSubset zVec J = A.det • v ⟨eJ, heJ_mem⟩ := by
      rw [← hv_eq]; exact hchg
    rw [hws_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨eJ, heJ_mem⟩, rfl⟩)
  -- Linear independence follows from `|Eic| = C(d+m, r+d) = finrank (ExtPow F (d+m) (r+d))`!
  have hEic_card : Eic.card = Nat.choose (d + m) (r + d) := by
    have h1 : Eic.card = (Hi.powersetCard (S - 1)).card := by
      refine Finset.card_bij (fun e _ => e.erase i) ?_ ?_ ?_
      · intro e he
        have h := Finset.mem_filter.mp he
        have hcard := (Finset.mem_powersetCard.mp h.1).2
        refine Finset.mem_powersetCard.mpr ⟨fun x hx => ?_, by rw [Finset.card_erase_of_mem h.2.1, hcard]⟩
        have hxe := Finset.mem_erase.mp hx
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hxe.1, Finset.mem_univ _⟩, Finset.disjoint_left.mp h.2.2 hxe.2⟩
      · intro e1 he1 e2 he2 h
        have h1 := (Finset.mem_filter.mp he1).2.1
        have h2 := (Finset.mem_filter.mp he2).2.1
        rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, h]
      · intro s hs
        have h := Finset.mem_powersetCard.mp hs
        have his : i ∉ s := fun hi => (Finset.mem_erase.mp (Finset.mem_sdiff.mp (h.1 hi)).1).1 rfl
        have hdisj : Disjoint (insert i s) C := by
          rw [Finset.disjoint_insert_left]
          exact ⟨hiC, Finset.disjoint_left.mpr fun x hx => (Finset.mem_sdiff.mp (h.1 hx)).2⟩
        refine ⟨insert i s, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
          rw [Finset.card_insert_of_notMem his, h.2]; omega⟩, Finset.mem_insert_self _ _, hdisj⟩,
          Finset.erase_insert his⟩
    rw [h1, Finset.card_powersetCard, hHi_card, ← Nat.choose_symm (show S - 1 ≤ d + m by omega)]
    congr 1; omega
  have hfinrank : Module.finrank F (ExtPow F (d + m) (r + d)) = Nat.choose (d + m) (r + d) := by
    rw [Module.finrank_pi, Fintype.card_subtype]
    have hfilt : (Finset.univ.filter (fun I : Finset (Fin (d + m)) => I.card = r + d)) =
        (Finset.univ : Finset (Fin (d + m))).powersetCard (r + d) := by
      ext I; simp
    rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  exact ⟨linearIndependent_of_top_le_span_of_card_eq_finrank (le_of_eq hspan_top.symm)
    (by rw [Fintype.card_coe, hEic_card, hfinrank]), hspan_top⟩

/-- **Lemma 4 (`lem:koszul`)**: Koszul Cancellation Identity.
    For every `i ∈ [K]` and `e ∈ ([K] choose S)` with `i ∈ e`, there exist `T` vectors
    `ω_{i,e,0}, ..., ω_{i,e,T-1} ∈ ExtPow F (d + m) (r + d + 1)` (independent of `k`) such that
    for every `k ∉ e`, `u(a_k) ∧ v_{i,e} = ∑_{t < T} a_k^{d + t} • ω_{i,e,t}`. -/
theorem lem_koszul {K U T S d m r : ℕ}
    (hTU : T < U) (hUK : U < K) (hS : 2 ≤ S) (hSK : S ≤ K - U)
    (hd : d = U - T) (hm : m = K - U - 1) (hr : r = K - U - S)
    (a : Fin K → F) (ha_inj : Function.Injective a) (ha_nz : ∀ k, a k ≠ 0)
    (i : Fin K) (e : Finset (Fin K)) (hie : i ∈ e) (heCard : e.card = S) :
    ∃ ω : Fin T → ExtPow F (d + m) (r + d + 1),
      ∀ k : Fin K, k ∉ e →
        wedgeVec (koszulUVec (U := U) (d := d) (m := m) (a k))
          (pluckerVec hTU hUK hS hSK hd hm hr a ha_inj ha_nz i e hie heCard) =
        ∑ t : Fin T, (a k ^ (d + t.1)) • ω t := by
  -- Pick any `U`-element subset `O0 ⊆ [K] \ e` (possible since `|[K] \ e| = K - S ≥ U`)
  have hOcard : U ≤ (Finset.univ \ e).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, heCard]; omega
  rcases Finset.exists_subset_card_eq hOcard with ⟨O0, hO0sub, hO0card⟩
  let eqO : Fin U ≃ ↥O0 := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hO0card])).symm
  let aO : Fin U → F := fun j => a (eqO j).1
  -- The `U × U` Vandermonde transpose `(aO j ^ row)` is invertible!
  have hdet : (Matrix.vandermonde aO).transpose.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun j₁ _ => Finset.prod_ne_zero_iff.mpr fun j₂ hj₂ => ?_
    rw [Finset.mem_Ioi] at hj₂
    exact sub_ne_zero.mpr fun heq => ne_of_lt hj₂ (eqO.injective (Subtype.ext (ha_inj heq.symm)))
  let Vinv := (Matrix.vandermonde aO).transpose⁻¹
  -- For each `t : Fin T`, let `ν t : Fin U → F := Vinv *ᵥ Pi.single ⟨d + t.1, _⟩ 1`
  -- so `∑ j : Fin U, aO j ^ row.1 * ν t j = if row.1 = d + t.1 then 1 else 0`!
  let ν : Fin T → Fin U → F := fun t => Matrix.mulVec Vinv (Pi.single ⟨d + t.1, by omega⟩ (1 : F))
  have hν_eq : ∀ (t : Fin T) (row : Fin U),
      ∑ j : Fin U, aO j ^ row.1 * ν t j = if row.1 = d + t.1 then 1 else 0 := by
    intro t row
    have hmul : Matrix.mulVec (Matrix.vandermonde aO).transpose (ν t) = Pi.single ⟨d + t.1, by omega⟩ (1 : F) := by
      dsimp only [ν, Vinv]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
    have hrow := congrFun hmul row
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Pi.single_apply] at hrow
    rw [hrow]
    by_cases h : row.1 = d + t.1
    · have : row = ⟨d + t.1, by omega⟩ := Fin.ext h; simp [this]
    · have : row ≠ ⟨d + t.1, by omega⟩ := fun h' => h (congrArg Fin.val h'); simp [h, this]
  -- Define `c_t := ∑ j : Fin U, ν t j • v(aO j) ∈ F^{d + m}` and `ω t := -(wedgeVec (c_t) (pluckerVec ...))`!
  let cVec : Fin T → Fin (d + m) → F := fun t =>
    ∑ j : Fin U, ν t j • koszulVVec (U := U) (d := d) (m := m) (aO j)
  let vPl := pluckerVec hTU hUK hS hSK hd hm hr a ha_inj ha_nz i e hie heCard
  refine ⟨fun t => -(wedgeVec (cVec t) vPl), fun k hk => ?_⟩
  have hki : k ≠ i := fun h => hk (h ▸ hie)
  -- Construct `η_k ∈ koszulKerSub a i e` such that `vHatFin a i η_k = u(a_k) + ∑ t, a_k^{d+t} • cVec t`!
  let η : Fin d ⊕ {j : Fin K // j ≠ i} → F := fun idx => match idx with
    | Sum.inl s => a k ^ s.1
    | Sum.inr j =>
      (if j.1 = k then (-1 : F) else 0) +
      if hj : j.1 ∈ O0 then ∑ t : Fin T, a k ^ (d + t.1) * ν t (eqO.symm ⟨j.1, hj⟩) else 0
  have hη_mem : η ∈ koszulKerSub (U := U) (d := d) a i e := by
    refine ⟨?_, ?_⟩
    · funext row
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, cvMatrix, Pi.zero_apply]
      -- Split `Sum.inr` into the `-1` at `k` and the `O0` sum!
      have h_inr : (∑ j : {j : Fin K // j ≠ i}, a j.1 ^ row.1 * η (Sum.inr j)) =
          -(a k ^ row.1) + ∑ t : Fin T, a k ^ (d + t.1) * (∑ u : Fin U, aO u ^ row.1 * ν t u) := by
        dsimp only [η]
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_eq_single ⟨k, hki⟩]
          · simp
          · intro j _ hne; have : j.1 ≠ k := fun h => hne (Subtype.ext h); simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (fun j : {j : Fin K // j ≠ i} => j.1 ∈ O0)))]
          · have hbij : (∑ j ∈ Finset.univ.filter (fun j : {j : Fin K // j ≠ i} => j.1 ∈ O0),
                a j.1 ^ row.1 * (if hj : j.1 ∈ O0 then ∑ t : Fin T, a k ^ (d + t.1) * ν t (eqO.symm ⟨j.1, hj⟩) else 0)) =
                ∑ u : Fin U, aO u ^ row.1 * (∑ t : Fin T, a k ^ (d + t.1) * ν t u) := by
              refine Finset.sum_bij (fun j hj => eqO.symm ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun j₁ hj₁ j₂ hj₂ h => Subtype.ext (congrArg (Subtype.val : ↥O0 → Fin K) (eqO.symm.injective h))) ?_ ?_
              · intro u _
                have hui : (eqO u).1 ≠ i := fun h => (Finset.mem_sdiff.mp (hO0sub (eqO u).2)).2 (h ▸ hie)
                exact ⟨⟨(eqO u).1, hui⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eqO u).2⟩, by simp⟩
              · intro j hj
                have hjO : j.1 ∈ O0 := (Finset.mem_filter.mp hj).2
                simp only [hjO, ↓reduceDIte, aO, eqO.apply_symm_apply]
            rw [hbij]
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => by ring
          · intro j _ hnot
            have hjO : j.1 ∉ O0 := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            simp [hjO]
      rw [h_inr]
      simp_rw [hν_eq]
      by_cases hlt : row.1 < d
      · have hL : (∑ s : Fin d, (if row.1 = s.1 then (1 : F) else 0) * η (Sum.inl s)) = a k ^ row.1 := by
          rw [Finset.sum_eq_single ⟨row.1, hlt⟩]
          · simp [η]
          · intro s _ hne; have : row.1 ≠ s.1 := fun h => hne (Fin.ext h.symm); simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hR : (∑ t : Fin T, a k ^ (d + t.1) * (if row.1 = d + t.1 then (1 : F) else 0)) = 0 :=
          Finset.sum_eq_zero fun t _ => by
            have hne : row.1 ≠ d + t.1 := by omega
            simp only [hne, ↓reduceIte, mul_zero]
        rw [hL, hR]; ring
      · have hL : (∑ s : Fin d, (if row.1 = s.1 then (1 : F) else 0) * η (Sum.inl s)) = 0 :=
          Finset.sum_eq_zero fun s _ => by
            have hne : row.1 ≠ s.1 := by omega
            simp only [hne, ↓reduceIte, zero_mul]
        have hR : (∑ t : Fin T, a k ^ (d + t.1) * (if row.1 = d + t.1 then (1 : F) else 0)) = a k ^ row.1 := by
          rw [Finset.sum_eq_single ⟨row.1 - d, by omega⟩]
          · have hsub : d + (row.1 - d) = row.1 := by omega
            simp [hsub]
          · intro t _ hne; have : row.1 ≠ d + t.1 := fun h => hne (Fin.ext (by dsimp; omega)); simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hL, hR]; ring
    · intro j hje
      have hjk : j.1 ≠ k := fun h => hk (h ▸ hje)
      have hjO : j.1 ∉ O0 := fun h => (Finset.mem_sdiff.mp (hO0sub h)).2 hje
      dsimp [η]; simp [hjk, hjO]
  -- Evaluate `vHatFin a i η` = `u(a_k) + ∑ t, a_k^{d+t} • cVec t`!
  have hvHat_eq : vHatFin (U := U) (d := d) (m := m) a i η =
      koszulUVec (U := U) (d := d) (m := m) (a k) + ∑ t : Fin T, (a k ^ (d + t.1)) • cVec t := by
    funext idx
    dsimp [vHatFin, Matrix.mulVec, dotProduct]
    rw [Fintype.sum_sum_type]
    by_cases hlt : idx.1 < d
    · have hsymm : finSumFinEquiv.symm idx = Sum.inl ⟨idx.1, hlt⟩ := by
        apply finSumFinEquiv.injective; rw [finSumFinEquiv.apply_symm_apply]; ext; simp [finSumFinEquiv]
      rw [hsymm]
      simp only [vHatMatrix, zero_mul, Finset.sum_const_zero, add_zero, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, koszulUVec, hlt, cVec, koszulVVec]
      rw [Finset.sum_eq_single ⟨idx.1, hlt⟩]
      · simp [η]
      · intro s _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hge : d ≤ idx.1 := Nat.le_of_not_lt hlt
      have hsymm : finSumFinEquiv.symm idx = Sum.inr ⟨idx.1 - d, by omega⟩ := by
        apply finSumFinEquiv.injective; rw [finSumFinEquiv.apply_symm_apply]; ext; simp [finSumFinEquiv]; omega
      rw [hsymm]
      simp only [vHatMatrix, zero_mul, Finset.sum_const_zero, zero_add, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, koszulUVec, hlt, cVec, koszulVVec]
      dsimp only [η]
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single ⟨k, hki⟩]
        · simp
        · intro j _ hne; have : j.1 ≠ k := fun h => hne (Subtype.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (fun j : {j : Fin K // j ≠ i} => j.1 ∈ O0)))]
        · have hbij : (∑ j ∈ Finset.univ.filter (fun j : {j : Fin K // j ≠ i} => j.1 ∈ O0),
              a j.1 ^ (U + (idx.1 - d)) * (if hj : j.1 ∈ O0 then ∑ t : Fin T, a k ^ (d + t.1) * ν t (eqO.symm ⟨j.1, hj⟩) else 0)) =
              ∑ u : Fin U, aO u ^ (U + (idx.1 - d)) * (∑ t : Fin T, a k ^ (d + t.1) * ν t u) := by
            refine Finset.sum_bij (fun j hj => eqO.symm ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun j₁ hj₁ j₂ hj₂ h => Subtype.ext (congrArg (Subtype.val : ↥O0 → Fin K) (eqO.symm.injective h))) ?_ ?_
            · intro u _
              have hui : (eqO u).1 ≠ i := fun h => (Finset.mem_sdiff.mp (hO0sub (eqO u).2)).2 (h ▸ hie)
              exact ⟨⟨(eqO u).1, hui⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eqO u).2⟩, by simp⟩
            · intro j hj
              have hjO : j.1 ∈ O0 := (Finset.mem_filter.mp hj).2
              simp only [hjO, ↓reduceDIte, aO, eqO.apply_symm_apply]
          rw [hbij]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => by simp; ring
        · intro j _ hnot
          have hjO : j.1 ∉ O0 := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          simp [hjO]
  -- Since `u(a_k) + ∑ t, a_k^{d+t} • cVec t ∈ Ŵ_{i,e} = span (pluckerBasis)`, wedging with `vPl` gives `0`!
  have hmemW : koszulUVec (U := U) (d := d) (m := m) (a k) + ∑ t : Fin T, (a k ^ (d + t.1)) • cVec t ∈
      Submodule.span F (Set.range (fun t => (pluckerBasis hTU hUK hS hSK hd hm hr a ha_inj ha_nz i e hie heCard t).1)) := by
    have hmem' : koszulUVec (U := U) (d := d) (m := m) (a k) + ∑ t : Fin T, (a k ^ (d + t.1)) • cVec t ∈
        koszulWSub (U := U) (d := d) (m := m) a i e :=
      ⟨η, hη_mem, hvHat_eq⟩
    let b := pluckerBasis hTU hUK hS hSK hd hm hr a ha_inj ha_nz i e hie heCard
    have hrep := b.sum_repr ⟨_, hmem'⟩
    have hval := congrArg Subtype.val hrep
    dsimp only at hval
    rw [← hval, Submodule.coe_sum]
    refine Submodule.sum_mem _ fun t _ => ?_
    rw [SetLike.val_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
  have hzero := wedgeVec_mem_span_wedgeFin_eq_zero _ hmemW
  rw [wedgeVec_add_left] at hzero
  have hsum_eq : (∑ t : Fin T, (a k ^ (d + t.1)) • cVec t) =
      fun j => ∑ t : Fin T, ((a k ^ (d + t.1)) • cVec t) j := by
    funext j; simp [Finset.sum_apply]
  rw [hsum_eq, wedgeVec_sum_left] at hzero
  have hzero' : wedgeVec (koszulUVec (U := U) (d := d) (m := m) (a k)) vPl +
      ∑ t : Fin T, (a k ^ (d + t.1)) • wedgeVec (cVec t) vPl = 0 := by
    dsimp only [vPl, pluckerVec]
    simpa only [wedgeVec_smul_left] using hzero
  have hneg : wedgeVec (koszulUVec (U := U) (d := d) (m := m) (a k)) vPl =
      -(∑ t : Fin T, (a k ^ (d + t.1)) • wedgeVec (cVec t) vPl) := eq_neg_of_add_eq_zero_left hzero'
  rw [hneg, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t _ => by rw [smul_neg]

end KoszulLemmas

/-! ### 2. Theorem 3, Part 1: Deterministic Koszul/Plücker Exterior-Algebra Scheme -/

section KoszulSchemePart1

/-- Auxiliary: polynomial of degree `< n` vanishing on `n` distinct points is `0`. -/
lemma poly_eq_zero_of_eval_eq_zero_on_finset {F : Type} [Field F]
    (P : Polynomial F) {n : ℕ} (S : Finset F) (hcard : n ≤ S.card)
    (hdeg : ∀ k, n ≤ k → P.coeff k = 0) (hroot : ∀ x ∈ S, P.eval x = 0) :
    P = 0 := by
  by_contra hne
  have hlt : P.natDegree < S.card := by
    have hle : P.natDegree < n := by
      by_contra hge; push Not at hge
      exact Polynomial.leadingCoeff_ne_zero.mpr hne (hdeg P.natDegree hge)
    omega
  have hsub : S.val ⊆ P.roots := by
    intro x hx
    exact (Polynomial.mem_roots hne).mpr (hroot x hx)
  have hle_roots : S.card ≤ P.roots.card := by
    have hleM : S.val ≤ P.roots := (Multiset.le_iff_subset S.nodup).mpr hsub
    exact Multiset.card_le_card hleM
  have hroots_le : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
  omega

/-- Auxiliary: `(∑ j ∈ s, P j).coeff k = ∑ j ∈ s, (P j).coeff k`. -/
lemma poly_sum_coeff {F : Type} [Field F] {ι : Type*} (s : Finset ι) (P : ι → Polynomial F) (k : ℕ) :
    (∑ j ∈ s, P j).coeff k = ∑ j ∈ s, (P j).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

/-- Auxiliary: for a finite field `F` with `K < |F|`, there exists an injective map
    `a : Fin K → F` with `∀ k, a k ≠ 0`. -/
lemma exists_distinct_nonzero {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {K : ℕ} (hq : K < Fintype.card F) :
    ∃ a : Fin K → F, Function.Injective a ∧ ∀ k, a k ≠ 0 := by
  let nz : Finset F := Finset.univ.erase 0
  have hcard : K ≤ nz.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
  rcases Finset.exists_subset_card_eq hcard with ⟨S, hSsub, hScard⟩
  let eqS : Fin K ≃ ↥S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hScard])).symm
  refine ⟨fun k => (eqS k).1, fun k₁ k₂ h => eqS.injective (Subtype.ext h), fun k => ?_⟩
  exact (Finset.mem_erase.mp (hSsub (eqS k).2)).1

set_option maxHeartbeats 1600000 in
/-- **Theorem 3, Part 1 (`thm:koszul-scheme`)**: Low- and intermediate-group regime (`2 ≤ S ≤ K - U`).
    Over every finite field `F` with `|F| > K` and `char(F) > min(U - T - 1, S - 1)`,
    there exists an explicit deterministic exterior-algebra scheme of blocklength `L = d (a - b)`
    achieving `(R_1, R_2, R_Z) = (a / (a - b), 1 / (U - T), S / (a - b))` and total source key rate
    `C(K, S) * S / (a - b)`. -/
theorem thm_koszul_scheme_part1 {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {K U T S : ℕ} (hTU : T < U) (hUK : U < K) (hS : 2 ≤ S) (hSK : S ≤ K - U)
    (hq : K < Fintype.card F)
    (hchar : min (U - T - 1) (S - 1) < ringChar F) :
    let H := Hypergraph.completeUniform K S (by omega)
    let a := Nat.choose (K - T - 1) (S - 1)
    let b := Nat.choose (K - U - 1) (S - 1)
    ∃ sch : SecAggScheme H U T,
      sch.F = F ∧
      sch.L = (U - T) * (a - b) ∧
      sch.AchievesCommonRates
        ((a : ℝ) / ((a - b : ℕ) : ℝ))
        ((1 : ℝ) / ((U - T : ℕ) : ℝ))
        ((S : ℝ) / ((a - b : ℕ) : ℝ)) := by
  intro H a b
  classical
  let d := U - T
  let m := K - U - 1
  let r := K - U - S
  have hd_eq : d = U - T := rfl
  have hm_eq : m = K - U - 1 := rfl
  have hr_eq : r = K - U - S := rfl
  have hdm : d + m = K - T - 1 := by omega
  have hrd : r + d = K - T - S := by omega
  have hcard_a : Nat.choose (d + m) (r + d) = a := by
    dsimp only [a]; rw [hdm, ← Nat.choose_symm (show r + d ≤ K - T - 1 by omega)]
    congr 1; omega
  have hcard_b : Nat.choose m r = b := by
    dsimp only [b]; rw [← Nat.choose_symm (show r ≤ m by omega)]
    congr 1; omega
  -- Pick distinct nonzero evaluation points `aPt : Fin K → F`
  obtain ⟨aPt, ha_inj, ha_nz⟩ := exists_distinct_nonzero (F := F) hq
  -- Exterior power index sets `ExtIdx` (size `a`) and `MsgIdx` (size `a - b`)
  let ExtIdx := {J : Finset (Fin (d + m)) // J.card = r + d}
  let topD : Finset (Fin (d + m)) := Finset.univ.filter (fun idx => idx.1 < d)
  let MsgIdx := {J : ExtIdx // ¬ topD ⊆ J.1}
  have hExt_card : Fintype.card ExtIdx = a := by
    rw [Fintype.card_subtype]
    have hfilt : (Finset.univ.filter (fun J : Finset (Fin (d + m)) => J.card = r + d)) =
        (Finset.univ : Finset (Fin (d + m))).powersetCard (r + d) := by ext J; simp
    rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, hcard_a]
  have htd : topD.card = d := by
    have htop_img : topD = Finset.univ.image (fun s : Fin d => (⟨s.1, by omega⟩ : Fin (d + m))) := by
      ext x; simp only [topD, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun h => ⟨⟨x.1, h⟩, rfl⟩, by rintro ⟨s, rfl⟩; exact s.2⟩
    have hinj : Function.Injective (fun s : Fin d => (⟨s.1, by omega⟩ : Fin (d + m))) :=
      fun s₁ s₂ h => Fin.ext (congrArg (Fin.val : Fin (d + m) → ℕ) h)
    rw [htop_img, Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ, Fintype.card_fin]
  have hNonMsg_card : Fintype.card {J : ExtIdx // topD ⊆ J.1} = b := by
    -- Bijection with `{M : Finset (Fin m) // M.card = r}`!
    let shiftM : Finset (Fin m) → Finset (Fin (d + m)) := fun M =>
      topD ∪ M.image (fun j => ⟨d + j.1, by omega⟩)
    let eqv : {M : Finset (Fin m) // M.card = r} ≃ {J : ExtIdx // topD ⊆ J.1} :=
      { toFun := fun M =>
          have hdisj : Disjoint topD (M.1.image (fun j : Fin m => (⟨d + j.1, by omega⟩ : Fin (d + m)))) := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            have hlt : x.1 < d := (Finset.mem_filter.mp hx1).2
            rcases Finset.mem_image.mp hx2 with ⟨j, _, rfl⟩
            dsimp at hlt; omega
          have hcard : (shiftM M.1).card = r + d := by
            rw [Finset.card_union_of_disjoint hdisj,
                Finset.card_image_of_injective _ (fun j₁ j₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)),
                M.2, htd]
            omega
          ⟨⟨shiftM M.1, hcard⟩, Finset.subset_union_left⟩
        invFun := fun J =>
          let M := Finset.univ.filter (fun j : Fin m => (⟨d + j.1, by omega⟩ : Fin (d + m)) ∈ J.1.1)
          have hMcard : M.card = r := by
            have hbij : M.card = (J.1.1 \ topD).card := by
              refine Finset.card_bij (fun j _ => (⟨d + j.1, by omega⟩ : Fin (d + m))) ?_ ?_ ?_
              · intro j hj
                exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hj).2,
                  fun h => by have := (Finset.mem_filter.mp h).2; dsimp at this; omega⟩
              · intro j₁ _ j₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
              · intro x hx
                have h1 := Finset.mem_sdiff.mp hx
                have hge : d ≤ x.1 := by by_contra hlt; exact h1.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
                refine ⟨⟨x.1 - d, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
                · convert h1.1 using 1; ext; dsimp; omega
                · ext; dsimp; omega
            rw [hbij, Finset.card_sdiff, Finset.inter_eq_left.mpr J.2, J.1.2, htd]; omega
          ⟨M, hMcard⟩
        left_inv := fun M => by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, shiftM, topD, Finset.mem_union, Finset.mem_image]
          constructor
          · rintro (h1 | ⟨j', hj', heq⟩)
            · exfalso; omega
            · have : j' = j := Fin.ext (by have := congrArg (Fin.val : Fin (d + m) → ℕ) heq; dsimp at this; omega)
              exact this ▸ hj'
          · intro hj; exact Or.inr ⟨j, hj, rfl⟩
        right_inv := fun J => by
          apply Subtype.ext; apply Subtype.ext; ext x
          simp only [shiftM, topD, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (hx | ⟨j, hj, rfl⟩)
            · exact J.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
            · exact hj
          · intro hx
            by_cases hlt : x.1 < d
            · exact Or.inl hlt
            · refine Or.inr ⟨⟨x.1 - d, by omega⟩, ?_, ?_⟩
              · convert hx using 1; ext; dsimp; omega
              · ext; dsimp; omega }
    rw [← Fintype.card_congr eqv, Fintype.card_subtype]
    have hfilt : (Finset.univ.filter (fun M : Finset (Fin m) => M.card = r)) =
        (Finset.univ : Finset (Fin m)).powersetCard r := by ext M; simp
    rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, hcard_b]
  have hMsg_card : Fintype.card MsgIdx = a - b := by
    have hcompl := Fintype.card_subtype_compl (fun J : ExtIdx => topD ⊆ J.1)
    rw [hExt_card, hNonMsg_card] at hcompl; exact hcompl
  have hb_lt_a : b < a := by
    -- Exhibit one element of `MsgIdx`: omit `0 : Fin (d + m)` and pick `r + d` elements from `Fin (d + m) \ {0}`
    have hne : Nonempty MsgIdx := by
      have hrem : r + d ≤ (Finset.univ.erase (⟨0, by omega⟩ : Fin (d + m))).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
      rcases Finset.exists_subset_card_eq hrem with ⟨J0, hJ0sub, hJ0card⟩
      refine ⟨⟨⟨J0, hJ0card⟩, fun hsub => ?_⟩⟩
      have h0 : (⟨0, by omega⟩ : Fin (d + m)) ∈ J0 :=
        hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, show (0 : ℕ) < d by omega⟩)
      exact (Finset.mem_erase.mp (hJ0sub h0)).1 rfl
    have hpos : 0 < Fintype.card MsgIdx := Fintype.card_pos_iff.mpr hne
    omega
  have hLpos : 0 < d * (a - b) := Nat.mul_pos (by omega) (by omega)
  -- Equivalences for `L`, `X`, `Y`, `Z`
  let eqMsg : Fin (a - b) ≃ MsgIdx := (Fintype.equivFinOfCardEq hMsg_card).symm
  let eqExt : Fin a ≃ ExtIdx := (Fintype.equivFinOfCardEq hExt_card).symm
  let eqL : Fin (d * (a - b)) ≃ Fin d × MsgIdx := finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) eqMsg)
  let eqX : Fin (d * a) ≃ Fin d × ExtIdx := finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) eqExt)
  let eqK : ∀ e : ↥H.edges, Fin (S * d) ≃ ↥e.1 × Fin d := fun e =>
    have heCard : e.1.card = S := (Finset.mem_powersetCard.mp e.2).2
    finProdFinEquiv.symm.trans
      (Equiv.prodCongr (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, heCard])).symm (Equiv.refl _))
  -- Plücker generators `vPl i e` and Koszul cancellation vectors `ωPl i e`
  let vPl : ∀ (i : Fin K) (e : {e : ↥H.edges // i ∈ e.1}), ExtPow F (d + m) (r + d) := fun i e =>
    pluckerVec hTU hUK hS hSK hd_eq hm_eq hr_eq aPt ha_inj ha_nz i e.1.1 e.2 (Finset.mem_powersetCard.mp e.1.2).2
  let ωPl : ∀ (i : Fin K) (e : {e : ↥H.edges // i ∈ e.1}), Fin T → ExtPow F (d + m) (r + d + 1) := fun i e =>
    Classical.choose (lem_koszul hTU hUK hS hSK hd_eq hm_eq hr_eq aPt ha_inj ha_nz i e.1.1 e.2 (Finset.mem_powersetCard.mp e.1.2).2)
  have hωPl : ∀ (i : Fin K) (e : {e : ↥H.edges // i ∈ e.1}) (k : Fin K), k ∉ e.1.1 →
      wedgeVec (koszulUVec (U := U) (d := d) (m := m) (aPt k)) (vPl i e) =
        ∑ t : Fin T, (aPt k ^ (d + t.1)) • ωPl i e t := fun i e =>
    Classical.choose_spec (lem_koszul hTU hUK hS hSK hd_eq hm_eq hr_eq aPt ha_inj ha_nz i e.1.1 e.2 (Finset.mem_powersetCard.mp e.1.2).2)
  -- Helper: embed message `w : Fin (d * (a - b)) → F` into `Fin d → ExtPow F (d + m) (r + d)`
  let toWExt : (Fin (d * (a - b)) → F) → Fin d → ExtPow F (d + m) (r + d) := fun w c J =>
    if hJ : ¬ topD ⊆ J.1 then w (eqL.symm (c, ⟨J, hJ⟩)) else 0
  -- Helper: extract `z_e^{(i, c)}` from a user's key vector
  let getZ : ∀ {k : Fin K} (z : ∀ e : {e : ↥H.edges // k ∈ e.1}, Fin (S * d) → F)
      (e : {e : ↥H.edges // k ∈ e.1}) (i : Fin K) (hi : i ∈ e.1.1) (c : Fin d), F :=
    fun z e i hi c => z e ((eqK e.1).symm (⟨i, hi⟩, c))
  -- Define the `LinearSecAgg` scheme!
  let schLin : LinearSecAgg F H U T :=
    { L := d * (a - b)
      hL := hLpos
      keyDim := fun _ => S * d
      xDim := fun _ => d * a
      yDim := fun _ _ _ => a - b
      enc1 := fun i w z idx =>
        let (c, J) := eqX idx
        toWExt w c J + ∑ e : {e : ↥H.edges // i ∈ e.1}, getZ z e i e.2 c * vPl i e J
      enc2 := fun A _ k _ w z idx =>
        let J := (eqMsg idx).1
        ∑ c : Fin d,
          iotaBasis (⟨c.1, by omega⟩ : Fin (d + m))
            (wedgeVec (koszulUVec (U := U) (d := d) (m := m) (aPt k)) (toWExt w c) +
             ∑ t : Fin T, (aPt k ^ (d + t.1)) •
               (∑ e : {e : ↥H.edges // k ∈ e.1}, getZ z e k e.2 c • ωPl k e t) -
             ∑ i ∈ A.erase k, ∑ e : {e : ↥H.edges // k ∈ e.1},
               if hi : i ∈ e.1.1 then
                 getZ z e i hi c •
                   (wedgeVec (koszulUVec (U := U) (d := d) (m := m) (aPt k)) (vPl i ⟨e.1, hi⟩) -
                    ∑ t : Fin T, (aPt k ^ (d + t.1)) • ωPl i ⟨e.1, hi⟩ t)
               else 0) J
      enc1_add := fun i w₁ w₂ z₁ z₂ => by
        funext idx; dsimp only [Pi.add_apply, toWExt, getZ]
        have hZ : (∑ e : {e : ↥H.edges // i ∈ e.1}, (z₁ e ((eqK e.1).symm (⟨i, e.2⟩, (eqX idx).1)) + z₂ e ((eqK e.1).symm (⟨i, e.2⟩, (eqX idx).1))) * vPl i e (eqX idx).2) =
            (∑ e : {e : ↥H.edges // i ∈ e.1}, z₁ e ((eqK e.1).symm (⟨i, e.2⟩, (eqX idx).1)) * vPl i e (eqX idx).2) +
            (∑ e : {e : ↥H.edges // i ∈ e.1}, z₂ e ((eqK e.1).symm (⟨i, e.2⟩, (eqX idx).1)) * vPl i e (eqX idx).2) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ => by ring
        rw [hZ]; split_ifs <;> ring
      enc2_add := fun A hA k hk w₁ w₂ z₁ z₂ => by
        funext idx; dsimp only [Pi.add_apply]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hWadd : toWExt (w₁ + w₂) c = toWExt w₁ c + toWExt w₂ c := by
          funext J; dsimp [toWExt]; split_ifs <;> simp
        have hNadd : (∑ t : Fin T, (aPt k ^ (d + t.1)) •
              (∑ e : {e : ↥H.edges // k ∈ e.1}, getZ (z₁ + z₂) e k e.2 c • ωPl k e t)) =
            (∑ t : Fin T, (aPt k ^ (d + t.1)) •
              (∑ e : {e : ↥H.edges // k ∈ e.1}, getZ z₁ e k e.2 c • ωPl k e t)) +
            (∑ t : Fin T, (aPt k ^ (d + t.1)) •
              (∑ e : {e : ↥H.edges // k ∈ e.1}, getZ z₂ e k e.2 c • ωPl k e t)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [← smul_add, ← Finset.sum_add_distrib]
          congr 1; refine Finset.sum_congr rfl fun e _ => by dsimp [getZ]; rw [← add_smul]
        have hCadd : (∑ i ∈ A.erase k, ∑ e : {e : ↥H.edges // k ∈ e.1},
              if hi : i ∈ e.1.1 then
                getZ (z₁ + z₂) e i hi c •
                  (wedgeVec (koszulUVec (U := U) (d := d) (m := m) (aPt k)) (vPl i ⟨e.1, hi⟩) -
                   ∑ t : Fin T, (aPt k ^ (d + t.1)) • ωPl i ⟨e.1, hi⟩ t)
              else 0) =
            (∑ i ∈ A.erase k, ∑ e : {e : ↥H.edges // k ∈ e.1},
              if hi : i ∈ e.1.1 then
                getZ z₁ e i hi c •
                  (wedgeVec (koszulUVec (U := U) (d := d) (m := m) (aPt k)) (vPl i ⟨e.1, hi⟩) -
                   ∑ t : Fin T, (aPt k ^ (d + t.1)) • ωPl i ⟨e.1, hi⟩ t)
              else 0) +
            (∑ i ∈ A.erase k, ∑ e : {e : ↥H.edges // k ∈ e.1},
              if hi : i ∈ e.1.1 then
                getZ z₂ e i hi c •
                  (wedgeVec (koszulUVec (U := U) (d := d) (m := m) (aPt k)) (vPl i ⟨e.1, hi⟩) -
                   ∑ t : Fin T, (aPt k ^ (d + t.1)) • ωPl i ⟨e.1, hi⟩ t)
              else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ => ?_
          split_ifs with hi
          · dsimp [getZ]; rw [← add_smul]
          · simp
        rw [hWadd, wedgeVec_add_right, hNadd, hCadd]
        have hreord : ∀ (a₁ a₂ b₁ b₂ c₁ c₂ : ExtPow F (d + m) (r + d + 1)),
            (a₁ + a₂) + (b₁ + b₂) - (c₁ + c₂) = (a₁ + b₁ - c₁) + (a₂ + b₂ - c₂) :=
          fun _ _ _ _ _ _ => by abel
        rw [hreord, iotaBasis_add]; rfl }
  -- Key algebraic identity for any `(w, z)`, any `A`, any `k ∈ A`, and any `J ∈ MsgIdx`:
  -- `Y_{k, J}^A + ∑_{i ∈ A \ {k}} ∑_c iota_c (u(a_k) ∧ X_i^{(c)}) J`
  -- `= ∑_c iota_c (u(a_k) ∧ Σ_A^{(c)} + ∑_t a_k^{d+t} • ∑_{i ∈ A} N_i^{(c, t)}) J`!
  have hServerId : ∀ (A : Finset (Fin K)) (hA : U ≤ A.card) (k : Fin K) (hk : k ∈ A)
      (w : Fin K → Fin (d * (a - b)) → F) (z : ∀ e : ↥H.edges, Fin (S * d) → F)
      (J : MsgIdx),
      let Xext : Fin K → Fin d → ExtPow F (d + m) (r + d) := fun i c =>
        toWExt (w i) c + ∑ e : {e : ↥H.edges // i ∈ e.1}, getZ (fun e => z e.1) e i e.2 c • vPl i e
      let Next : Fin K → Fin d → Fin T → ExtPow F (d + m) (r + d + 1) := fun i c t =>
        ∑ e : {e : ↥H.edges // i ∈ e.1}, getZ (fun e => z e.1) e i e.2 c • ωPl i e t
      let SigExt : Fin d → ExtPow F (d + m) (r + d) := fun c => ∑ i ∈ A, toWExt (w i) c
      schLin.enc2 A hA k hk (w k) (fun e => z e.1) (eqMsg.symm J) +
        ∑ i ∈ A.erase k, ∑ c : Fin d,
          iotaBasis (⟨c.1, by omega⟩ : Fin (d + m))
            (wedgeVec (koszulUVec (U := U) (d := d) (m := m) (aPt k)) (Xext i c)) J.1 =
      ∑ c : Fin d,
        iotaBasis (⟨c.1, by omega⟩ : Fin (d + m))
          (wedgeVec (koszulUVec (U := U) (d := d) (m := m) (aPt k)) (SigExt c) +
           ∑ t : Fin T, (aPt k ^ (d + t.1)) • (∑ i ∈ A, Next i c t)) J.1 := by
    intro A hA k hk w z J Xext Next SigExt
    dsimp only [schLin]
    rw [eqMsg.apply_symm_apply, Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    -- For each `i ∈ A \ {k}`, expand `u(a_k) ∧ Xext i c` via `lem_koszul`:
    have hXexp : ∀ i ∈ A.erase k,
        wedgeVec (koszulUVec (U := U) (d := d) (m := m) (aPt k)) (Xext i c) -
        (∑ e : {e : ↥H.edges // k ∈ e.1},
          if hi : i ∈ e.1.1 then
            getZ (fun e => z e.1) e i hi c •
              (wedgeVec (koszulUVec (U := U) (d := d) (m := m) (aPt k)) (vPl i ⟨e.1, hi⟩) -
               ∑ t : Fin T, (aPt k ^ (d + t.1)) • ωPl i ⟨e.1, hi⟩ t)
          else 0) =
        wedgeVec (koszulUVec (U := U) (d := d) (m := m) (aPt k)) (toWExt (w i) c) +
        ∑ t : Fin T, (aPt k ^ (d + t.1)) • Next i c t := by
      intro i hi
      dsimp only [Xext, Next]
      rw [wedgeVec_add_right]
      -- Expand `wedgeVec u (∑ e, z_e • vPl i e)`
      have hWsum : ∀ {ι : Type} (s : Finset ι) (f : ι → ExtPow F (d + m) (r + d)),
          wedgeVec (koszulUVec (U := U) (d := d) (m := m) (aPt k)) (∑ x ∈ s, f x) =
            ∑ x ∈ s, wedgeVec (koszulUVec (U := U) (d := d) (m := m) (aPt k)) (f x) := by
        intro ι s f; induction s using Finset.induction_on with
        | empty => simp [wedgeVec_zero_right]
        | @insert x s hx ih => rw [Finset.sum_insert hx, wedgeVec_add_right, ih, Finset.sum_insert hx]
      rw [hWsum]
      simp_rw [wedgeVec_smul_right]
      -- Rewrite `∑ t, a_k^{d+t} • ∑ e, z_e • ωPl i e t` as `∑ e, z_e • ∑ t, a_k^{d+t} • ωPl i e t`
      have hNswap : (∑ t : Fin T, (aPt k ^ (d + t.1)) •
            ∑ e : {e : ↥H.edges // i ∈ e.1}, getZ (fun e => z e.1) e i e.2 c • ωPl i e t) =
          ∑ e : {e : ↥H.edges // i ∈ e.1}, getZ (fun e => z e.1) e i e.2 c •
            (∑ t : Fin T, (aPt k ^ (d + t.1)) • ωPl i e t) := by
        simp_rw [Finset.smul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun t _ => smul_comm _ _ _
      rw [hNswap]
      -- Match the subtracted sum over `{e // k ∈ e.1}` with the `k ∈ e.1` subset of `{e // i ∈ e.1}`!
      have hSubEq : (∑ e : {e : ↥H.edges // k ∈ e.1},
            if hi : i ∈ e.1.1 then
              getZ (fun e => z e.1) e i hi c •
                (wedgeVec (koszulUVec (U := U) (d := d) (m := m) (aPt k)) (vPl i ⟨e.1, hi⟩) -
                 ∑ t : Fin T, (aPt k ^ (d + t.1)) • ωPl i ⟨e.1, hi⟩ t)
            else 0) =
          ∑ e : {e : ↥H.edges // i ∈ e.1},
            getZ (fun e => z e.1) e i e.2 c •
              (wedgeVec (koszulUVec (U := U) (d := d) (m := m) (aPt k)) (vPl i e) -
               ∑ t : Fin T, (aPt k ^ (d + t.1)) • ωPl i e t) := by
        -- On `{e // i ∈ e.1}`, terms with `k ∉ e.1` vanish by `hωPl i e k`!
        have hfilt1 : (∑ e : {e : ↥H.edges // i ∈ e.1},
            getZ (fun e => z e.1) e i e.2 c •
              (wedgeVec (koszulUVec (U := U) (d := d) (m := m) (aPt k)) (vPl i e) -
               ∑ t : Fin T, (aPt k ^ (d + t.1)) • ωPl i e t)) =
            ∑ e ∈ (Finset.univ : Finset {e : ↥H.edges // i ∈ e.1}).filter (fun e => k ∈ e.1.1),
              getZ (fun e => z e.1) e i e.2 c •
                (wedgeVec (koszulUVec (U := U) (d := d) (m := m) (aPt k)) (vPl i e) -
                 ∑ t : Fin T, (aPt k ^ (d + t.1)) • ωPl i e t) := by
          rw [← Finset.sum_subset (Finset.filter_subset (fun e : {e : ↥H.edges // i ∈ e.1} => k ∈ e.1.1) Finset.univ)]
          intro e _ hnot
          have hkNot : k ∉ e.1.1 := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          rw [hωPl i e k hkNot, sub_self, smul_zero]
        rw [hfilt1, ← Finset.sum_subset (Finset.filter_subset (fun e : {e : ↥H.edges // k ∈ e.1} => i ∈ e.1.1) Finset.univ)]
        · refine Finset.sum_bij (fun e he => (⟨e.1, (Finset.mem_filter.mp he).2⟩ : {e : ↥H.edges // i ∈ e.1}))
            (fun e _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩)
            (fun _ _ _ _ h => Subtype.ext (congrArg (Subtype.val : {e : ↥H.edges // i ∈ e.1} → ↥H.edges) h))
            (fun e he => ⟨⟨e.1, (Finset.mem_filter.mp he).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩, rfl⟩)
            (fun e he => by
              have hi' : i ∈ e.1.1 := (Finset.mem_filter.mp he).2
              simp only [hi', ↓reduceDIte]; rfl)
        · intro e _ hnot
          have hi' : i ∉ e.1.1 := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          simp [hi']
      rw [hSubEq]
      simp_rw [smul_sub, Finset.sum_sub_distrib]
      abel
    -- Now combine `iotaBasis` across `k` and `A.erase k`!
    have hIotaSum : ∀ {ι : Type} (s : Finset ι) (f : ι → ExtPow F (d + m) (r + d + 1)),
        (∑ x ∈ s, iotaBasis (⟨c.1, by omega⟩ : Fin (d + m)) (f x) J.1) =
          iotaBasis (⟨c.1, by omega⟩ : Fin (d + m)) (∑ x ∈ s, f x) J.1 := by
      intro ι s f; induction s using Finset.induction_on with
      | empty => simp [iotaBasis]
      | @insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, iotaBasis_add, Pi.add_apply, ih]
    rw [hIotaSum, ← Pi.add_apply, ← iotaBasis_add]
    congr 1
    -- Combine `k` and `A.erase k` inside the argument of `iotaBasis`!
    have hSumEr : (∑ i ∈ A.erase k, wedgeVec (koszulUVec (U := U) (d := d) (m := m) (aPt k)) (Xext i c)) -
        (∑ i ∈ A.erase k, ∑ e : {e : ↥H.edges // k ∈ e.1},
          if hi : i ∈ e.1.1 then
            getZ (fun e => z e.1) e i hi c •
              (wedgeVec (koszulUVec (U := U) (d := d) (m := m) (aPt k)) (vPl i ⟨e.1, hi⟩) -
               ∑ t : Fin T, (aPt k ^ (d + t.1)) • ωPl i ⟨e.1, hi⟩ t)
          else 0) =
        ∑ i ∈ A.erase k,
          (wedgeVec (koszulUVec (U := U) (d := d) (m := m) (aPt k)) (toWExt (w i) c) +
           ∑ t : Fin T, (aPt k ^ (d + t.1)) • Next i c t) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl hXexp
    have hWsumA : wedgeVec (koszulUVec (U := U) (d := d) (m := m) (aPt k)) (SigExt c) =
        ∑ i ∈ A, wedgeVec (koszulUVec (U := U) (d := d) (m := m) (aPt k)) (toWExt (w i) c) := by
      have hgen : ∀ (s : Finset (Fin K)),
          wedgeVec (koszulUVec (U := U) (d := d) (m := m) (aPt k)) (∑ i ∈ s, toWExt (w i) c) =
            ∑ i ∈ s, wedgeVec (koszulUVec (U := U) (d := d) (m := m) (aPt k)) (toWExt (w i) c) := by
        intro s; induction s using Finset.induction_on with
        | empty => simp [wedgeVec_zero_right]
        | @insert x s hx ih => rw [Finset.sum_insert hx, wedgeVec_add_right, ih, Finset.sum_insert hx]
      exact hgen A
    rw [hWsumA, ← Finset.add_sum_erase A _ hk]
    have hNsumA : (∑ t : Fin T, (aPt k ^ (d + t.1)) • ∑ i ∈ A, Next i c t) =
        (∑ t : Fin T, (aPt k ^ (d + t.1)) • Next k c t) +
        ∑ i ∈ A.erase k, ∑ t : Fin T, (aPt k ^ (d + t.1)) • Next i c t := by
      simp_rw [Finset.smul_sum]
      rw [Finset.sum_comm, ← Finset.add_sum_erase A (fun i => ∑ t : Fin T, (aPt k ^ (d + t.1)) • Next i c t) hk]
    rw [hNsumA]
    rw [Finset.sum_add_distrib] at hSumEr
    have hStep : ∀ (p q r0 s : ExtPow F (d + m) (r + d + 1)),
        (p + q - r0) + s = p + q + (s - r0) := fun _ _ _ _ => by abel
    rw [hStep, hSumEr]
    dsimp only [Next]
    abel
  -- Helper: split `u(x) = ∑_{s < d} x^s e_s - v(x)` inside `iota_c (u(x) ∧ α) J`
  have hUVsplit : ∀ (x : F) (α : Fin d → ExtPow F (d + m) (r + d)) (J : ExtIdx),
      (∑ c : Fin d, iotaBasis (⟨c.1, by omega⟩ : Fin (d + m))
        (wedgeVec (koszulUVec (U := U) (d := d) (m := m) x) (α c)) J) =
      (∑ s : Fin d, x ^ s.1 * ∑ c : Fin d,
        iotaBasis (⟨c.1, by omega⟩ : Fin (d + m)) (wedgeBasis (⟨s.1, by omega⟩ : Fin (d + m)) (α c)) J) -
      (∑ c : Fin d, iotaBasis (⟨c.1, by omega⟩ : Fin (d + m))
        (wedgeVec (koszulVVec (U := U) (d := d) (m := m) x) (α c)) J) := by
    intro x α J
    have hu_eq : koszulUVec (U := U) (d := d) (m := m) x =
        (fun idx => ∑ s : Fin d, x ^ s.1 * stdVec (F := F) (⟨s.1, by omega⟩ : Fin (d + m)) idx) -
        koszulVVec (U := U) (d := d) (m := m) x := by
      funext idx
      dsimp [koszulUVec, koszulVVec, stdVec]
      by_cases hlt : idx.1 < d
      · simp only [hlt, ↓reduceIte, sub_zero]
        rw [Finset.sum_eq_single ⟨idx.1, hlt⟩]
        · simp [Pi.single_eq_same]
        · intro s _ hne
          have : (⟨s.1, by omega⟩ : Fin (d + m)) ≠ idx := fun h => hne (Fin.ext (congrArg (Fin.val : Fin (d + m) → ℕ) h))
          simp [Pi.single_eq_of_ne (Ne.symm this)]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hlt, ↓reduceIte]
        have h0 : (∑ s : Fin d, x ^ s.1 * Pi.single (M := fun _ => F) (⟨s.1, by omega⟩ : Fin (d + m)) (1 : F) idx) = 0 :=
          Finset.sum_eq_zero fun s _ => by
            have hne : idx ≠ (⟨s.1, by omega⟩ : Fin (d + m)) := fun h => hlt (by rw [h]; exact s.2)
            rw [Pi.single_eq_of_ne hne, mul_zero]
        rw [h0, zero_sub]
    have hstep : ∀ c : Fin d,
        iotaBasis (⟨c.1, by omega⟩ : Fin (d + m)) (wedgeVec (koszulUVec (U := U) (d := d) (m := m) x) (α c)) J =
        (∑ s : Fin d, x ^ s.1 * iotaBasis (⟨c.1, by omega⟩ : Fin (d + m)) (wedgeBasis (⟨s.1, by omega⟩ : Fin (d + m)) (α c)) J) -
        iotaBasis (⟨c.1, by omega⟩ : Fin (d + m)) (wedgeVec (koszulVVec (U := U) (d := d) (m := m) x) (α c)) J := by
      intro c
      rw [hu_eq, sub_eq_add_neg, wedgeVec_add_left]
      have hneg : wedgeVec (-koszulVVec (U := U) (d := d) (m := m) x) (α c) =
          -(wedgeVec (koszulVVec (U := U) (d := d) (m := m) x) (α c)) := by
        rw [← neg_one_smul F, wedgeVec_smul_left, neg_one_smul]
      rw [hneg, iotaBasis_add, Pi.add_apply]
      have hiota_neg : iotaBasis (⟨c.1, by omega⟩ : Fin (d + m)) (-(wedgeVec (koszulVVec (U := U) (d := d) (m := m) x) (α c))) J =
          -(iotaBasis (⟨c.1, by omega⟩ : Fin (d + m)) (wedgeVec (koszulVVec (U := U) (d := d) (m := m) x) (α c)) J) := by
        rw [← neg_one_smul F, iotaBasis_smul, Pi.smul_apply, neg_one_smul]
      rw [hiota_neg, ← sub_eq_add_neg]
      congr 1
      have hsumL := wedgeVec_sum_left Finset.univ (fun s : Fin d => x ^ s.1 • stdVec (F := F) (⟨s.1, by omega⟩ : Fin (d + m))) (α c)
      have hfun_eq : (fun idx => ∑ s : Fin d, x ^ s.1 * stdVec (F := F) (⟨s.1, by omega⟩ : Fin (d + m)) idx) =
          (fun idx => ∑ s : Fin d, (x ^ s.1 • stdVec (F := F) (⟨s.1, by omega⟩ : Fin (d + m))) idx) := rfl
      rw [hfun_eq, hsumL]
      have hIotaSum : ∀ {ι : Type} (s : Finset ι) (f : ι → ExtPow F (d + m) (r + d + 1)),
          iotaBasis (⟨c.1, by omega⟩ : Fin (d + m)) (∑ y ∈ s, f y) J =
            ∑ y ∈ s, iotaBasis (⟨c.1, by omega⟩ : Fin (d + m)) (f y) J := by
        intro ι s f; induction s using Finset.induction_on with
        | empty => simp [iotaBasis]
        | @insert y s hy ih => rw [Finset.sum_insert hy, iotaBasis_add, Pi.add_apply, ih, Finset.sum_insert hy]
      rw [hIotaSum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [wedgeVec_smul_left, wedgeVec_stdVec, iotaBasis_smul, Pi.smul_apply, smul_eq_mul]
    simp_rw [hstep, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => by rw [Finset.mul_sum]
  -- 1. Decodability via `isDecodable_of_kernel`!
  have hdec : schLin.toSecAggScheme.IsDecodable := by
    apply schLin.isDecodable_of_kernel
    intro A U2 hA hsub hU2 w z hX0 hY0
    let SigExt : Fin d → ExtPow F (d + m) (r + d) := fun c => ∑ i ∈ A, toWExt (w i) c
    let Next : Fin K → Fin d → Fin T → ExtPow F (d + m) (r + d + 1) := fun i c t =>
      ∑ e : {e : ↥H.edges // i ∈ e.1}, getZ (fun e => z e.1) e i e.2 c • ωPl i e t
    -- Show `SigExt c J = 0` for all `c : Fin d` and `J : ExtIdx` by downward induction on `ℓ = |(J ∩ topD)|`!
    have hXext0 : ∀ i ∈ A, ∀ c : Fin d,
        toWExt (w i) c + ∑ e : {e : ↥H.edges // i ∈ e.1}, getZ (fun e => z e.1) e i e.2 c • vPl i e = 0 := by
      intro i hi c; funext J
      have h0 := congrFun (hX0 i hi) (eqX.symm (c, J))
      dsimp only [schLin, Pi.zero_apply] at h0
      rw [eqX.apply_symm_apply] at h0
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h0
    have hSig_top : ∀ (k : ℕ), ∀ (J : ExtIdx), d - k ≤ (J.1 ∩ topD).card → ∀ c : Fin d, SigExt c J = 0 := by
      intro k
      induction k with
      | zero =>
        intro J hcard c
        have hsubD : topD ⊆ J.1 := by
          have heq : J.1 ∩ topD = topD := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
          exact Finset.inter_eq_right.mp heq
        dsimp only [SigExt]
        rw [Finset.sum_apply]
        exact Finset.sum_eq_zero fun i _ => by dsimp [toWExt]; simp [hsubD]
      | succ k ih =>
        intro J hcard c
        by_cases hgt : d - k ≤ (J.1 ∩ topD).card
        · exact ih J hgt c
        · -- Here `(J.1 ∩ topD).card = d - (k + 1) =: ℓ < d`!
          set ℓ := (J.1 ∩ topD).card
          have hℓ_lt : ℓ < d := by omega
          have hℓ_eq : ℓ = d - (k + 1) := by omega
          -- Let `M0 := J.1 \ topD` (indices `≥ d`, size `r + d - ℓ ≤ m`)
          set M0 := J.1 \ topD
          have hM0_card : M0.card = r + d - ℓ := by
            have h1 : M0.card + (J.1 ∩ topD).card = J.1.card := by
              dsimp only [M0]
              rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2),
                  Finset.sdiff_union_inter]
            have := J.2; omega
          have hM0_le_m : r + d - ℓ ≤ m := by
            have hsubM : M0 ⊆ Finset.univ \ topD := fun x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩
            have hcard_all : (Finset.univ \ topD).card = m := by
              rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, htd]; omega
            have := Finset.card_le_card hsubM
            omega
          -- Build the `M0`-slice `sliceM : Fin d → ExtPow F d ℓ` of `SigExt`!
          let liftD : Finset (Fin d) → Finset (Fin (d + m)) := fun I => I.image (fun s => ⟨s.1, by omega⟩)
          have hliftD_disj : ∀ I : Finset (Fin d), Disjoint (liftD I) M0 := by
            intro I; rw [Finset.disjoint_left]; intro x hx1 hx2
            rcases Finset.mem_image.mp hx1 with ⟨s, _, rfl⟩
            exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩)
          have hliftD_card : ∀ I : Finset (Fin d), (liftD I).card = I.card := fun I =>
            Finset.card_image_of_injective _ (fun s₁ s₂ h => Fin.ext (congrArg (Fin.val : Fin (d + m) → ℕ) h))
          let mkExt : {I : Finset (Fin d) // I.card = ℓ} → ExtIdx := fun I =>
            ⟨liftD I.1 ∪ M0, by rw [Finset.card_union_of_disjoint (hliftD_disj I.1), hliftD_card, I.2, hM0_card]; omega⟩
          let sliceM : Fin d → ExtPow F d ℓ := fun c' I => SigExt c' (mkExt I)
          -- Show `eulerPackMap F d ℓ sliceM = 0`!
          have heuler0 : eulerPackMap F d ℓ sliceM = 0 := by
            funext s I
            -- For `J_I := mkExt I`, `J_I ∈ MsgIdx` (since `|(J_I ∩ topD)| = ℓ < d`)
            have hJI_not : ¬ topD ⊆ (mkExt I).1 := by
              intro hsubD
              have hle : topD.card ≤ (liftD I.1).card := by
                refine Finset.card_le_card fun x hx => ?_
                rcases Finset.mem_union.mp (hsubD hx) with h1 | h2
                · exact h1
                · exact absurd hx (Finset.mem_sdiff.mp h2).2
              rw [htd, hliftD_card, I.2] at hle; omega
            let JI : MsgIdx := ⟨mkExt I, hJI_not⟩
            -- Build the degree `< U = d + T` polynomial `Q_I(X)`!
            let coefD : Fin d → F := fun s' =>
              ∑ c' : Fin d, iotaBasis (⟨c'.1, by omega⟩ : Fin (d + m))
                (wedgeBasis (⟨s'.1, by omega⟩ : Fin (d + m)) (SigExt c')) JI.1
            let coefT : Fin T → F := fun t =>
              ∑ c' : Fin d, iotaBasis (⟨c'.1, by omega⟩ : Fin (d + m)) (∑ i ∈ A, Next i c' t) JI.1
            let Q : Polynomial F :=
              (∑ s' : Fin d, Polynomial.monomial s'.1 (coefD s')) +
              (∑ t : Fin T, Polynomial.monomial (d + t.1) (coefT t))
            -- Show `Q.eval (aPt k') = 0` for every `k' ∈ U2`!
            have hQ_root : ∀ x ∈ U2.image aPt, Q.eval x = 0 := by
              intro x hx
              rcases Finset.mem_image.mp hx with ⟨k', hk'U2, rfl⟩
              have hk'A : k' ∈ A := hsub hk'U2
              have hId := hServerId A hA k' hk'A w z JI
              have hY_zero : schLin.enc2 A hA k' hk'A (w k') (fun e => z e.1) (eqMsg.symm JI) = 0 :=
                congrFun (hY0 k' hk'U2) (eqMsg.symm JI)
              have hX_zero : (∑ i ∈ A.erase k', ∑ c' : Fin d,
                  iotaBasis (⟨c'.1, by omega⟩ : Fin (d + m))
                    (wedgeVec (koszulUVec (U := U) (d := d) (m := m) (aPt k'))
                      (toWExt (w i) c' + ∑ e : {e : ↥H.edges // i ∈ e.1}, getZ (fun e => z e.1) e i e.2 c' • vPl i e)) JI.1) = 0 :=
                Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun c' _ => by
                  rw [hXext0 i (Finset.mem_of_mem_erase hi) c', wedgeVec_zero_right]; simp [iotaBasis]
              dsimp only at hId
              rw [hY_zero, hX_zero, add_zero] at hId
              -- Moreover, the `v(a_{k'})` term vanishes by `ih` (since `|(J' ∩ topD)| = ℓ + 1 ≥ d - k`)!
              have hV_zero : (∑ c' : Fin d, iotaBasis (⟨c'.1, by omega⟩ : Fin (d + m))
                  (wedgeVec (koszulVVec (U := U) (d := d) (m := m) (aPt k')) (SigExt c')) JI.1) = 0 := by
                refine Finset.sum_eq_zero fun c' _ => ?_
                dsimp only [iotaBasis]
                split_ifs with hcIn
                · rfl
                · rw [mul_eq_zero]; right
                  dsimp only [wedgeVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
                  refine Finset.sum_eq_zero fun idx _ => ?_
                  by_cases hlt : idx.1 < d
                  · simp [koszulVVec, hlt]
                  · dsimp only [wedgeBasis]
                    split_ifs with hidxIn
                    · set J' : ExtIdx := ⟨(insert (⟨c'.1, by omega⟩ : Fin (d + m)) JI.1.1).erase idx, by
                        rw [Finset.card_erase_of_mem hidxIn, Finset.card_insert_of_notMem hcIn, JI.1.2]; simp⟩
                      have hJ'_card : d - k ≤ (J'.1 ∩ topD).card := by
                        have hsub' : insert (⟨c'.1, by omega⟩ : Fin (d + m)) (liftD I.1) ⊆ J'.1 ∩ topD := by
                          intro y hy
                          refine Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨?_, ?_⟩, ?_⟩
                          · intro heq; subst heq
                            rcases Finset.mem_insert.mp hy with h1 | h2
                            · have := congrArg Fin.val h1; dsimp at this; omega
                            · rcases Finset.mem_image.mp h2 with ⟨s', _, hs'⟩
                              have := congrArg Fin.val hs'; dsimp at this; omega
                          · rcases Finset.mem_insert.mp hy with rfl | h2
                            · exact Finset.mem_insert_self _ _
                            · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ h2)
                          · rcases Finset.mem_insert.mp hy with rfl | h2
                            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, c'.2⟩
                            · rcases Finset.mem_image.mp h2 with ⟨s', _, rfl⟩
                              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, s'.2⟩
                        have hc_not_lift : (⟨c'.1, by omega⟩ : Fin (d + m)) ∉ liftD I.1 :=
                          fun h => hcIn (Finset.mem_union_left _ h)
                        have hcard1 := Finset.card_le_card hsub'
                        rw [Finset.card_insert_of_notMem hc_not_lift, hliftD_card, I.2] at hcard1
                        omega
                      rw [ih J' hJ'_card c', mul_zero, mul_zero]
                    · simp
              -- Evaluate `Q.eval (aPt k')` and match with `hId`!
              have hQeval : Q.eval (aPt k') =
                  (∑ s' : Fin d, aPt k' ^ s'.1 * coefD s') + (∑ t : Fin T, aPt k' ^ (d + t.1) * coefT t) := by
                dsimp only [Q]
                rw [Polynomial.eval_add]
                have hsumE : ∀ {ι : Type} (s : Finset ι) (P : ι → Polynomial F),
                    (∑ y ∈ s, P y).eval (aPt k') = ∑ y ∈ s, (P y).eval (aPt k') := by
                  intro ι s P; induction s using Finset.induction_on with
                  | empty => simp
                  | @insert y s hy ih => rw [Finset.sum_insert hy, Finset.sum_insert hy, Polynomial.eval_add, ih]
                rw [hsumE, hsumE]
                congr 1
                · refine Finset.sum_congr rfl fun s' _ => by rw [Polynomial.eval_monomial]; ring
                · refine Finset.sum_congr rfl fun t _ => by rw [Polynomial.eval_monomial]; ring
              rw [hQeval]
              have hRHS : (∑ c' : Fin d, iotaBasis (⟨c'.1, by omega⟩ : Fin (d + m))
                  (wedgeVec (koszulUVec (U := U) (d := d) (m := m) (aPt k')) (SigExt c') +
                   ∑ t : Fin T, (aPt k' ^ (d + t.1)) • ∑ i ∈ A, Next i c' t) JI.1) =
                  (∑ s' : Fin d, aPt k' ^ s'.1 * coefD s') + (∑ t : Fin T, aPt k' ^ (d + t.1) * coefT t) := by
                simp_rw [iotaBasis_add, Pi.add_apply, Finset.sum_add_distrib]
                congr 1
                · rw [hUVsplit (aPt k') SigExt JI.1, hV_zero, sub_zero]
                · have hIotaSum : ∀ (c' : Fin d),
                      iotaBasis (⟨c'.1, by omega⟩ : Fin (d + m)) (∑ t : Fin T, (aPt k' ^ (d + t.1)) • ∑ i ∈ A, Next i c' t) JI.1 =
                      ∑ t : Fin T, aPt k' ^ (d + t.1) * iotaBasis (⟨c'.1, by omega⟩ : Fin (d + m)) (∑ i ∈ A, Next i c' t) JI.1 := by
                    intro c'
                    have hlin : ∀ (s : Finset (Fin T)),
                        iotaBasis (⟨c'.1, by omega⟩ : Fin (d + m)) (∑ t ∈ s, (aPt k' ^ (d + t.1)) • ∑ i ∈ A, Next i c' t) JI.1 =
                        ∑ t ∈ s, aPt k' ^ (d + t.1) * iotaBasis (⟨c'.1, by omega⟩ : Fin (d + m)) (∑ i ∈ A, Next i c' t) JI.1 := by
                      intro s; induction s using Finset.induction_on with
                      | empty => simp [iotaBasis]
                      | @insert t s ht ih =>
                        rw [Finset.sum_insert ht, Finset.sum_insert ht, iotaBasis_add, Pi.add_apply,
                            iotaBasis_smul, Pi.smul_apply, smul_eq_mul, ih]
                    exact hlin Finset.univ
                  simp_rw [hIotaSum]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun t _ => by rw [Finset.mul_sum]
              rw [← hRHS]; exact hId.symm
            -- `Q` has degree `< U` and vanishes on `|U2.image aPt| = |U2| ≥ U` points, so `Q = 0`!
            have hQ0 : Q = 0 := by
              refine poly_eq_zero_of_eval_eq_zero_on_finset (n := U) Q (U2.image aPt)
                (by rw [Finset.card_image_of_injective _ ha_inj]; exact hU2) ?_ hQ_root
              intro deg hdeg
              dsimp only [Q]
              rw [Polynomial.coeff_add, poly_sum_coeff, poly_sum_coeff]
              have h1 : (∑ s' : Fin d, (Polynomial.monomial s'.1 (coefD s')).coeff deg) = 0 :=
                Finset.sum_eq_zero fun s' _ => by
                  have hne : deg ≠ s'.1 := by omega
                  rw [Polynomial.coeff_monomial]; exact Finsupp.single_eq_of_ne hne
              have h2 : (∑ t : Fin T, (Polynomial.monomial (d + t.1) (coefT t)).coeff deg) = 0 :=
                Finset.sum_eq_zero fun t _ => by
                  have hne : deg ≠ d + t.1 := by omega
                  rw [Polynomial.coeff_monomial]; exact Finsupp.single_eq_of_ne hne
              rw [h1, h2, add_zero]
            -- Read off `Q.coeff s.1 = coefD s = 0`!
            have hcoefD0 : coefD s = 0 := by
              have h0 := congrArg (fun P : Polynomial F => P.coeff s.1) hQ0
              dsimp only [Q] at h0
              rw [Polynomial.coeff_zero, Polynomial.coeff_add, poly_sum_coeff, poly_sum_coeff] at h0
              have h1 : (∑ s' : Fin d, (Polynomial.monomial s'.1 (coefD s')).coeff s.1) = coefD s := by
                rw [Finset.sum_eq_single s]
                · simp [Polynomial.coeff_monomial]
                · intro s' _ hne; have : s'.1 ≠ s.1 := fun h => hne (Fin.ext h); simp [Polynomial.coeff_monomial, this]
                · intro h; exact absurd (Finset.mem_univ s) h
              have h2 : (∑ t : Fin T, (Polynomial.monomial (d + t.1) (coefT t)).coeff s.1) = 0 :=
                Finset.sum_eq_zero fun t _ => by
                  have : d + t.1 ≠ s.1 := by omega
                  simp [Polynomial.coeff_monomial, this]
              rw [h1, h2, add_zero] at h0; exact h0
            -- Show `eulerPackMap F d ℓ sliceM s I = coefD s`!
            have heuler_eq : eulerPackMap F d ℓ sliceM s I = coefD s := by
              dsimp only [eulerPackMap, LinearMap.coe_mk, AddHom.coe_mk, coefD, sliceM]
              rw [Finset.sum_apply]
              refine Finset.sum_congr rfl fun c' _ => ?_
              dsimp only [iotaBasis, wedgeBasis]
              have hmem1 : (⟨c'.1, by omega⟩ : Fin (d + m)) ∈ JI.1.1 ↔ c' ∈ I.1 := by
                simp only [JI, mkExt, Finset.mem_union, liftD, Finset.mem_image]
                constructor
                · rintro (⟨y, hy, heq⟩ | hM)
                  · have : y = c' := Fin.ext (congrArg (Fin.val : Fin (d + m) → ℕ) heq); exact this ▸ hy
                  · exfalso; exact (Finset.mem_sdiff.mp hM).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, c'.2⟩)
                · intro hc; exact Or.inl ⟨c', hc, rfl⟩
              by_cases hc : c' ∈ I.1
              · have hc' : (⟨c'.1, by omega⟩ : Fin (d + m)) ∈ JI.1.1 := hmem1.mpr hc
                simp [hc, hc']
              · have hc' : (⟨c'.1, by omega⟩ : Fin (d + m)) ∉ JI.1.1 := fun h => hc (hmem1.mp h)
                rw [dif_pos hc, dif_pos hc']
                have hsgn1 : extSgn (F := F) c' I.1 = extSgn (F := F) (⟨c'.1, by omega⟩ : Fin (d + m)) JI.1.1 := by
                  have hcard : (I.1.filter (fun y => y < c')).card =
                      (JI.1.1.filter (fun x => x < (⟨c'.1, by omega⟩ : Fin (d + m)))).card := by
                    refine Finset.card_bij (fun (y : Fin d) _ => (⟨y.1, by omega⟩ : Fin (d + m))) ?_ ?_ ?_
                    · intro y hy
                      have h := Finset.mem_filter.mp hy
                      exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y, h.1, rfl⟩), h.2⟩
                    · intro y₁ _ y₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin (d + m) → ℕ) h)
                    · intro x hx
                      have h := Finset.mem_filter.mp hx
                      rcases Finset.mem_union.mp h.1 with h1 | h2
                      · rcases Finset.mem_image.mp h1 with ⟨y, hy, rfl⟩
                        exact ⟨y, Finset.mem_filter.mpr ⟨hy, h.2⟩, rfl⟩
                      · exfalso; exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans h.2 c'.2⟩)
                  unfold extSgn; rw [hcard]
                rw [hsgn1]; congr 1
                have hmemS : (⟨s.1, by omega⟩ : Fin (d + m)) ∈ JI.1.1 ↔ s ∈ I.1 := by
                  simp only [JI, mkExt, Finset.mem_union, liftD, Finset.mem_image]
                  constructor
                  · rintro (⟨y, hy, heq⟩ | hM)
                    · have : y = s := Fin.ext (congrArg (Fin.val : Fin (d + m) → ℕ) heq); exact this ▸ hy
                    · exfalso; exact (Finset.mem_sdiff.mp hM).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩)
                  · intro hs; exact Or.inl ⟨s, hs, rfl⟩
                have hmem2 : (⟨s.1, by omega⟩ : Fin (d + m)) ∈ insert (⟨c'.1, by omega⟩ : Fin (d + m)) JI.1.1 ↔
                    s ∈ insert c' I.1 := by
                  rw [Finset.mem_insert, Finset.mem_insert, hmemS]
                  simp [Fin.ext_iff]
                by_cases hs : s ∈ insert c' I.1
                · have hs' : (⟨s.1, by omega⟩ : Fin (d + m)) ∈ insert (⟨c'.1, by omega⟩ : Fin (d + m)) JI.1.1 := hmem2.mpr hs
                  simp only [hs, hs', ↓reduceDIte]
                  have hsgn2 : extSgn (F := F) s ((insert c' I.1).erase s) =
                      extSgn (F := F) (⟨s.1, by omega⟩ : Fin (d + m)) ((insert (⟨c'.1, by omega⟩ : Fin (d + m)) JI.1.1).erase (⟨s.1, by omega⟩ : Fin (d + m))) := by
                    have hcard : (((insert c' I.1).erase s).filter (fun y => y < s)).card =
                        (((insert (⟨c'.1, by omega⟩ : Fin (d + m)) JI.1.1).erase (⟨s.1, by omega⟩ : Fin (d + m))).filter (fun x => x < (⟨s.1, by omega⟩ : Fin (d + m)))).card := by
                      refine Finset.card_bij (fun (y : Fin d) _ => (⟨y.1, by omega⟩ : Fin (d + m))) ?_ ?_ ?_
                      · intro y hy
                        have h := Finset.mem_filter.mp hy
                        have he := Finset.mem_erase.mp h.1
                        refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h' => he.1 (Fin.ext (congrArg (Fin.val : Fin (d + m) → ℕ) h')), ?_⟩, h.2⟩
                        rcases Finset.mem_insert.mp he.2 with rfl | hyI
                        · exact Finset.mem_insert_self _ _
                        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y, hyI, rfl⟩))
                      · intro y₁ _ y₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin (d + m) → ℕ) h)
                      · intro x hx
                        have h := Finset.mem_filter.mp hx
                        have he := Finset.mem_erase.mp h.1
                        rcases Finset.mem_insert.mp he.2 with rfl | hxJ
                        · exact ⟨c', Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h' => he.1 (by ext; exact congrArg (Fin.val : Fin d → ℕ) h'), Finset.mem_insert_self _ _⟩, h.2⟩, rfl⟩
                        · rcases Finset.mem_union.mp hxJ with h1 | h2
                          · rcases Finset.mem_image.mp h1 with ⟨y, hy, rfl⟩
                            exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h' => he.1 (by ext; exact congrArg (Fin.val : Fin d → ℕ) h'), Finset.mem_insert_of_mem hy⟩, h.2⟩, rfl⟩
                          · exfalso; exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans h.2 s.2⟩)
                    unfold extSgn; rw [hcard]
                  rw [hsgn2]; congr 1
                  apply congrArg (SigExt c'); apply Subtype.ext; ext x
                  simp only [JI, mkExt, Finset.mem_union, liftD, Finset.mem_image, Finset.mem_erase, Finset.mem_insert]
                  constructor
                  · rintro (⟨y, ⟨hyne, hyins⟩, rfl⟩ | hM)
                    · refine ⟨fun h => hyne (Fin.ext (congrArg (Fin.val : Fin (d + m) → ℕ) h)), ?_⟩
                      rcases hyins with rfl | hyI
                      · exact Or.inl rfl
                      · exact Or.inr (Or.inl ⟨y, hyI, rfl⟩)
                    · refine ⟨fun h => (Finset.mem_sdiff.mp hM).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [h]; exact s.2⟩),
                        Or.inr (Or.inr hM)⟩
                  · rintro ⟨hxne, rfl | (⟨y, hyI, rfl⟩ | hM)⟩
                    · exact Or.inl ⟨c', ⟨fun h => hxne (by ext; exact congrArg (Fin.val : Fin d → ℕ) h), Or.inl rfl⟩, rfl⟩
                    · exact Or.inl ⟨y, ⟨fun h => hxne (by ext; exact congrArg (Fin.val : Fin d → ℕ) h), Or.inr hyI⟩, rfl⟩
                    · exact Or.inr hM
                · have hs' : (⟨s.1, by omega⟩ : Fin (d + m)) ∉ insert (⟨c'.1, by omega⟩ : Fin (d + m)) JI.1.1 := fun h => hs (hmem2.mp h)
                  simp [hs, hs']
            rw [heuler_eq, hcoefD0]; rfl
          -- Apply Lemma 5 (`lem_euler_pack`)!
          have hchar_cond : ℓ = 0 ∨ ((d - ℓ : ℕ) : F) ≠ 0 := by
            by_cases h0 : ℓ = 0
            · exact Or.inl h0
            · right
              have hle_min : d - ℓ ≤ min (U - T - 1) (S - 1) := by omega
              have hpos : 0 < d - ℓ := by omega
              intro hcast0
              have hdvd : ringChar F ∣ (d - ℓ) := (CharP.cast_eq_zero_iff F (ringChar F) (d - ℓ)).mp hcast0
              have hle_rc : ringChar F ≤ d - ℓ := Nat.le_of_dvd hpos hdvd
              omega
          have hslice0 : sliceM = 0 :=
            (lem_euler_pack (F := F) hℓ_lt hchar_cond).1 (heuler0.trans (map_zero _).symm)
          -- Evaluate `sliceM` at `I_J := Finset.univ.filter (fun s : Fin d => ⟨s.1, _⟩ ∈ J.1)`!
          let IJ : Finset (Fin d) := Finset.univ.filter (fun s : Fin d => (⟨s.1, by omega⟩ : Fin (d + m)) ∈ J.1)
          have hIJ_card : IJ.card = ℓ := by
            refine Finset.card_bij (fun s _ => (⟨s.1, by omega⟩ : Fin (d + m))) ?_ ?_ ?_
            · intro s hs; exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hs).2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩⟩
            · intro s₁ _ s₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin (d + m) → ℕ) h)
            · intro x hx
              have h := Finset.mem_inter.mp hx
              have hlt : x.1 < d := (Finset.mem_filter.mp h.2).2
              exact ⟨⟨x.1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩, rfl⟩
          have hmkEq : mkExt ⟨IJ, hIJ_card⟩ = J := by
            apply Subtype.ext; ext x
            simp only [mkExt, Finset.mem_union, liftD, Finset.mem_image, IJ, Finset.mem_filter, Finset.mem_univ, true_and,
              M0, Finset.mem_sdiff, topD]
            constructor
            · rintro (⟨s, hs, rfl⟩ | ⟨hxJ, _⟩) <;> assumption
            · intro hxJ
              by_cases hlt : x.1 < d
              · exact Or.inl ⟨⟨x.1, hlt⟩, hxJ, rfl⟩
              · exact Or.inr ⟨hxJ, hlt⟩
          have h0 := congrFun (congrFun hslice0 c) ⟨IJ, hIJ_card⟩
          dsimp only [sliceM, Pi.zero_apply] at h0
          rw [hmkEq] at h0; exact h0
    -- Conclude `∑ i ∈ A, w i l = 0` for every `l : Fin (d * (a - b))`!
    intro l
    set p := eqL l
    have h0 := hSig_top d p.2.1 (by omega) p.1
    dsimp only [SigExt] at h0
    rw [Finset.sum_apply] at h0
    have heq : (∑ i ∈ A, toWExt (w i) p.1 p.2.1) = ∑ i ∈ A, w i l := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [toWExt]; rw [dif_pos p.2.2]
      exact congrArg (w i) (eqL.symm_apply_apply l)
    rw [← heq]; exact h0
  -- 2. Security via `isSecure_of_keyShift_max`!
  have hsec : schLin.toSecAggScheme.IsSecure := by
    apply schLin.isSecure_of_keyShift_max hTU hUK
    intro A C hA hC Δw hΔwC hΔwSum
    -- For each honest `i ∉ C` and `c : Fin d`, use Lemma 3 (`lem_r1_rank`) to cancel `ΔW_i^{(c)}`!
    have hex_z : ∀ (i : Fin K) (hiC : i ∉ C) (c : Fin d),
        ∃ coeff : {e : ↥H.edges // i ∈ e.1 ∧ Disjoint e.1 C} → F,
          ∑ e : {e : ↥H.edges // i ∈ e.1 ∧ Disjoint e.1 C}, coeff e • vPl i ⟨e.1, e.2.1⟩ = -(toWExt (Δw i) c) := by
      intro i hiC c
      have hspan := (lem_r1_rank hTU hUK hS hSK hd_eq hm_eq hr_eq aPt ha_inj ha_nz i C hC hiC).2
      have hmem : -(toWExt (Δw i) c) ∈ Submodule.span F (Set.range (fun e : {e : Finset (Fin K) // e ∈ (Finset.univ.powersetCard S).filter (fun e => i ∈ e ∧ Disjoint e C)} =>
          pluckerVec hTU hUK hS hSK hd_eq hm_eq hr_eq aPt ha_inj ha_nz i e.1
            (Finset.mem_filter.mp e.2).2.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp e.2).1).2)) := by
        rw [hspan]; trivial
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem
      rcases hmem with ⟨f, hf⟩
      refine ⟨fun e => f ⟨e.1.1, Finset.mem_filter.mpr ⟨e.1.2, e.2.1, e.2.2⟩⟩, ?_⟩
      rw [← hf]
      refine Finset.sum_bij (fun e _ => ⟨e.1.1, Finset.mem_filter.mpr ⟨e.1.2, e.2.1, e.2.2⟩⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Subtype.ext (Subtype.ext (congrArg (Subtype.val : {e : Finset (Fin K) // e ∈ (Finset.univ.powersetCard S).filter (fun e => i ∈ e ∧ Disjoint e C)} → Finset (Fin K)) h)))
        (fun e _ => ⟨⟨⟨e.1, (Finset.mem_filter.mp e.2).1⟩, (Finset.mem_filter.mp e.2).2.1, (Finset.mem_filter.mp e.2).2.2⟩,
          Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    let coeffZ : ∀ (i : Fin K) (hiC : i ∉ C) (c : Fin d), {e : ↥H.edges // i ∈ e.1 ∧ Disjoint e.1 C} → F :=
      fun i hiC c => Classical.choose (hex_z i hiC c)
    have hcoeffZ : ∀ (i : Fin K) (hiC : i ∉ C) (c : Fin d),
        ∑ e : {e : ↥H.edges // i ∈ e.1 ∧ Disjoint e.1 C}, coeffZ i hiC c e • vPl i ⟨e.1, e.2.1⟩ = -(toWExt (Δw i) c) :=
      fun i hiC c => Classical.choose_spec (hex_z i hiC c)
    let Δz : ∀ e : ↥H.edges, Fin (S * d) → F := fun e idx =>
      let (u, c) := eqK e idx
      if hDisj : Disjoint e.1 C then
        if huC : u.1 ∉ C then coeffZ u.1 huC c ⟨e, u.2, hDisj⟩ else 0
      else 0
    refine ⟨Δz, ?_, ?_, ?_⟩
    · intro e hnd; funext idx; dsimp only [Δz]; simp [hnd]
    · -- `ΔX_i = 0` for all `i : Fin K`!
      intro i; funext idx; dsimp only [schLin, Pi.zero_apply]
      let (c, J) := eqX idx
      by_cases hiC : i ∈ C
      · have hw0 : toWExt (Δw i) c J = 0 := by
          dsimp [toWExt]; split_ifs <;> simp [hΔwC i hiC]
        rw [hw0, zero_add]
        refine Finset.sum_eq_zero fun e _ => ?_
        dsimp only [getZ, Δz]; rw [Equiv.apply_symm_apply]
        simp [hiC]
      · have hsum : (∑ e : {e : ↥H.edges // i ∈ e.1}, getZ (fun e => Δz e.1) e i e.2 c * vPl i e J) =
            (∑ e : {e : ↥H.edges // i ∈ e.1 ∧ Disjoint e.1 C}, coeffZ i hiC c e • vPl i ⟨e.1, e.2.1⟩) J := by
          rw [Finset.sum_apply]
          rw [← Finset.sum_subset (Finset.filter_subset (fun e : {e : ↥H.edges // i ∈ e.1} => Disjoint e.1.1 C) Finset.univ)]
          · refine Finset.sum_bij (fun e he => ⟨e.1, e.2, (Finset.mem_filter.mp he).2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => Subtype.ext (congrArg (Subtype.val : {e : ↥H.edges // i ∈ e.1 ∧ Disjoint e.1 C} → ↥H.edges) h))
              (fun e _ => ⟨⟨e.1, e.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2.2⟩, rfl⟩)
              (fun e he => by
                have hd' : Disjoint e.1.1 C := (Finset.mem_filter.mp he).2
                dsimp only [getZ, Δz, Pi.smul_apply, smul_eq_mul]
                rw [Equiv.apply_symm_apply]; simp [hd', hiC])
          · intro e _ hnot
            have hd' : ¬ Disjoint e.1.1 C := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            dsimp only [getZ, Δz]; rw [Equiv.apply_symm_apply]; simp [hd']
        rw [hsum, hcoeffZ i hiC c, Pi.neg_apply, add_neg_cancel]
    · -- `ΔY_k^A = 0` for all `k ∈ A`!
      have hΔX0 : ∀ i : Fin K, ∀ c : Fin d,
          toWExt (Δw i) c + ∑ e : {e : ↥H.edges // i ∈ e.1}, getZ (fun e => Δz e.1) e i e.2 c • vPl i e = 0 := by
        intro i c; funext J
        by_cases hiC : i ∈ C
        · have hw0 : toWExt (Δw i) c J = 0 := by dsimp [toWExt]; split_ifs <;> simp [hΔwC i hiC]
          simp only [Pi.add_apply, hw0, zero_add, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          refine Finset.sum_eq_zero fun e _ => ?_
          dsimp only [getZ, Δz]; rw [Equiv.apply_symm_apply]; simp [hiC]
        · simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          have hsum : (∑ e : {e : ↥H.edges // i ∈ e.1}, getZ (fun e => Δz e.1) e i e.2 c * vPl i e J) =
              (∑ e : {e : ↥H.edges // i ∈ e.1 ∧ Disjoint e.1 C}, coeffZ i hiC c e • vPl i ⟨e.1, e.2.1⟩) J := by
            rw [Finset.sum_apply]
            rw [← Finset.sum_subset (Finset.filter_subset (fun e : {e : ↥H.edges // i ∈ e.1} => Disjoint e.1.1 C) Finset.univ)]
            · refine Finset.sum_bij (fun e he => ⟨e.1, e.2, (Finset.mem_filter.mp he).2⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => Subtype.ext (congrArg (Subtype.val : {e : ↥H.edges // i ∈ e.1 ∧ Disjoint e.1 C} → ↥H.edges) h))
                (fun e _ => ⟨⟨e.1, e.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2.2⟩, rfl⟩)
                (fun e he => by
                  have hd' : Disjoint e.1.1 C := (Finset.mem_filter.mp he).2
                  dsimp only [getZ, Δz, Pi.smul_apply, smul_eq_mul]
                  rw [Equiv.apply_symm_apply]; simp [hd', hiC])
            · intro e _ hnot
              have hd' : ¬ Disjoint e.1.1 C := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              dsimp only [getZ, Δz]; rw [Equiv.apply_symm_apply]; simp [hd']
          rw [hsum, hcoeffZ i hiC c, Pi.neg_apply, add_neg_cancel]
      have hΔSig0 : ∀ c : Fin d, (∑ i ∈ A, toWExt (Δw i) c) = 0 := by
        intro c; funext J
        rw [Finset.sum_apply]
        dsimp only [toWExt, Pi.zero_apply]
        by_cases hJ : ¬ topD ⊆ J.1
        · simp only [hJ, not_false_eq_true, ↓reduceDIte]
          have hsplit : (∑ i ∈ A \ C, Δw i (eqL.symm (c, ⟨J, hJ⟩))) +
              (∑ i ∈ A ∩ C, Δw i (eqL.symm (c, ⟨J, hJ⟩))) = ∑ i ∈ A, Δw i (eqL.symm (c, ⟨J, hJ⟩)) := by
            rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2),
                Finset.sdiff_union_inter]
          have hC0 : (∑ i ∈ A ∩ C, Δw i (eqL.symm (c, ⟨J, hJ⟩))) = 0 :=
            Finset.sum_eq_zero fun i hi => by rw [hΔwC i (Finset.mem_inter.mp hi).2]; rfl
          have hsum0 := hΔwSum (eqL.symm (c, ⟨J, hJ⟩))
          rw [← hsplit, hsum0, hC0, add_zero]
        · simp [hJ]
      let ΔNext : Fin K → Fin d → Fin T → ExtPow F (d + m) (r + d + 1) := fun i c t =>
        ∑ e : {e : ↥H.edges // i ∈ e.1}, getZ (fun e => Δz e.1) e i e.2 c • ωPl i e t
      -- For every `J : MsgIdx`, the degree-`< T` polynomial `R_J(X) := ∑ t, (∑ c, iota_c (∑ i ∈ A, ΔNext i c t) J) X^t`
      -- vanishes at every `a_{c'}` (`c' ∈ C`), so `R_J = 0`!
      have hR_zero : ∀ (J : MsgIdx) (t : Fin T),
          (∑ c : Fin d, iotaBasis (⟨c.1, by omega⟩ : Fin (d + m)) (∑ i ∈ A, ΔNext i c t) J.1) = 0 := by
        intro J
        let cT : Fin T → F := fun t => ∑ c : Fin d, iotaBasis (⟨c.1, by omega⟩ : Fin (d + m)) (∑ i ∈ A, ΔNext i c t) J.1
        let R : Polynomial F := ∑ t : Fin T, Polynomial.monomial t.1 (cT t)
        have hR0 : R = 0 := by
          refine poly_eq_zero_of_eval_eq_zero_on_finset R (C.image aPt)
            (by rw [Finset.card_image_of_injective _ ha_inj, hC]) ?_ ?_
          · intro deg hdeg
            dsimp only [R]; rw [poly_sum_coeff]
            refine Finset.sum_eq_zero fun t _ => by
              have hne : deg ≠ t.1 := by omega
              rw [Polynomial.coeff_monomial]; exact Finsupp.single_eq_of_ne hne
          · intro x hx
            rcases Finset.mem_image.mp hx with ⟨c', hc'C, rfl⟩
            -- Multiply by `aPt c' ^ d ≠ 0`!
            suffices hmul : aPt c' ^ d * R.eval (aPt c') = 0 from
              (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero d (ha_nz c'))
            have heval : aPt c' ^ d * R.eval (aPt c') =
                ∑ c : Fin d, iotaBasis (⟨c.1, by omega⟩ : Fin (d + m))
                  (∑ i ∈ A, ∑ t : Fin T, (aPt c' ^ (d + t.1)) • ΔNext i c t) J.1 := by
              dsimp only [R]
              have hsumE : ∀ (s : Finset (Fin T)),
                  (∑ t ∈ s, Polynomial.monomial t.1 (cT t)).eval (aPt c') =
                    ∑ t ∈ s, (Polynomial.monomial t.1 (cT t)).eval (aPt c') := by
                intro s; induction s using Finset.induction_on with
                | empty => simp
                | @insert t s ht ih => rw [Finset.sum_insert ht, Finset.sum_insert ht, Polynomial.eval_add, ih]
              rw [hsumE, Finset.mul_sum]
              have h1 : (∑ t : Fin T, aPt c' ^ d * (Polynomial.monomial t.1 (cT t)).eval (aPt c')) =
                  ∑ t : Fin T, aPt c' ^ (d + t.1) * cT t :=
                Finset.sum_congr rfl fun t _ => by rw [Polynomial.eval_monomial, pow_add]; ring
              rw [h1]
              dsimp only [cT]; simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c _ => ?_
              have hlin : ∀ {ι : Type} (s : Finset ι) (f : ι → ExtPow F (d + m) (r + d + 1)),
                  (∑ y ∈ s, iotaBasis (⟨c.1, by omega⟩ : Fin (d + m)) (f y) J.1) =
                    iotaBasis (⟨c.1, by omega⟩ : Fin (d + m)) (∑ y ∈ s, f y) J.1 := by
                intro ι s f; induction s using Finset.induction_on with
                | empty => simp [iotaBasis]
                | @insert y s hy ih => rw [Finset.sum_insert hy, Finset.sum_insert hy, iotaBasis_add, Pi.add_apply, ih]
              have h2 : (∑ t : Fin T, aPt c' ^ (d + t.1) * iotaBasis (⟨c.1, by omega⟩ : Fin (d + m)) (∑ i ∈ A, ΔNext i c t) J.1) =
                  iotaBasis (⟨c.1, by omega⟩ : Fin (d + m)) (∑ t : Fin T, (aPt c' ^ (d + t.1)) • ∑ i ∈ A, ΔNext i c t) J.1 := by
                rw [← hlin]; refine Finset.sum_congr rfl fun t _ => by rw [iotaBasis_smul]; rfl
              rw [h2]; congr 1
              simp_rw [Finset.smul_sum]; rw [Finset.sum_comm]
            rw [heval]
            -- For each `i ∈ A` and `c`, `∑ t, a_{c'}^{d+t} • ΔNext i c t = -wedgeVec (u(a_{c'})) (toWExt (Δw i) c)`!
            have hNi_eq : ∀ i ∈ A, ∀ c : Fin d,
                (∑ t : Fin T, (aPt c' ^ (d + t.1)) • ΔNext i c t) =
                  -(wedgeVec (koszulUVec (U := U) (d := d) (m := m) (aPt c')) (toWExt (Δw i) c)) := by
              intro i _ c
              dsimp only [ΔNext]
              simp_rw [Finset.smul_sum]
              rw [Finset.sum_comm]
              have hcomm : (∑ e : {e : ↥H.edges // i ∈ e.1}, ∑ t : Fin T,
                    (aPt c' ^ (d + t.1)) • (getZ (fun e => Δz e.1) e i e.2 c • ωPl i e t)) =
                  ∑ e : {e : ↥H.edges // i ∈ e.1}, getZ (fun e => Δz e.1) e i e.2 c •
                    (∑ t : Fin T, (aPt c' ^ (d + t.1)) • ωPl i e t) :=
                Finset.sum_congr rfl fun e _ => by
                  rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun t _ => smul_comm _ _ _
              rw [hcomm]
              have hstep : ∀ e : {e : ↥H.edges // i ∈ e.1},
                  getZ (fun e => Δz e.1) e i e.2 c • (∑ t : Fin T, (aPt c' ^ (d + t.1)) • ωPl i e t) =
                  getZ (fun e => Δz e.1) e i e.2 c • wedgeVec (koszulUVec (U := U) (d := d) (m := m) (aPt c')) (vPl i e) := by
                intro e
                by_cases hDisj : Disjoint e.1.1 C
                · rw [hωPl i e c' (Finset.disjoint_right.mp hDisj hc'C)]
                · have h0 : getZ (fun e => Δz e.1) e i e.2 c = 0 := by
                    dsimp only [getZ, Δz]; rw [Equiv.apply_symm_apply]; simp [hDisj]
                  rw [h0, zero_smul, zero_smul]
              rw [Finset.sum_congr rfl fun e _ => hstep e]
              have hWsum : ∀ {ι : Type} (s : Finset ι) (f : ι → ExtPow F (d + m) (r + d)),
                  (∑ y ∈ s, wedgeVec (koszulUVec (U := U) (d := d) (m := m) (aPt c')) (f y)) =
                    wedgeVec (koszulUVec (U := U) (d := d) (m := m) (aPt c')) (∑ y ∈ s, f y) := by
                intro ι s f; induction s using Finset.induction_on with
                | empty => simp [wedgeVec_zero_right]
                | @insert y s hy ih => rw [Finset.sum_insert hy, Finset.sum_insert hy, wedgeVec_add_right, ih]
              simp_rw [← wedgeVec_smul_right]
              rw [hWsum]
              have hneg : (∑ e : {e : ↥H.edges // i ∈ e.1}, getZ (fun e => Δz e.1) e i e.2 c • vPl i e) =
                  -(toWExt (Δw i) c) := eq_neg_of_add_eq_zero_right (hΔX0 i c)
              rw [hneg, ← neg_one_smul F, wedgeVec_smul_right, neg_one_smul]
            refine Finset.sum_eq_zero fun c _ => ?_
            rw [Finset.sum_congr rfl fun i hi => hNi_eq i hi c, Finset.sum_neg_distrib]
            have hWsumA : (∑ i ∈ A, wedgeVec (koszulUVec (U := U) (d := d) (m := m) (aPt c')) (toWExt (Δw i) c)) =
                wedgeVec (koszulUVec (U := U) (d := d) (m := m) (aPt c')) (∑ i ∈ A, toWExt (Δw i) c) := by
              have hgen : ∀ (s : Finset (Fin K)),
                  (∑ i ∈ s, wedgeVec (koszulUVec (U := U) (d := d) (m := m) (aPt c')) (toWExt (Δw i) c)) =
                    wedgeVec (koszulUVec (U := U) (d := d) (m := m) (aPt c')) (∑ i ∈ s, toWExt (Δw i) c) := by
                intro s; induction s using Finset.induction_on with
                | empty => simp [wedgeVec_zero_right]
                | @insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, wedgeVec_add_right, ih]
              exact hgen A
            rw [hWsumA, hΔSig0 c, wedgeVec_zero_right, neg_zero]; simp [iotaBasis]
        intro t
        have h0 := congrArg (fun P : Polynomial F => P.coeff t.1) hR0
        dsimp only [R] at h0
        rw [Polynomial.coeff_zero, poly_sum_coeff] at h0
        rw [Finset.sum_eq_single t] at h0
        · simpa [Polynomial.coeff_monomial] using h0
        · intro t' _ hne; have : t'.1 ≠ t.1 := fun h => hne (Fin.ext h); simp [Polynomial.coeff_monomial, this]
        · intro h; exact absurd (Finset.mem_univ t) h
      intro k hk; funext idx
      have hId := hServerId A hA k hk Δw Δz (eqMsg idx)
      rw [eqMsg.symm_apply_apply] at hId
      have hX_zero : (∑ i ∈ A.erase k, ∑ c : Fin d,
          iotaBasis (⟨c.1, by omega⟩ : Fin (d + m))
            (wedgeVec (koszulUVec (U := U) (d := d) (m := m) (aPt k))
              (toWExt (Δw i) c + ∑ e : {e : ↥H.edges // i ∈ e.1}, getZ (fun e => Δz e.1) e i e.2 c • vPl i e)) (eqMsg idx).1) = 0 :=
        Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun c _ => by
          rw [hΔX0 i c, wedgeVec_zero_right]; simp [iotaBasis]
      dsimp only at hId
      rw [hX_zero, add_zero] at hId
      rw [hId]
      have hRHS0 : (∑ c : Fin d, iotaBasis (⟨c.1, by omega⟩ : Fin (d + m))
          (wedgeVec (koszulUVec (U := U) (d := d) (m := m) (aPt k)) (∑ i ∈ A, toWExt (Δw i) c) +
           ∑ t : Fin T, (aPt k ^ (d + t.1)) • ∑ i ∈ A, ΔNext i c t) (eqMsg idx).1) = 0 := by
        simp_rw [hΔSig0, wedgeVec_zero_right, zero_add]
        have hIotaSum : ∀ (c : Fin d),
            iotaBasis (⟨c.1, by omega⟩ : Fin (d + m)) (∑ t : Fin T, (aPt k ^ (d + t.1)) • ∑ i ∈ A, ΔNext i c t) (eqMsg idx).1 =
            ∑ t : Fin T, aPt k ^ (d + t.1) * iotaBasis (⟨c.1, by omega⟩ : Fin (d + m)) (∑ i ∈ A, ΔNext i c t) (eqMsg idx).1 := by
          intro c
          have hlin : ∀ (s : Finset (Fin T)),
              iotaBasis (⟨c.1, by omega⟩ : Fin (d + m)) (∑ t ∈ s, (aPt k ^ (d + t.1)) • ∑ i ∈ A, ΔNext i c t) (eqMsg idx).1 =
              ∑ t ∈ s, aPt k ^ (d + t.1) * iotaBasis (⟨c.1, by omega⟩ : Fin (d + m)) (∑ i ∈ A, ΔNext i c t) (eqMsg idx).1 := by
            intro s; induction s using Finset.induction_on with
            | empty => simp [iotaBasis]
            | @insert t s ht ih =>
              rw [Finset.sum_insert ht, Finset.sum_insert ht, iotaBasis_add, Pi.add_apply,
                  iotaBasis_smul, Pi.smul_apply, smul_eq_mul, ih]
          exact hlin Finset.univ
        simp_rw [hIotaSum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun t _ => by rw [← Finset.mul_sum, hR_zero (eqMsg idx) t, mul_zero]
      exact hRHS0
  -- 3. Assemble the rate certificate!
  refine ⟨schLin.toSecAggScheme, rfl, rfl, ?_⟩
  have hrates := schLin.achievesRates_of_valid ⟨hdec, hsec⟩
    (R1 := (a : ℝ) / ((a - b : ℕ) : ℝ))
    (R2 := (1 : ℝ) / ((U - T : ℕ) : ℝ))
    (Re := fun _ => (S : ℝ) / ((a - b : ℕ) : ℝ))
    (fun _ => by
      dsimp only [schLin]; push_cast
      have hd_ne : ((d : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hab_ne : (((a - b : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp; rfl)
    (fun _ _ _ _ => by
      dsimp only [schLin, d]; push_cast
      have hd_ne : (((U - T : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hab_ne : (((a - b : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp; exact le_rfl)
    (fun _ => by
      dsimp only [schLin]; push_cast
      have hd_ne : ((d : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hab_ne : (((a - b : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp; ring_nf; exact le_rfl)
  exact hrates

end KoszulSchemePart1

end InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacity
