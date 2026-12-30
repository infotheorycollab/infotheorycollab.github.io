import InfoTheory.PaperProofs.QuantumLdpcCssBlockMixing
import Batteries.Tactic.OpenPrivate

/-!
# Lemma 2 and Theorem 1 in the form printed in the paper

`QuantumLdpcCssTransport.exists_good_transport` and
`QuantumLdpcCssBlockMixing.exists_css_of_block_distance` conclude that *some* code with the new
parameters exists. The paper says which code it is: the transported pair `(Hx P_c, Hz Q_c)`, and the
pair obtained by reciprocal block scaling with some `a ∈ (Kˣ)^B`. Here the code is named.
-/

open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.TransportStatements

open InfoTheory.Problems.QuantumLdpcRateDistance
open InfoTheory.Solutions.QuantumLdpcRateDistanceSupport
open InfoTheory.PaperProofs.QuantumLdpcCssTransport
open InfoTheory.PaperProofs.QuantumLdpcCssBlockMixing

open private scalarMatrix_zero_of_ne_block block_card
  from InfoTheory.PaperProofs.QuantumLdpcCssBlockMixing

/-- The pair `(Hx, Hz)` is a binary CSS code with logical dimension at least `k`, CSS distance at
least `d`, and all row and column weights at most `w`. -/
def IsLDPCCSSPair {mX mZ n : ℕ} (Hx : Matrix (Fin mX) (Fin n) (ZMod 2))
    (Hz : Matrix (Fin mZ) (Fin n) (ZMod 2)) (k d w : ℕ) : Prop :=
  Hx * Hzᵀ = 0 ∧
  (∀ i, binWeight (fun t => Hx i t) ≤ w) ∧ (∀ t, binWeight (fun i => Hx i t) ≤ w) ∧
  (∀ j, binWeight (fun t => Hz j t) ≤ w) ∧ (∀ t, binWeight (fun j => Hz j t) ≤ w) ∧
  k + Module.finrank (ZMod 2) (rowSpace Hx) + Module.finrank (ZMod 2) (rowSpace Hz) ≤ n ∧
  (∀ v, Hx *ᵥ v = 0 → v ∉ rowSpace Hz → d ≤ binWeight v) ∧
  (∀ v, Hz *ᵥ v = 0 → v ∉ rowSpace Hx → d ≤ binWeight v)

theorem existsQLDPCCSSCode_iff {n k d w : ℕ} :
    ExistsQLDPCCSSCode n k d w ↔ ∃ (mX mZ : ℕ) (Hx : Matrix (Fin mX) (Fin n) (ZMod 2))
      (Hz : Matrix (Fin mZ) (Fin n) (ZMod 2)), IsLDPCCSSPair Hx Hz k d w := by
  have hc : ∀ {mX mZ : ℕ} (Hx : Matrix (Fin mX) (Fin n) (ZMod 2))
      (Hz : Matrix (Fin mZ) (Fin n) (ZMod 2)),
      (∀ i j, ∑ t, Hx i t * Hz j t = 0) ↔ Hx * Hzᵀ = 0 := fun Hx Hz =>
    ⟨fun h => by ext i j; exact h i j, fun h i j => congrFun (congrFun h i) j⟩
  constructor
  · rintro ⟨mX, mZ, Hx, Hz, h0, h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨mX, mZ, Hx, Hz, (hc Hx Hz).mp h0, h1, h2, h3, h4, h5,
      fun v hv => h6 v fun i => congrFun hv i, fun v hv => h7 v fun i => congrFun hv i⟩
  · rintro ⟨mX, mZ, Hx, Hz, h0, h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨mX, mZ, Hx, Hz, (hc Hx Hz).mpr h0, h1, h2, h3, h4, h5,
      fun v hv => h6 v (funext hv), fun v hv => h7 v (funext hv)⟩

/-- **Lemma 2 (`lem:transport`), parts 1 and 2.** Let `P Qᵀ = I` with all row and column weights of
`P` and `Q` at most `m`.
1. `(Hx P, Hz Q)` is a CSS pair, all its row and column weights are at most `w m`, and both ranks,
   hence the logical dimension, are preserved.
2. `v` is a `Z`-logical of the new pair iff `P v` is one of the old pair, and `v = Qᵀ (P v)`;
   `v` is an `X`-logical of the new pair iff `Q v` is one of the old pair, and `v = Pᵀ (Q v)`. -/
theorem lem_transport {n mX mZ w m : ℕ}
    (Hx : Matrix (Fin mX) (Fin n) (ZMod 2)) (Hz : Matrix (Fin mZ) (Fin n) (ZMod 2))
    (P Q : Matrix (Fin n) (Fin n) (ZMod 2)) (hPQ : P * Qᵀ = 1) (hcomm : Hx * Hzᵀ = 0)
    (hxr : ∀ i, binWeight (fun t => Hx i t) ≤ w) (hxc : ∀ t, binWeight (fun i => Hx i t) ≤ w)
    (hzr : ∀ j, binWeight (fun t => Hz j t) ≤ w) (hzc : ∀ t, binWeight (fun j => Hz j t) ≤ w)
    (hPr : ∀ t, binWeight (fun u => P t u) ≤ m) (hPc : ∀ u, binWeight (fun t => P t u) ≤ m)
    (hQr : ∀ t, binWeight (fun u => Q t u) ≤ m) (hQc : ∀ u, binWeight (fun t => Q t u) ≤ m) :
    ((Hx * P) * (Hz * Q)ᵀ = 0 ∧
      (∀ i, binWeight (fun t => (Hx * P) i t) ≤ w * m) ∧
      (∀ t, binWeight (fun i => (Hx * P) i t) ≤ w * m) ∧
      (∀ j, binWeight (fun t => (Hz * Q) j t) ≤ w * m) ∧
      (∀ t, binWeight (fun j => (Hz * Q) j t) ≤ w * m) ∧
      Module.finrank (ZMod 2) (rowSpace (Hx * P)) = Module.finrank (ZMod 2) (rowSpace Hx) ∧
      Module.finrank (ZMod 2) (rowSpace (Hz * Q)) = Module.finrank (ZMod 2) (rowSpace Hz)) ∧
    (∀ v : Fin n → ZMod 2,
      (((Hx * P) *ᵥ v = 0 ∧ v ∉ rowSpace (Hz * Q)) ↔
        (Hx *ᵥ (P *ᵥ v) = 0 ∧ P *ᵥ v ∉ rowSpace Hz)) ∧ v = Qᵀ *ᵥ (P *ᵥ v) ∧
      (((Hz * Q) *ᵥ v = 0 ∧ v ∉ rowSpace (Hx * P)) ↔
        (Hz *ᵥ (Q *ᵥ v) = 0 ∧ Q *ᵥ v ∉ rowSpace Hx)) ∧ v = Pᵀ *ᵥ (Q *ᵥ v)) := by
  have hQP : Q * Pᵀ = 1 := by simpa using congrArg Matrix.transpose hPQ
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, finrank_rowSpace_mul Hx hPQ, finrank_rowSpace_mul Hz hQP⟩,
    fun v => ⟨zLogical_transport_iff Hx Hz hPQ v, ?_, xLogical_transport_iff Hx Hz hPQ v, ?_⟩⟩
  · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc P, hPQ, Matrix.one_mul, hcomm]
  · exact fun i => (binWeight_row_mul_le Hx P hPr i).trans (Nat.mul_le_mul_right _ (hxr i))
  · exact fun u => (binWeight_col_mul_le Hx P hxc u).trans
      ((Nat.mul_le_mul_right w (hPc u)).trans (Nat.mul_comm m w).le)
  · exact fun j => (binWeight_row_mul_le Hz Q hQr j).trans (Nat.mul_le_mul_right _ (hzr j))
  · exact fun u => (binWeight_col_mul_le Hz Q hzc u).trans
      ((Nat.mul_le_mul_right w (hQc u)).trans (Nat.mul_comm m w).le)
  · rw [Matrix.mulVec_mulVec, mul_eq_one_comm.mp hPQ, Matrix.one_mulVec]
  · rw [Matrix.mulVec_mulVec, mul_eq_one_comm.mp hQP, Matrix.one_mulVec]

/-- The transported pair has distance at least `d'` if every old logical is carried to a word of
weight at least `d'`. -/
theorem isLDPCCSSPair_transport {n mX mZ k w m d' : ℕ}
    (Hx : Matrix (Fin mX) (Fin n) (ZMod 2)) (Hz : Matrix (Fin mZ) (Fin n) (ZMod 2))
    (P Q : Matrix (Fin n) (Fin n) (ZMod 2)) (hPQ : P * Qᵀ = 1) (hcomm : Hx * Hzᵀ = 0)
    (hxr : ∀ i, binWeight (fun t => Hx i t) ≤ w) (hxc : ∀ t, binWeight (fun i => Hx i t) ≤ w)
    (hzr : ∀ j, binWeight (fun t => Hz j t) ≤ w) (hzc : ∀ t, binWeight (fun j => Hz j t) ≤ w)
    (hk : k + Module.finrank (ZMod 2) (rowSpace Hx) + Module.finrank (ZMod 2) (rowSpace Hz) ≤ n)
    (hPr : ∀ t, binWeight (fun u => P t u) ≤ m) (hPc : ∀ u, binWeight (fun t => P t u) ≤ m)
    (hQr : ∀ t, binWeight (fun u => Q t u) ≤ m) (hQc : ∀ u, binWeight (fun t => Q t u) ≤ m)
    (hZ : ∀ u, Hx *ᵥ u = 0 → u ∉ rowSpace Hz → d' ≤ binWeight (Qᵀ *ᵥ u))
    (hX : ∀ u, Hz *ᵥ u = 0 → u ∉ rowSpace Hx → d' ≤ binWeight (Pᵀ *ᵥ u)) :
    IsLDPCCSSPair (Hx * P) (Hz * Q) k d' (w * m) := by
  obtain ⟨⟨h0, h1, h2, h3, h4, h5, h6⟩, h7⟩ :=
    lem_transport Hx Hz P Q hPQ hcomm hxr hxc hzr hzc hPr hPc hQr hQc
  refine ⟨h0, h1, h2, h3, h4, by rw [h5, h6]; exact hk, fun v hv hnot => ?_, fun v hv hnot => ?_⟩
  · obtain ⟨hz, hback, _, _⟩ := h7 v
    obtain ⟨a, b⟩ := hz.mp ⟨hv, hnot⟩
    rw [hback]; exact hZ _ a b
  · obtain ⟨_, _, hx, hback⟩ := h7 v
    obtain ⟨a, b⟩ := hx.mp ⟨hv, hnot⟩
    rw [hback]; exact hX _ a b

open Classical in
/-- **Lemma 2 (`lem:transport`), part 3.** If fewer than `|ι|` pairs (old logical, `c`) give a
transported word of weight below `d'`, then for some `c` the pair `(Hx P_c, Hz Q_c)` is a
`(w m)`-LDPC CSS code of dimension at least `k` and distance at least `d'`. -/
theorem lem_transport_ensemble {n mX mZ k w m d' : ℕ} {ι : Type*} [Fintype ι]
    (Hx : Matrix (Fin mX) (Fin n) (ZMod 2)) (Hz : Matrix (Fin mZ) (Fin n) (ZMod 2))
    (P Q : ι → Matrix (Fin n) (Fin n) (ZMod 2)) (hPQ : ∀ c, P c * (Q c)ᵀ = 1)
    (hcomm : Hx * Hzᵀ = 0)
    (hxr : ∀ i, binWeight (fun t => Hx i t) ≤ w) (hxc : ∀ t, binWeight (fun i => Hx i t) ≤ w)
    (hzr : ∀ j, binWeight (fun t => Hz j t) ≤ w) (hzc : ∀ t, binWeight (fun j => Hz j t) ≤ w)
    (hk : k + Module.finrank (ZMod 2) (rowSpace Hx) + Module.finrank (ZMod 2) (rowSpace Hz) ≤ n)
    (hPr : ∀ c t, binWeight (fun u => P c t u) ≤ m) (hPc : ∀ c u, binWeight (fun t => P c t u) ≤ m)
    (hQr : ∀ c t, binWeight (fun u => Q c t u) ≤ m) (hQc : ∀ c u, binWeight (fun t => Q c t u) ≤ m)
    (hcount :
      (∑ u ∈ Finset.univ.filter (fun u : Fin n → ZMod 2 => Hx *ᵥ u = 0 ∧ u ∉ rowSpace Hz),
          (Finset.univ.filter fun c : ι => binWeight ((Q c)ᵀ *ᵥ u) < d').card) +
        (∑ u ∈ Finset.univ.filter (fun u : Fin n → ZMod 2 => Hz *ᵥ u = 0 ∧ u ∉ rowSpace Hx),
          (Finset.univ.filter fun c : ι => binWeight ((P c)ᵀ *ᵥ u) < d').card) <
        Fintype.card ι) :
    ∃ c, IsLDPCCSSPair (Hx * P c) (Hz * Q c) k d' (w * m) := by
  by_contra! hall
  let LZ := Finset.univ.filter (fun u : Fin n → ZMod 2 => Hx *ᵥ u = 0 ∧ u ∉ rowSpace Hz)
  let LX := Finset.univ.filter (fun u : Fin n → ZMod 2 => Hz *ᵥ u = 0 ∧ u ∉ rowSpace Hx)
  let badZ := LZ.biUnion fun u => Finset.univ.filter fun c : ι => binWeight ((Q c)ᵀ *ᵥ u) < d'
  let badX := LX.biUnion fun u => Finset.univ.filter fun c : ι => binWeight ((P c)ᵀ *ᵥ u) < d'
  have hcover : Finset.univ ⊆ badZ ∪ badX := by
    intro c _
    by_contra hc
    rw [Finset.mem_union, not_or] at hc
    refine hall c (isLDPCCSSPair_transport Hx Hz (P c) (Q c) (hPQ c) hcomm hxr hxc hzr hzc hk
      (hPr c) (hPc c) (hQr c) (hQc c) (fun u hu hnot => ?_) (fun u hu hnot => ?_))
    · by_contra hlt
      exact hc.1 (Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hnot⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_not_le hlt⟩⟩)
    · by_contra hlt
      exact hc.2 (Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hnot⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_not_le hlt⟩⟩)
  have h1 := Finset.card_le_card hcover
  rw [Finset.card_univ] at h1
  exact absurd (h1.trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le))) (Nat.not_le.mpr hcount)

variable {B m : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K]
  [FiniteDimensional (ZMod 2) K] [Algebra.IsSeparable (ZMod 2) K]

open Classical in
/-- **Theorem 1 (`thm:block-mixing`).** Under the counting criterion there is `a ∈ (Kˣ)^B` such that
multiplying block `i` by `a i` in the basis `b` on one side, and by `(a i)⁻¹` in the trace-dual basis
on the other, turns `(Hx, Hz)` into a `(w m)`-LDPC CSS code of length `B m`, dimension at least `k`
and distance at least `d`. `|K| = 2^m` holds by `card_of_binary_basis`, and
`|lightBinaryWords n d| = ∑_{i<d} C(n, i)` by `card_lightBinaryWords`. -/
theorem thm_block_mixing [Fintype K] {mX mZ k w d DZ DX SZ SX : ℕ}
    (b : Module.Basis (Fin m) (ZMod 2) K)
    (Hx : Matrix (Fin mX) (Fin (B * m)) (ZMod 2)) (Hz : Matrix (Fin mZ) (Fin (B * m)) (ZMod 2))
    (hcomm : Hx * Hzᵀ = 0)
    (hxr : ∀ i, binWeight (fun t => Hx i t) ≤ w) (hxc : ∀ t, binWeight (fun i => Hx i t) ≤ w)
    (hzr : ∀ j, binWeight (fun t => Hz j t) ≤ w) (hzc : ∀ t, binWeight (fun j => Hz j t) ≤ w)
    (hk : k + Module.finrank (ZMod 2) (rowSpace Hx) +
      Module.finrank (ZMod 2) (rowSpace Hz) ≤ B * m)
    (hDZ : 1 ≤ DZ) (hDX : 1 ≤ DX)
    (hshortZ : ∀ u : Fin (B * m) → ZMod 2, Hx *ᵥ u = 0 →
      (blockSupport (blockCoordinates b u)).card < DZ → u ∈ rowSpace Hz)
    (hshortX : ∀ u : Fin (B * m) → ZMod 2, Hz *ᵥ u = 0 →
      (blockSupport (blockCoordinates b.traceDual u)).card < DX → u ∈ rowSpace Hx)
    (hSZ : (shortBlockWords b (rowSpace Hz) DZ).card ≤ SZ)
    (hSX : (shortBlockWords b.traceDual (rowSpace Hx) DX).card ≤ SX)
    (hcount : (∑ i ∈ Finset.range d, (B * m).choose i) *
      (SZ * (2 ^ m) ^ (B + 1 - DZ) + SX * (2 ^ m) ^ (B + 1 - DX)) < (2 ^ m - 1) ^ B) :
    ∃ a : Fin B → Kˣ, IsLDPCCSSPair (Hx * scalarMatrix b a)
      (Hz * scalarMatrix b.traceDual fun i => (a i)⁻¹) k d (w * m) := by
  rw [← card_lightBinaryWords, ← card_of_binary_basis b] at hcount
  let q := Fintype.card K
  let light := lightBinaryWords (B * m) d
  let NZ := blockSpace b (LinearMap.ker Hx.mulVecLin)
  let NX := blockSpace b.traceDual (LinearMap.ker Hz.mulVecLin)
  let blocksZ := blockSpace b (rowSpace Hz)
  let blocksX := blockSpace b.traceDual (rowSpace Hx)
  let testZ := light.map (blockCoordinates b).toEquiv.toEmbedding
  let testX := light.map (blockCoordinates b.traceDual).toEquiv.toEmbedding
  let targetZ := Finset.univ.filter fun u => u ∈ NZ ∧ u ∉ blocksZ
  let targetX := Finset.univ.filter fun u => u ∈ NX ∧ u ∉ blocksX
  have hsZ : ∀ u ∈ NZ, (blockSupport u).card < DZ → u ∈ blocksZ := by
    intro u hu hs
    obtain ⟨v, rfl⟩ := (blockCoordinates b).surjective u
    exact (blockCoordinates_mem_blockSpace ..).mpr
      (hshortZ v ((blockCoordinates_mem_blockSpace ..).mp hu) hs)
  have hsX : ∀ u ∈ NX, (blockSupport u).card < DX → u ∈ blocksX := by
    intro u hu hs
    obtain ⟨v, rfl⟩ := (blockCoordinates b.traceDual).surjective u
    exact (blockCoordinates_mem_blockSpace ..).mpr
      (hshortX v ((blockCoordinates_mem_blockSpace ..).mp hu) hs)
  have hcZ : scalarExclusionCount testZ targetZ ≤ light.card * (SZ * q ^ (B + 1 - DZ)) := by
    refine (scalarExclusionCount_logical_le testZ NZ blocksZ hDZ hsZ).trans ?_
    rw [show testZ.card = light.card from Finset.card_map _]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hSZ)
  have hcX : scalarExclusionCount testX targetX ≤ light.card * (SX * q ^ (B + 1 - DX)) := by
    refine (scalarExclusionCount_logical_le testX NX blocksX hDX hsX).trans ?_
    rw [show testX.card = light.card from Finset.card_map _]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hSX)
  obtain ⟨a, haZ, haX⟩ := exists_reciprocal_scalars_avoiding testZ testX targetZ targetX (by
    rw [Fintype.card_fin]
    exact (Nat.add_le_add hcZ hcX).trans_lt (by rwa [← Nat.mul_add]))
  refine ⟨a, ?_⟩
  let P := scalarMatrix b a
  let Q := scalarMatrix b.traceDual fun i => (a i)⁻¹
  have hPQ : P * Qᵀ = 1 := scalarMatrix_mul_reciprocal_transpose b a
  have hQP : Q * Pᵀ = 1 := by simpa [P, Q] using congrArg Matrix.transpose hPQ
  let block (t : Fin (B * m)) := (finProdFinEquiv.symm t).1
  have hP t u (h : P t u ≠ 0) : block t = block u :=
    not_not.mp fun he => h (scalarMatrix_zero_of_ne_block b a t u he)
  have hQ t u (h : Q t u ≠ 0) : block t = block u :=
    not_not.mp fun he => h (scalarMatrix_zero_of_ne_block b.traceDual _ t u he)
  refine isLDPCCSSPair_transport Hx Hz P Q hPQ hcomm hxr hxc hzr hzc hk
    (binWeight_row_le_of_blocks block block_card P hP)
    (binWeight_col_le_of_blocks block block_card P hP)
    (binWeight_row_le_of_blocks block block_card Q hQ)
    (binWeight_col_le_of_blocks block block_card Q hQ) ?_ ?_
  · intro u hu hnot
    by_contra! hlt
    have hback : P *ᵥ (Qᵀ *ᵥ u) = u := by
      rw [Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec]
    have ht : blockCoordinates b (Qᵀ *ᵥ u) ∈ testZ :=
      Finset.mem_map.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
    apply haZ _ ht
    rw [← blockCoordinates_scalarMatrix_mulVec, ← show P = scalarMatrix b a from rfl, hback]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (blockCoordinates_mem_blockSpace ..).mpr hu,
      fun hn => hnot ((blockCoordinates_mem_blockSpace ..).mp hn)⟩
  · intro u hu hnot
    by_contra! hlt
    have hback : Q *ᵥ (Pᵀ *ᵥ u) = u := by
      rw [Matrix.mulVec_mulVec, hQP, Matrix.one_mulVec]
    have ht : blockCoordinates b.traceDual (Pᵀ *ᵥ u) ∈ testX :=
      Finset.mem_map.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
    apply haX _ ht
    rw [← blockCoordinates_scalarMatrix_mulVec, ← show Q = scalarMatrix b.traceDual _ from rfl,
      hback]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (blockCoordinates_mem_blockSpace ..).mpr hu,
      fun hn => hnot ((blockCoordinates_mem_blockSpace ..).mp hn)⟩

end InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.TransportStatements
