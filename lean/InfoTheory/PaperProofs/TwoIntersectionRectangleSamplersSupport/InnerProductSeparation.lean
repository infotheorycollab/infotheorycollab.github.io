import InfoTheory.PaperProofs.TwoIntersectionRectangleSamplersSupport.LowerLayer
import InfoTheory.PaperProofs.TwoIntersectionRectangleSamplersSupport.NisanWigderson
import InfoTheory.PaperProofs.TwoIntersectionRectangleSamplersSupport.SignedEncoding

/-! Theorem 3:
(a) Rank bound (from `SignedEncoding`), deterministic-to-sampler conversion `C_rect(M) ≤ D(M) + 1`,
    and conditional exponential separation under the log-rank conjecture against the `Θ(u)`
    promise-independent barrier at `(2u, u, u + 1)`.
(b) Explicit total `(2u, u, u + 1)` padded `IP_m` family (`m ≥ 3`, `u = 2^m`), exact rank `u - 1`,
    weighted `λ = 4/3` Lindsey discrepancy bound, `SBP(IP_m) ≥ log₂(4(u-5)/49)`, and
    `1 + log₂(4(u-5)/49) ≤ C_rect(IP_m) ≤ log₂ u + 1`. -/

namespace InfoTheory.PaperProofs.TwoIntersectionRectangleSamplers

open Finset
open scoped BigOperators Matrix

/-! ### Part (a): Deterministic-to-Sampler Conversion and Conditional Separation -/

/-- Any nonzero total Boolean matrix satisfies `C_rect(M) ≤ D(M) + 1` (Theorem 3(a)). -/
theorem rectangleCost_le_detCommCost_add_one {X Y : Type*} [Fintype X] [Fintype Y]
    (M : X → Y → Bool) (hne : ∃ x y, M x y = true) :
    rectangleCost (fun x y => M x y = true) (fun x y => M x y = false) ≤
      (detCommCost M : ℝ) + 1 := by
  classical
  -- First show `detCommCost M` is attained by some protocol (every finite M has a protocol)
  have hex : Set.Nonempty {c : ℕ | ∃ p : Protocol X Y c, Computes p M} := by
    let eX := Fintype.equivFin X
    let k := Nat.clog 2 (Fintype.card X + 1)
    have hlt : Fintype.card X < 2 ^ k := by
      have : Fintype.card X + 1 ≤ 2 ^ k := Nat.le_pow_clog (by norm_num) _
      omega
    refine ⟨k + 1, (Protocol.aliceSendBits k (fun x => (eX x).val) fun n =>
      Protocol.bob (fun y => if hn : n < Fintype.card X then M (eX.symm ⟨n, hn⟩) y else false)
        fun b => Protocol.done b), ?_⟩
    intro x y
    rw [Protocol.output_aliceSendBits k _ _ x y (lt_trans (eX x).isLt hlt)]
    simp [Protocol.output, Protocol.transcript, Protocol.leaf, (eX x).isLt]
  obtain ⟨p, hp⟩ := Nat.sInf_mem hex
  -- p is a 1-element public-coin SBP protocol with α = 1 and depth = detCommCost M
  have hsbp : IsSBP (fun x y => M x y = true) (fun x y => M x y = false)
      (pointLaw (0 : Fin 1)) (fun _ => p) 1 := by
    refine ⟨by norm_num, le_rfl, ?_, ?_⟩
    · intro x y hxy
      rw [eventProb_pointLaw]
      have hacc : p.accepts x y := by rw [Protocol.accepts]; exact (hp x y).trans hxy
      simp [hacc]
    · intro x y hxy
      rw [eventProb_pointLaw]
      have hnot : ¬ p.accepts x y := by
        rw [Protocol.accepts]
        have hout : p.leaf (p.transcript x y) = false := (hp x y).trans hxy
        simp [hout]
      simp [hnot]
  have hsbp_bdd : BddBelow {z : ℝ | ∃ (c n : ℕ) (P : ProbDist (Fin n))
      (q : Fin n → Protocol X Y c) (α : ℝ),
      IsSBP (fun x y => M x y = true) (fun x y => M x y = false) P q α ∧
        z = (c : ℝ) + log2 (1 / α)} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨c, _, _, _, α, h, rfl⟩
    have ht := thresholdCost_ge_one h.1 h.2.1
    unfold thresholdCost at ht
    linarith [Nat.cast_nonneg (α := ℝ) c]
  have hsbp_le : sbpCost (fun x y => M x y = true) (fun x y => M x y = false) ≤ (detCommCost M : ℝ) := by
    have h := csInf_le hsbp_bdd ⟨detCommCost M, 1, pointLaw 0, fun _ => p, 1, hsbp, rfl⟩
    have hlog1 : log2 (1 / (1 : ℝ)) = 0 := by simp [log2]
    unfold sbpCost
    linarith
  have hdisj : ∀ x y, M x y = true → ¬ M x y = false := by
    intro x y h1 h2; rw [h1] at h2; exact Bool.noConfusion h2
  have hequiv := (rectangle_sbp_equivalence (fun x y => M x y = true) (fun x y => M x y = false) hne hdisj).2
  linarith

/-- Theorem 3(a): Under the log-rank conjecture, every nonzero total `(2u, u, u + 1)` matrix
admits a tailored rectangle sampler of cost `≤ C (log₂(2u + 3))^c + 1`, whereas promise-independent
samplers cost `Θ(u)` in both orientations. -/
theorem total_vs_promise_conditional_separation
    {X Y : Type*} [Fintype X] [Fintype Y] {u : ℕ}
    {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hLRC : ∀ (N : X → Y → Bool),
      (detCommCost N : ℝ) ≤ C * (log2 (((boolMatrix N).rank : ℝ) + 2)) ^ c)
    (M : X → Y → Bool) (hne : ∃ x y, M x y = true)
    (S : X → Finset (Fin (2 * u))) (T : Y → Finset (Fin (2 * u)))
    (hrep : Represents M (2 * u) u (u + 1) S T) :
    rectangleCost (fun x y => M x y = true) (fun x y => M x y = false) ≤
      C * (log2 (2 * (u : ℝ) + 3)) ^ c + 1 := by
  have hrk : (boolMatrix M).rank ≤ 2 * u + 1 :=
    (total_intersection_rank M (Nat.lt_succ_self u) S T hrep).1
  have hD := hLRC M
  have hrect := rectangleCost_le_detCommCost_add_one M hne
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_mono : log2 (((boolMatrix M).rank : ℝ) + 2) ≤ log2 (2 * (u : ℝ) + 3) := by
    unfold log2
    apply div_le_div_of_nonneg_right _ hlog2.le
    apply Real.log_le_log (by positivity)
    have hrR : ((boolMatrix M).rank : ℝ) ≤ 2 * (u : ℝ) + 1 := by exact_mod_cast hrk
    linarith
  have hlog_nn : 0 ≤ log2 (((boolMatrix M).rank : ℝ) + 2) := by
    unfold log2
    exact div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (boolMatrix M).rank])) hlog2.le
  have hpow : (log2 (((boolMatrix M).rank : ℝ) + 2)) ^ c ≤ (log2 (2 * (u : ℝ) + 3)) ^ c :=
    Real.rpow_le_rpow hlog_nn hlog_mono hc.le
  nlinarith

/-- Linear promise-independent barrier on the HLS parameters `(2u, u, u + 1)` (Eq. `hls-promise-linear`). -/
theorem hls_promise_linear_barrier {c0 : ℝ} (hGW : GoosWatsonBound c0) :
    ∃ c₁ C₁ c₂ C₂ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧ 0 < c₂ ∧ 0 < C₂ ∧
      ∀ u : ℕ, 1 ≤ u →
        c₁ * (u : ℝ) ≤ upperLayerCost (2 * u) u (u + 1) ∧
        upperLayerCost (2 * u) u (u + 1) ≤ C₁ * (u : ℝ) ∧
        c₂ * (u : ℝ) ≤ lowerLayerCost (2 * u) u (u + 1) ∧
        lowerLayerCost (2 * u) u (u + 1) ≤ C₂ * (u : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  let cb : ℝ := min (min (1 / 2) (c0 / 16))
    (min (c0 * Real.log 2 / 8) (1 / (1 + 1 / Real.log 2)))
  have hcb_pos : 0 < cb := by
    have hc0 := hGW.1
    have h1 : 0 < c0 / 16 := by linarith
    have h2 : 0 < c0 * Real.log 2 / 8 := by positivity
    have h3 : 0 < 1 / (1 + 1 / Real.log 2) := by positivity
    exact lt_min (lt_min (by norm_num) h1) (lt_min h2 h3)
  refine ⟨cb * log2 (4 / 3), 1 + 2 / Real.log 2, c0 / 4, 4 + (8 * Real.log 4 + 2),
    mul_pos hcb_pos (div_pos (Real.log_pos (by norm_num)) hlog2),
    by positivity, by linarith [hGW.1], by positivity, ?_⟩
  intro u hu
  have hab : u < u + 1 := Nat.lt_succ_self u
  have hbd : u + 1 ≤ 2 * u := by omega
  have huR : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  have hub_cb := upper_layer_explicit (d := 2 * u) hab hbd
  have hlb_cb := (upper_layer_lower_bound hGW (d := 2 * u) hab hbd).2
  have hub_ca := lower_layer_explicit (d := 2 * u) hab hbd
  have hlb_ca := lower_layer_lower_bound hGW (d := 2 * u) hab hbd
  have hsub1 : ((u + 1 : ℕ) : ℝ) - (u : ℝ) = 1 := by push_cast; ring
  have hsub2 : ((2 * u : ℕ) : ℝ) - (u : ℝ) = (u : ℝ) := by push_cast; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Lower bound on C_b(2u, u, u+1): at u=1, 2u/(u+1)=1 so log2=0, use cb*1 ≥ cb*log2(4/3)*1; at u≥2, 2u/(u+1) ≥ 4/3
    rw [hsub1, div_one] at hlb_cb
    by_cases hu1 : u = 1
    · subst hu1
      have hlog43 : log2 (4 / 3 : ℝ) ≤ 1 := by
        unfold log2; rw [div_le_one hlog2]; exact Real.log_le_log (by norm_num) (by norm_num)
      have h0 : 0 ≤ ((1 + 1 : ℕ) : ℝ) * log2 (((2 * 1 : ℕ) : ℝ) / ((1 + 1 : ℕ) : ℝ)) := by
        simp [log2]
      push_cast at hlb_cb ⊢
      nlinarith
    · have hu2 : 2 ≤ u := by omega
      have hu2R : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu2
      have hratio : (4 / 3 : ℝ) ≤ ((2 * u : ℕ) : ℝ) / ((u + 1 : ℕ) : ℝ) := by
        push_cast
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]
        linarith
      have hlog_ge : log2 (4 / 3 : ℝ) ≤ log2 (((2 * u : ℕ) : ℝ) / ((u + 1 : ℕ) : ℝ)) := by
        unfold log2
        exact div_le_div_of_nonneg_right (Real.log_le_log (by norm_num) hratio) hlog2.le
      have hlog_pos : 0 ≤ log2 (4 / 3 : ℝ) := div_nonneg (Real.log_nonneg (by norm_num)) hlog2.le
      have hu_le : (u : ℝ) ≤ ((u + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hmul : (u : ℝ) * log2 (4 / 3 : ℝ) ≤
          ((u + 1 : ℕ) : ℝ) * log2 (((2 * u : ℕ) : ℝ) / ((u + 1 : ℕ) : ℝ)) :=
        mul_le_mul hu_le hlog_ge hlog_pos (by positivity)
      calc cb * log2 (4 / 3 : ℝ) * (u : ℝ)
          = cb * ((u : ℝ) * log2 (4 / 3 : ℝ)) := by ring
        _ ≤ cb * (1 + ((u + 1 : ℕ) : ℝ) * log2 (((2 * u : ℕ) : ℝ) / ((u + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left (by linarith) hcb_pos.le
        _ ≤ upperLayerCost (2 * u) u (u + 1) := hlb_cb
  · -- Upper bound on C_b(2u, u, u+1)
    have h1 : upperLayerCost (2 * u) u (u + 1) <
        1 + 2 * (((2 * u : ℕ) : ℝ) - (u : ℝ)) / ((((u + 1 : ℕ) : ℝ) - (u : ℝ)) * Real.log 2) :=
      lt_of_le_of_lt (hub_cb.1.trans hub_cb.2.1) hub_cb.2.2
    rw [hsub1, hsub2, one_mul] at h1
    have h2 : 2 * (u : ℝ) / Real.log 2 = (2 / Real.log 2) * (u : ℝ) := by ring
    nlinarith
  · -- Lower bound on C_a(2u, u, u+1)
    dsimp only at hlb_ca
    rw [hsub1, hsub2, div_one] at hlb_ca
    exact hlb_ca
  · -- Upper bound on C_a(2u, u, u+1)
    have h1 := hub_ca.1.trans hub_ca.2
    rw [hsub1, hsub2, div_one] at h1
    nlinarith

/-! ### Part (b): Total Padded `IP_m` Family and Weighted `λ = 4/3` Lindsey Bounds -/

section PaddedInnerProduct

/-- Binary vectors of length `m`. -/
abbrev BitVec (m : ℕ) := Fin m → Bool

/-- Walsh--Hadamard sign `(-1)^{⟨x, y⟩_2}` on `BitVec m × BitVec m`. -/
def ipSign {m : ℕ} (x y : BitVec m) : ℝ :=
  ∏ i : Fin m, if x i && y i then (-1 : ℝ) else 1

/-- Inner product modulo 2 on `BitVec m × BitVec m`. -/
def ipBool {m : ℕ} (x y : BitVec m) : Bool :=
  decide ((Finset.univ.filter fun i : Fin m => x i && y i).card % 2 = 1)

private lemma ipSign_eq_neg_one_pow {m : ℕ} (x y : BitVec m) :
    ipSign x y = (-1 : ℝ) ^ (Finset.univ.filter fun i : Fin m => x i && y i).card := by
  unfold ipSign
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

private lemma ipSign_eq_one_sub_two_ipBool {m : ℕ} (x y : BitVec m) :
    ipSign x y = 1 - 2 * boolEntry (ipBool x y) := by
  rw [ipSign_eq_neg_one_pow]
  unfold ipBool boolEntry
  set k := (Finset.univ.filter fun i : Fin m => x i && y i).card
  rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
  · have hmod : k % 2 = 0 := by omega
    simp only [hmod, Nat.zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte, mul_zero, sub_zero]
    rw [ht, ← two_mul, pow_mul]; norm_num
  · have hmod : k % 2 = 1 := by omega
    simp only [hmod, decide_true, ↓reduceIte, mul_one]
    rw [ht, pow_succ, pow_mul]; norm_num

/-- Walsh--Hadamard matrix `H_{xy} = (-1)^{⟨x, y⟩_2}`. -/
def hadamardMatrix (m : ℕ) : Matrix (BitVec m) (BitVec m) ℝ :=
  fun x y => ipSign x y

/-- Orthogonality `H * Hᵀ = 2^m • I`. -/
theorem hadamard_mul_transpose (m : ℕ) :
    hadamardMatrix m * (hadamardMatrix m)ᵀ = ((2 ^ m : ℕ) : ℝ) • (1 : Matrix (BitVec m) (BitVec m) ℝ) := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, hadamardMatrix, ipSign]
  have hprod (z : BitVec m) :
      (∏ i : Fin m, if x i && z i then (-1 : ℝ) else 1) *
        (∏ i : Fin m, if y i && z i then (-1 : ℝ) else 1) =
      ∏ i : Fin m, (if x i && z i then (-1 : ℝ) else 1) * (if y i && z i then (-1 : ℝ) else 1) := by
    rw [Finset.prod_mul_distrib]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (i : Fin m) (v : Bool) =>
    (if x i && v then (-1 : ℝ) else 1) * (if y i && v then (-1 : ℝ) else 1))]
  have hcoord (i : Fin m) :
      ∑ v : Bool, (if x i && v then (-1 : ℝ) else 1) * (if y i && v then (-1 : ℝ) else 1) =
        if x i = y i then 2 else 0 := by
    rw [Fintype.sum_bool]
    cases x i <;> cases y i <;> norm_num
  simp_rw [hcoord]
  by_cases hxy : x = y
  · subst hxy
    simp [Finset.prod_const]
  · simp only [hxy, ↓reduceIte, mul_zero]
    have hex : ∃ i : Fin m, x i ≠ y i := by
      by_contra hall
      push Not at hall
      exact hxy (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

/-- Sum of all entries of `H` equals `2^m`. -/
private lemma hadamard_total_sum (m : ℕ) :
    ∑ x : BitVec m, ∑ y : BitVec m, ipSign x y = (2 ^ m : ℝ) := by
  have hrow (x : BitVec m) :
      ∑ y : BitVec m, ipSign x y = if x = (fun _ => false) then (2 ^ m : ℝ) else 0 := by
    unfold ipSign
    rw [← Fintype.prod_sum (fun (i : Fin m) (v : Bool) => if x i && v then (-1 : ℝ) else 1)]
    have hcoord (i : Fin m) :
        ∑ v : Bool, (if x i && v then (-1 : ℝ) else 1) = if x i = false then 2 else 0 := by
      rw [Fintype.sum_bool]
      cases x i <;> norm_num
    simp_rw [hcoord]
    by_cases hx : x = (fun _ => false)
    · subst hx; simp [Finset.prod_const]
    · simp only [hx, ↓reduceIte]
      have hex : ∃ i : Fin m, x i ≠ false := by
        by_contra hall; push Not at hall; exact hx (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  simp_rw [hrow]
  rw [Finset.sum_ite_eq']
  simp

/-- Exact real rank `rank_ℝ(IP_m) = 2^m - 1` (for `m ≥ 1`). -/
theorem ipBool_rank (m : ℕ) :
    (boolMatrix (ipBool (m := m))).rank = 2 ^ m - 1 := by
  classical
  set u : ℕ := 2 ^ m
  have hu_pos : 0 < u := by positivity
  -- H has full rank u because H * ((1/u) • Hᵀ) = 1
  have hH_rank : (hadamardMatrix m).rank = u := by
    have hmul : hadamardMatrix m * (((u : ℝ)⁻¹) • (hadamardMatrix m)ᵀ) = 1 := by
      rw [Matrix.mul_smul, hadamard_mul_transpose, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    have hge : (1 : Matrix (BitVec m) (BitVec m) ℝ).rank ≤ (hadamardMatrix m).rank := by
      rw [← hmul]
      exact Matrix.rank_mul_le_left _ _
    have h1 : (1 : Matrix (BitVec m) (BitVec m) ℝ).rank = u := by
      rw [Matrix.rank_one, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hle : (hadamardMatrix m).rank ≤ u := by
      simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
        Matrix.rank_le_card_width (hadamardMatrix m)
    omega
  -- Lower bound: H = J - 2 * M, so u = rank(H) ≤ rank(J) + rank(M) ≤ 1 + rank(M)
  have hlb : u - 1 ≤ (boolMatrix (ipBool (m := m))).rank := by
    let J : Matrix (BitVec m) (BitVec m) ℝ := Matrix.of (fun _ _ => (1 : ℝ))
    have hEq : hadamardMatrix m = J + (-2 : ℝ) • boolMatrix (ipBool (m := m)) := by
      ext x y
      simp only [hadamardMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, J,
        Matrix.of_apply, boolMatrix, ipSign_eq_one_sub_two_ipBool]
      ring
    have hJ : J.rank ≤ 1 := by
      let U : Matrix (BitVec m) Unit ℝ := fun _ _ => 1
      let V : Matrix Unit (BitVec m) ℝ := fun _ _ => 1
      have h : J = U * V := by ext x y; rw [Matrix.mul_apply]; simp [J, U, V]
      rw [h]
      exact (Matrix.rank_mul_le_left U V).trans (by simpa using Matrix.rank_le_card_width U)
    have hsmul : ((-2 : ℝ) • boolMatrix (ipBool (m := m))).rank ≤ (boolMatrix (ipBool (m := m))).rank := by
      have hle : LinearMap.range ((-2 : ℝ) • boolMatrix (ipBool (m := m))).mulVecLin ≤
          LinearMap.range (boolMatrix (ipBool (m := m))).mulVecLin := by
        rintro v ⟨x, rfl⟩
        refine ⟨(-2 : ℝ) • x, ?_⟩
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec_smul, Matrix.smul_mulVec]
      exact Submodule.finrank_mono hle
    have hadd := rank_add_le J ((-2 : ℝ) • boolMatrix (ipBool (m := m)))
    rw [← hEq, hH_rank] at hadd
    omega
  -- Upper bound: row 0 is all zeros, so M factors through `{x : BitVec m // x ≠ 0}` of card u - 1
  have hub : (boolMatrix (ipBool (m := m))).rank ≤ u - 1 := by
    let zeroVec : BitVec m := fun _ => false
    let NZ := {x : BitVec m // x ≠ zeroVec}
    let U : Matrix (BitVec m) NZ ℝ := fun x z => if x = z.1 then 1 else 0
    let V : Matrix NZ (BitVec m) ℝ := fun z y => boolEntry (ipBool z.1 y)
    have hmul : boolMatrix (ipBool (m := m)) = U * V := by
      ext x y
      rw [Matrix.mul_apply]
      simp only [boolMatrix, U, V]
      by_cases hx : x = zeroVec
      · subst hx
        have hip0 : ipBool zeroVec y = false := by
          unfold ipBool zeroVec
          have : (Finset.univ.filter fun i : Fin m => false && y i) = ∅ := by ext i; simp
          simp [this]
        rw [hip0]
        simp only [boolEntry, Bool.false_eq_true, ↓reduceIte]
        symm
        apply Finset.sum_eq_zero
        intro z _
        simp [Ne.symm z.2]
      · rw [Finset.sum_eq_single ⟨x, hx⟩]
        · simp
        · intro z _ hne
          have : x ≠ z.1 := fun h => hne (Subtype.ext h.symm)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [hmul]
    have hcard : Fintype.card NZ = u - 1 := by
      have h1 : Fintype.card NZ = Fintype.card (BitVec m) - 1 := Fintype.card_subtype_compl _
      simpa [u, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h1
    exact (Matrix.rank_mul_le_left U V).trans (by simpa [hcard] using Matrix.rank_le_card_width U)
  omega

/-- Exact entry counts `#1(IP_m) = u(u-1)/2` and `#0(IP_m) = u(u+1)/2` (Eq. `ip-counts`). -/
theorem ipBool_entry_counts (m : ℕ) :
    let u : ℝ := (2 ^ m : ℝ)
    ((Finset.univ.filter fun p : BitVec m × BitVec m => ipBool p.1 p.2 = true).card : ℝ) =
      u * (u - 1) / 2 ∧
    ((Finset.univ.filter fun p : BitVec m × BitVec m => ipBool p.1 p.2 = false).card : ℝ) =
      u * (u + 1) / 2 := by
  dsimp only
  set u : ℝ := (2 ^ m : ℝ)
  set ones : ℝ := ((Finset.univ.filter fun p : BitVec m × BitVec m => ipBool p.1 p.2 = true).card : ℝ)
  set zeros : ℝ := ((Finset.univ.filter fun p : BitVec m × BitVec m => ipBool p.1 p.2 = false).card : ℝ)
  have hsum_ones : ∑ x : BitVec m, ∑ y : BitVec m, boolEntry (ipBool x y) = ones := by
    rw [← Fintype.sum_prod_type']
    dsimp [ones]
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    cases h : ipBool p.1 p.2 <;> simp [boolEntry, h]
  have htot : ones + zeros = u ^ 2 := by
    have hnat : (Finset.univ.filter fun p : BitVec m × BitVec m => ipBool p.1 p.2 = true).card +
        (Finset.univ.filter fun p : BitVec m × BitVec m => ipBool p.1 p.2 = false).card =
        Fintype.card (BitVec m × BitVec m) := by
      rw [← Finset.card_union_of_disjoint]
      · convert Finset.card_univ
        ext p; cases ipBool p.1 p.2 <;> simp
      · rw [Finset.disjoint_left]; intro p h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        rw [h1] at h2; exact Bool.noConfusion h2
    have hcard : Fintype.card (BitVec m × BitVec m) = (2 ^ m) ^ 2 := by
      simp [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, sq]
    rw [hcard] at hnat
    dsimp only [ones, zeros, u]
    exact_mod_cast hnat
  have hHsum := hadamard_total_sum m
  simp_rw [ipSign_eq_one_sub_two_ipBool, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at hHsum
  have hcard : (Fintype.card (BitVec m) : ℝ) = u := by
    simp [u, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [hcard, hsum_ones] at hHsum
  constructor <;> linarith

open Classical in
/-- Weighted `λ = 4/3` Lindsey discrepancy bound on any rectangle `R = A × B` (Eq. `weighted-lindsey`):
`#1(R) - (4/3) #0(R) ≤ (49/24) u`. -/
theorem weighted_lindsey_bound (m : ℕ) (R : Rectangle (BitVec m) (BitVec m)) :
    let u : ℝ := (2 ^ m : ℝ)
    let onesR : ℝ := ((Finset.univ.filter fun p : BitVec m × BitVec m =>
      Contains R p.1 p.2 ∧ ipBool p.1 p.2 = true).card : ℝ)
    let zerosR : ℝ := ((Finset.univ.filter fun p : BitVec m × BitVec m =>
      Contains R p.1 p.2 ∧ ipBool p.1 p.2 = false).card : ℝ)
    onesR - (4 / 3 : ℝ) * zerosR ≤ (49 / 24 : ℝ) * u := by
  dsimp only
  set u : ℝ := (2 ^ m : ℝ)
  set A := R.1
  set B := R.2
  have hu_pos : 0 < u := by positivity
  -- Express onesR - (4/3) zerosR = -(1/6)|A||B| - (7/6) ∑_{x ∈ A} ∑_{y ∈ B} H x y
  have hident :
      ((Finset.univ.filter fun p : BitVec m × BitVec m =>
        Contains R p.1 p.2 ∧ ipBool p.1 p.2 = true).card : ℝ) -
      (4 / 3 : ℝ) * ((Finset.univ.filter fun p : BitVec m × BitVec m =>
        Contains R p.1 p.2 ∧ ipBool p.1 p.2 = false).card : ℝ) =
      -(1 / 6 : ℝ) * (A.card : ℝ) * (B.card : ℝ) -
      (7 / 6 : ℝ) * ∑ x ∈ A, ∑ y ∈ B, ipSign x y := by
    have h1 : ((Finset.univ.filter fun p : BitVec m × BitVec m =>
        Contains R p.1 p.2 ∧ ipBool p.1 p.2 = true).card : ℝ) =
        ∑ x ∈ A, ∑ y ∈ B, boolEntry (ipBool x y) := by
      rw [← Finset.sum_product']
      have hfilt : (Finset.univ.filter fun p : BitVec m × BitVec m =>
          Contains R p.1 p.2 ∧ ipBool p.1 p.2 = true) =
          (A ×ˢ B).filter (fun p => ipBool p.1 p.2 = true) := by
        ext p
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product]
        simp [Contains, A, B]
      rw [hfilt, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p _; cases h : ipBool p.1 p.2 <;> simp [boolEntry, h]
    have h0 : ((Finset.univ.filter fun p : BitVec m × BitVec m =>
        Contains R p.1 p.2 ∧ ipBool p.1 p.2 = false).card : ℝ) =
        ∑ x ∈ A, ∑ y ∈ B, (1 - boolEntry (ipBool x y)) := by
      rw [← Finset.sum_product']
      have hfilt : (Finset.univ.filter fun p : BitVec m × BitVec m =>
          Contains R p.1 p.2 ∧ ipBool p.1 p.2 = false) =
          (A ×ˢ B).filter (fun p => ipBool p.1 p.2 = false) := by
        ext p
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product]
        simp [Contains, A, B]
      rw [hfilt, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p _; cases h : ipBool p.1 p.2 <;> simp [boolEntry, h]
    rw [h1, h0]
    simp_rw [ipSign_eq_one_sub_two_ipBool]
    have hAB : (∑ _x ∈ A, ∑ _y ∈ B, (1 : ℝ)) = (A.card : ℝ) * (B.card : ℝ) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [mul_assoc (-(1 / 6 : ℝ)), ← hAB]
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    ring
  rw [hident]
  -- Lindsey / Cauchy-Schwarz: (∑_{x ∈ A} ∑_{y ∈ B} H x y)^2 ≤ u * |A| * |B|
  have hCS : (∑ x ∈ A, ∑ y ∈ B, ipSign x y) ^ 2 ≤ u * (A.card : ℝ) * (B.card : ℝ) := by
    let f : BitVec m → ℝ := fun x => if x ∈ A then 1 else 0
    let g : BitVec m → ℝ := fun x => ∑ y ∈ B, ipSign x y
    have hfg : ∑ x ∈ A, ∑ y ∈ B, ipSign x y = ∑ x : BitVec m, f x * g x := by
      have h1 : ∑ x : BitVec m, f x * g x = ∑ x : BitVec m, if x ∈ A then g x else 0 :=
        Finset.sum_congr rfl fun x _ => by by_cases hx : x ∈ A <;> simp [f, hx]
      rw [h1, ← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun x : BitVec m => x ∈ A) = A := by ext x; simp
      rw [hfilt]
    rw [hfg]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
    have hf2 : ∑ x : BitVec m, (f x) ^ 2 = (A.card : ℝ) := by
      have : ∀ x : BitVec m, (f x) ^ 2 = if x ∈ A then (1 : ℝ) else 0 := fun x => by
        by_cases hx : x ∈ A <;> simp [f, hx]
      simp_rw [this, ← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun x : BitVec m => x ∈ A) = A := by ext x; simp
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hg2 : ∑ x : BitVec m, (g x) ^ 2 = u * (B.card : ℝ) := by
      have hsq (x : BitVec m) : (g x) ^ 2 = ∑ y₁ ∈ B, ∑ y₂ ∈ B, ipSign x y₁ * ipSign x y₂ := by
        dsimp [g]; rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      simp_rw [hsq]
      rw [Finset.sum_comm]
      have hswap : ∀ y₁ ∈ B, ∑ x : BitVec m, ∑ y₂ ∈ B, ipSign x y₁ * ipSign x y₂ =
          ∑ y₂ ∈ B, ∑ x : BitVec m, ipSign x y₁ * ipSign x y₂ := fun _ _ => Finset.sum_comm
      rw [Finset.sum_congr rfl hswap]
      have horth (y₁ y₂ : BitVec m) :
          ∑ x : BitVec m, ipSign x y₁ * ipSign x y₂ = if y₁ = y₂ then u else 0 := by
        have hsymm (x y : BitVec m) : ipSign x y = ipSign y x := by
          unfold ipSign; apply Finset.prod_congr rfl; intro i _; rw [Bool.and_comm]
        have h := congrFun (congrFun (hadamard_mul_transpose m) y₁) y₂
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul, hadamardMatrix, Nat.cast_pow, Nat.cast_ofNat] at h
        simp_rw [hsymm _ y₁, hsymm _ y₂]
        simpa [u] using h
      simp_rw [horth]
      have hinner (y₁ : BitVec m) (hy₁ : y₁ ∈ B) :
          ∑ y₂ ∈ B, (if y₁ = y₂ then u else 0) = u := by
        rw [Finset.sum_ite_eq B y₁ (fun _ => u), ite_eq_left hy₁]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hf2, hg2] at hcs
    linarith
  -- Complete the square: -(1/6) z^2 + (7/6) √u z ≤ (49/24) u where z = √(|A||B|)
  set z : ℝ := Real.sqrt ((A.card : ℝ) * (B.card : ℝ))
  have hz_sq : z ^ 2 = (A.card : ℝ) * (B.card : ℝ) := Real.sq_sqrt (by positivity)
  have hneg_le : -(∑ x ∈ A, ∑ y ∈ B, ipSign x y) ≤ Real.sqrt u * z := by
    have h1 : (-(∑ x ∈ A, ∑ y ∈ B, ipSign x y)) ^ 2 ≤ (Real.sqrt u * z) ^ 2 := by
      rw [neg_sq, mul_pow, Real.sq_sqrt hu_pos.le, hz_sq]
      linarith
    exact le_of_sq_le_sq h1 (by positivity)
  have hquad : -(1 / 6 : ℝ) * z ^ 2 + (7 / 6 : ℝ) * (Real.sqrt u * z) ≤ (49 / 24 : ℝ) * u := by
    have hsq_nn : 0 ≤ (z - (7 / 2 : ℝ) * Real.sqrt u) ^ 2 := sq_nonneg _
    have hu_sq : (Real.sqrt u) ^ 2 = u := Real.sq_sqrt hu_pos.le
    nlinarith
  linarith [hz_sq, hneg_le, hquad]

/-- Explicit total `(2u, u, u + 1)` representation of `IP_m` (Theorem 3(b)). -/
theorem padded_ip_total_representation (m : ℕ) :
    ∃ (S T : BitVec m → Finset (Fin (2 * 2 ^ m))),
      Represents (ipBool (m := m)) (2 * 2 ^ m) (2 ^ m) (2 ^ m + 1) S T := by
  classical
  set u : ℕ := 2 ^ m
  let I := BitVec m ⊕ Fin u
  have hcardI : Fintype.card I = 2 * u := by
    simp [I, Fintype.card_sum, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, u, two_mul]
  let e : Fin (2 * u) ≃ I := (Fintype.equivFinOfCardEq hcardI).symm
  let S : BitVec m → Finset (Fin (2 * u)) := fun x =>
    Finset.univ.filter fun k => match e k with
      | Sum.inl z => z = x
      | Sum.inr _ => True
  let T : BitVec m → Finset (Fin (2 * u)) := fun y =>
    Finset.univ.filter fun k => match e k with
      | Sum.inl z => ipBool z y = true
      | Sum.inr _ => True
  refine ⟨S, T, fun x y => ?_⟩
  have hcard_inter : (S x ∩ T y).card =
      (Finset.univ.filter fun i : I => match i with
        | Sum.inl z => z = x ∧ ipBool z y = true
        | Sum.inr _ => True).card := by
    refine Finset.card_bij (fun k _ => e k) ?_ ?_ ?_
    · intro k hk
      simp only [S, T, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      cases he : e k with
      | inl z => rw [he] at hk; exact hk
      | inr j => trivial
    · intro k₁ _ k₂ _ h; exact e.injective h
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨e.symm i, ?_, e.apply_symm_apply i⟩
      simp only [S, T, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        e.apply_symm_apply]
      cases i with
      | inl z => exact hi
      | inr j => exact ⟨trivial, trivial⟩
  rw [hcard_inter]
  have hsplit : (Finset.univ.filter fun i : I => match i with
      | Sum.inl z => z = x ∧ ipBool z y = true
      | Sum.inr _ => True) =
      (Finset.univ.filter fun z : BitVec m => z = x ∧ ipBool z y = true).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      (Finset.univ : Finset (Fin u)).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext i
    cases i with
    | inl z => simp
    | inr j => simp
  rw [hsplit, Finset.card_union_of_disjoint]
  · rw [Finset.card_map, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    cases hxy : ipBool x y
    · have hemp : (Finset.univ.filter fun z : BitVec m => z = x ∧ ipBool z y = true) = ∅ := by
        ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨rfl, ht⟩; rw [hxy] at ht; exact Bool.false_ne_true ht
      rw [hemp, Finset.card_empty, zero_add]
      rfl
    · have hsing : (Finset.univ.filter fun z : BitVec m => z = x ∧ ipBool z y = true) = {x} := by
        ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨And.left, fun hz => ⟨hz, hz ▸ hxy⟩⟩
      rw [hsing, Finset.card_singleton, add_comm]
      rfl
  · rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at h1 h2
    obtain ⟨_, _, rfl⟩ := h1
    obtain ⟨_, _, h⟩ := h2
    exact Sum.inl_ne_inr h.symm

/-- Theorem 3(b): Sharp `SBP(IP_m)` and `C_rect(IP_m)` bounds via weighted `λ = 4/3` Lindsey
discrepancy for all `m ≥ 3` (`u = 2^m ≥ 8`). -/
theorem padded_ip_sharp_bounds {m : ℕ} (hm : 3 ≤ m) :
    let u : ℝ := (2 ^ m : ℝ)
    let yes : BitVec m → BitVec m → Prop := fun x y => ipBool x y = true
    let no : BitVec m → BitVec m → Prop := fun x y => ipBool x y = false
    log2 (4 * (u - 5) / 49) ≤ sbpCost yes no ∧
      1 + log2 (4 * (u - 5) / 49) ≤ rectangleCost yes no ∧
      rectangleCost yes no ≤ log2 u + 1 := by
  classical
  dsimp only
  set uN : ℕ := 2 ^ m
  set u : ℝ := (2 ^ m : ℝ)
  set yes : BitVec m → BitVec m → Prop := fun x y => ipBool x y = true
  set no : BitVec m → BitVec m → Prop := fun x y => ipBool x y = false
  have hu_ge8 : (8 : ℝ) ≤ u := by
    have : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    have hR : ((2 ^ 3 : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at hR; linarith
  have hu_pos : 0 < u := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- Nonemptiness of yes (e.g. x = y = (1, 0, ..., 0))
  have hne : ∃ x y : BitVec m, yes x y := by
    let e0 : BitVec m := fun i => decide (i.val = 0)
    refine ⟨e0, e0, ?_⟩
    dsimp [yes, ipBool]
    have hfilt : (Finset.univ.filter fun i : Fin m => e0 i && e0 i) = {⟨0, by omega⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, e0]
      constructor
      · intro h; simp only [Bool.and_self, decide_eq_true_eq] at h; exact Fin.ext h
      · intro h; subst h; simp
    rw [hfilt, Finset.card_singleton]; rfl
  have hdisj : ∀ x y, yes x y → ¬ no x y := by
    intro x y h1 h2; dsimp [yes, no] at h1 h2; rw [h1] at h2; exact Bool.noConfusion h2
  -- Key weighted-Lindsey bound for any rectangle sampler (P, α): 4(u-5)/49 ≤ 1/α
  have hrect_lb (P : ProbDist (Rectangle (BitVec m) (BitVec m))) (α : ℝ)
      (hS : IsSampler yes no P α) :
      4 * (u - 5) / 49 ≤ 1 / α := by
    obtain ⟨hα, _, hyes, hno⟩ := hS
    -- Expectation of (#1(R) - (4/3)#0(R)) is ≤ (49/24) u
    have hub :
        ∑ R : Rectangle (BitVec m) (BitVec m), P.pmf R *
          (((Finset.univ.filter fun p : BitVec m × BitVec m =>
              Contains R p.1 p.2 ∧ ipBool p.1 p.2 = true).card : ℝ) -
            (4 / 3 : ℝ) * ((Finset.univ.filter fun p : BitVec m × BitVec m =>
              Contains R p.1 p.2 ∧ ipBool p.1 p.2 = false).card : ℝ)) ≤ (49 / 24 : ℝ) * u := by
      calc _ ≤ ∑ R : Rectangle (BitVec m) (BitVec m), P.pmf R * ((49 / 24 : ℝ) * u) :=
            Finset.sum_le_sum fun R _ => mul_le_mul_of_nonneg_left (weighted_lindsey_bound m R) (P.nonneg R)
        _ = (49 / 24 : ℝ) * u := by rw [← Finset.sum_mul, P.sum_one, one_mul]
    -- Rewrite LHS as ∑_{p : M p = true} acceptance P p - (4/3) ∑_{p : M p = false} acceptance P p
    have hlhs :
        ∑ R : Rectangle (BitVec m) (BitVec m), P.pmf R *
          (((Finset.univ.filter fun p : BitVec m × BitVec m =>
              Contains R p.1 p.2 ∧ ipBool p.1 p.2 = true).card : ℝ) -
            (4 / 3 : ℝ) * ((Finset.univ.filter fun p : BitVec m × BitVec m =>
              Contains R p.1 p.2 ∧ ipBool p.1 p.2 = false).card : ℝ)) =
        (∑ p ∈ Finset.univ.filter (fun p : BitVec m × BitVec m => ipBool p.1 p.2 = true),
          acceptance P p.1 p.2) -
        (4 / 3 : ℝ) * (∑ p ∈ Finset.univ.filter (fun p : BitVec m × BitVec m => ipBool p.1 p.2 = false),
          acceptance P p.1 p.2) := by
      have hterm (b : Bool) :
          ∑ R : Rectangle (BitVec m) (BitVec m), P.pmf R *
            ((Finset.univ.filter fun p : BitVec m × BitVec m =>
              Contains R p.1 p.2 ∧ ipBool p.1 p.2 = b).card : ℝ) =
          ∑ p ∈ Finset.univ.filter (fun p : BitVec m × BitVec m => ipBool p.1 p.2 = b),
            acceptance P p.1 p.2 := by
        have hcard (R : Rectangle (BitVec m) (BitVec m)) :
            ((Finset.univ.filter fun p : BitVec m × BitVec m =>
              Contains R p.1 p.2 ∧ ipBool p.1 p.2 = b).card : ℝ) =
            ∑ p ∈ Finset.univ.filter (fun p : BitVec m × BitVec m => ipBool p.1 p.2 = b),
              if Contains R p.1 p.2 then (1 : ℝ) else 0 := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 2; ext p; simp [and_comm]
        simp_rw [hcard, Finset.mul_sum]
        rw [Finset.sum_comm]
        rfl
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [hterm true]
      congr 1
      have hpull : ∑ R : Rectangle (BitVec m) (BitVec m),
          P.pmf R * ((4 / 3 : ℝ) * ((Finset.univ.filter fun p : BitVec m × BitVec m =>
            Contains R p.1 p.2 ∧ ipBool p.1 p.2 = false).card : ℝ)) =
          (4 / 3 : ℝ) * ∑ R : Rectangle (BitVec m) (BitVec m),
            P.pmf R * ((Finset.univ.filter fun p : BitVec m × BitVec m =>
              Contains R p.1 p.2 ∧ ipBool p.1 p.2 = false).card : ℝ) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro R _; ring
      rw [hpull, hterm false]
    have hcounts := ipBool_entry_counts m
    have h1_lb : α * (u * (u - 1) / 2) ≤
        ∑ p ∈ Finset.univ.filter (fun p : BitVec m × BitVec m => ipBool p.1 p.2 = true),
          acceptance P p.1 p.2 := by
      calc α * (u * (u - 1) / 2)
          = ((Finset.univ.filter fun p : BitVec m × BitVec m => ipBool p.1 p.2 = true).card : ℝ) * α := by
            rw [hcounts.1]; ring
        _ = ∑ _p ∈ Finset.univ.filter (fun p : BitVec m × BitVec m => ipBool p.1 p.2 = true), α := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun p hp => hyes p.1 p.2 (Finset.mem_filter.mp hp).2
    have h0_ub :
        ∑ p ∈ Finset.univ.filter (fun p : BitVec m × BitVec m => ipBool p.1 p.2 = false),
          acceptance P p.1 p.2 ≤ (α / 2) * (u * (u + 1) / 2) := by
      calc _ ≤ ∑ _p ∈ Finset.univ.filter (fun p : BitVec m × BitVec m => ipBool p.1 p.2 = false), (α / 2) :=
            Finset.sum_le_sum fun p hp => hno p.1 p.2 (Finset.mem_filter.mp hp).2
        _ = ((Finset.univ.filter fun p : BitVec m × BitVec m => ipBool p.1 p.2 = false).card : ℝ) * (α / 2) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ = (α / 2) * (u * (u + 1) / 2) := by rw [hcounts.2]; ring
    have hineq : α * u * (u - 5) / 6 ≤ (49 / 24 : ℝ) * u := by
      have hcomb : α * (u * (u - 1) / 2) - (4 / 3 : ℝ) * ((α / 2) * (u * (u + 1) / 2)) =
          α * u * (u - 5) / 6 := by ring
      linarith [hlhs, hub, h1_lb, h0_ub, hcomb]
    rw [div_le_div_iff₀ (by norm_num) hα]
    have : 4 * (u - 5) * α * u ≤ 49 * u := by linarith
    nlinarith
  -- Part 2: rectangleCost lower bound
  have hcrect_lb : 1 + log2 (4 * (u - 5) / 49) ≤ rectangleCost yes no := by
    unfold rectangleCost
    apply le_csInf
    · obtain ⟨P, α, h⟩ := sampler_of_disjoint yes no hne hdisj
      exact ⟨thresholdCost α, P, α, h, rfl⟩
    · rintro _ ⟨P, α, hS, rfl⟩
      unfold thresholdCost log2
      have hlb := hrect_lb P α hS
      have hln := Real.log_le_log (show (0 : ℝ) < 4 * (u - 5) / 49 by linarith) hlb
      have hdiv := div_le_div_of_nonneg_right hln hlog2.le
      linarith
  -- Part 1: sbpCost lower bound (directly from Proposition 1: C_rect ≤ SBP + 1!)
  have hsbp_lb : log2 (4 * (u - 5) / 49) ≤ sbpCost yes no := by
    have heq := (rectangle_sbp_equivalence yes no hne hdisj).2
    linarith
  -- Part 3: rectangleCost upper bound ≤ log2 u + 1
  have hcrect_ub : rectangleCost yes no ≤ log2 u + 1 := by
    let f : BitVec m → Rectangle (BitVec m) (BitVec m) := fun z =>
      ({z}, Finset.univ.filter fun y : BitVec m => ipBool z y = true)
    let P : ProbDist (Rectangle (BitVec m) (BitVec m)) := ProbDist.uniform.map f
    have hα_pos : 0 < 1 / u := by positivity
    have hα_le1 : 1 / u ≤ 1 := by rw [div_le_one hu_pos]; linarith
    have hS : IsSampler yes no P (1 / u) := by
      refine ⟨hα_pos, hα_le1, ?_, ?_⟩
      · intro x y hxy
        unfold acceptance P
        rw [eventProb_map]
        have hcongr (z : BitVec m) : Contains (f z) x y ↔ z = x := by
          simp only [Contains, f, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.1.symm, fun hz => ⟨hz.symm, hz ▸ hxy⟩⟩
        rw [eventProb_congr _ hcongr, eventProb_uniform]
        have hfilt : Finset.univ.filter (fun z : BitVec m => z = x) = {x} := by ext z; simp
        rw [hfilt, Finset.card_singleton, Nat.cast_one]
        simp [u, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      · intro x y hxy
        unfold acceptance P
        rw [eventProb_map]
        have hcongr (z : BitVec m) : Contains (f z) x y ↔ False := by
          simp only [Contains, f, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
            true_and, iff_false]
          rintro ⟨rfl, ht⟩
          dsimp [no] at hxy
          rw [hxy] at ht
          exact Bool.false_ne_true ht
        rw [eventProb_congr _ hcongr]
        simpa [eventProb] using (show 0 ≤ (1 / u) / 2 by positivity)
    have hle := rectangleCost_le hS
    unfold thresholdCost at hle
    rw [one_div_one_div] at hle
    linarith
  exact ⟨hsbp_lb, hcrect_lb, hcrect_ub⟩

end PaddedInnerProduct

end InfoTheory.PaperProofs.TwoIntersectionRectangleSamplers
