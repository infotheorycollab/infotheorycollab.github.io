import InfoTheory.PaperProofs.QuantumRateDistortionNonadditivitySupport.NearBellThm
import InfoTheory.Bridge.RateDistortion

/-!
# Measure-and-prepare achievability for the maximally mixed qubit

Measuring each qubit in the computational basis and then running a classical rate–distortion
code for the uniform bit source with Hamming distortion gives a valid unassisted quantum code.
Its per-copy entanglement fidelity is `(1 - δᵢ)/2`, so distortion `δ` translates into
entanglement-fidelity distortion `(1 + δ)/2`.  With Shannon's rate–distortion theorem (proved in
`InfoTheory.Bridge.RateDistortion`) and the test channel `BSC(δ)` this gives
`R_Q(I/2, D) ≤ 1 - h(2D - 1)` for `1/2 < D ≤ 3/4`.

To obtain a convergent distortion sequence the decoder outputs, with probability `θₙ`, the
bitwise complement of the decoded string; `θₙ` is tuned so that the distortion equals `D`
exactly for all large `n`.
-/

noncomputable section

namespace InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity

open Matrix Filter Topology Real
open scoped Matrix ComplexOrder ComplexConjugate BigOperators

/-! ### Rank-one Kraus operators -/

section RankOne

variable {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ]

/-- The rank-one operator `c |φ⟩⟨x|`. -/
def rk1 (φ : β) (x : α) (c : ℂ) : Matrix β α ℂ :=
  Matrix.of fun r s => if r = φ ∧ s = x then c else 0

theorem rk1_mul (φ : γ) (y y' : β) (x : α) (c c' : ℂ) :
    rk1 φ y c * rk1 y' x c' = rk1 φ x (if y' = y then c * c' else 0) := by
  ext r s
  simp only [rk1, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single y]
  · by_cases hr : r = φ <;> by_cases hs : s = x <;> by_cases hy : y' = y
    · simp [hr, hs, hy]
    · have hy' : ¬ y = y' := fun h => hy h.symm
      simp [hr, hs, hy, hy']
    all_goals simp [hr, hs]
  · intro t _ ht; simp [ht]
  · simp

theorem rk1_tp {n : ℕ} (φ : Fin n → β) (x : Fin n → α) (c : Fin n → ℂ)
    (h : ∀ s, ∑ J, (if x J = s then star (c J) * c J else 0) = 1) :
    ∑ J, (rk1 (φ J) (x J) (c J))ᴴ * rk1 (φ J) (x J) (c J) = 1 := by
  ext s s'
  rw [Matrix.sum_apply]
  have e : ∀ J, ((rk1 (φ J) (x J) (c J))ᴴ * rk1 (φ J) (x J) (c J)) s s' =
      if s = x J ∧ s' = x J then star (c J) * c J else 0 := by
    intro J
    simp only [Matrix.mul_apply, conjTranspose_apply, rk1, Matrix.of_apply]
    rw [Finset.sum_eq_single (φ J)]
    · by_cases h1 : s = x J <;> by_cases h2 : s' = x J <;> simp [h1, h2]
    · intro t _ ht; simp [ht]
    · simp
  simp only [e]
  by_cases hss : s = s'
  · subst hss
    rw [Matrix.one_apply_eq, ← h s]
    refine Finset.sum_congr rfl fun J _ => ?_
    by_cases hx : x J = s
    · rw [if_pos ⟨hx.symm, hx.symm⟩, if_pos hx]
    · rw [if_neg (fun h => hx h.1.symm), if_neg hx]
  · rw [Matrix.one_apply_ne hss]
    refine Finset.sum_eq_zero fun J _ => ?_
    rw [if_neg]
    rintro ⟨h1, h2⟩; exact hss (h1.trans h2.symm)

/-- The output state of a channel all of whose Kraus operators are rank one. -/
theorem omega_rk1 {k : ℕ} (W : (Fin k → α) → ℝ) (hW : ∀ f, 0 ≤ W f)
    (N : KChan (Fin k → α) (Fin k → α)) (φ x : Fin N.n → (Fin k → α)) (c : Fin N.n → ℂ)
    (hK : ∀ J, N.K J = rk1 (φ J) (x J) (c J)) (f g f' g' : Fin k → α) :
    omega W N (f, g) (f', g') = ∑ J, if g = φ J ∧ f = x J ∧ g' = φ J ∧ f' = x J then
      ((W (x J) * ‖c J‖ ^ 2 : ℝ) : ℂ) else 0 := by
  unfold omega
  simp only [Matrix.of_apply]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [hK J]
  simp only [rk1, Matrix.of_apply]
  by_cases h1 : g = φ J
  · by_cases h2 : f = x J
    · by_cases h3 : g' = φ J
      · by_cases h4 : f' = x J
        · subst h1 h2 h3 h4
          simp only [and_self, ite_true]
          have hs : ((Real.sqrt (W (x J)) : ℂ) * Real.sqrt (W (x J))) = W (x J) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hW _)]
          have hsr : star ((Real.sqrt (W (x J)) : ℂ)) = Real.sqrt (W (x J)) := by
            rw [Complex.star_def, Complex.conj_ofReal]
          rw [star_mul', hsr, Complex.ofReal_mul, normSq_eq_mul_star]
          linear_combination (c J * star (c J)) * hs
        · simp [h4]
      · simp [h3]
    · simp [h2]
  · simp [h1]

/-- Per-copy entanglement fidelity of a rank-one (classical) channel. -/
theorem copyFid_rk1 (w : α → ℝ) (hw0 : ∀ a, 0 ≤ w a) {k : ℕ}
    (N : KChan (Fin k → α) (Fin k → α)) (φ x : Fin N.n → (Fin k → α)) (c : Fin N.n → ℂ)
    (hK : ∀ J, N.K J = rk1 (φ J) (x J) (c J)) (i : Fin k) :
    copyFid w (omega (prodW w k) N) i =
      ∑ J, prodW w k (x J) * ‖c J‖ ^ 2 * (if φ J i = x J i then w (x J i) else 0) := by
  have hW := prodW_nonneg hw0 k
  unfold copyFid
  simp only [omega_rk1 (prodW w k) hW N φ x c hK, Finset.mul_sum, Finset.sum_mul]
  have hterm : ∀ J, ∑ f : Fin k → α, ∑ g : Fin k → α, ∑ a : α,
      star (psi w (f i) (g i)) * (if g = φ J ∧ f = x J ∧ Function.update g i a = φ J ∧
        Function.update f i a = x J then ((prodW w k (x J) * ‖c J‖ ^ 2 : ℝ) : ℂ) else 0) *
        psi w a a =
      ((prodW w k (x J) * ‖c J‖ ^ 2 * (if φ J i = x J i then w (x J i) else 0) : ℝ) : ℂ) := by
    intro J
    rw [Finset.sum_eq_single (x J)]
    · rw [Finset.sum_eq_single (φ J)]
      · rw [Finset.sum_eq_single (x J i)]
        · simp only [Function.update_eq_self, and_true, true_and, Function.update_eq_self_iff]
          by_cases hφ : φ J i = x J i
          · rw [hφ]
            simp only [psi, ite_true]
            have hs : ((Real.sqrt (w (x J i)) : ℂ) * Real.sqrt (w (x J i))) = w (x J i) := by
              rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hw0 _)]
            have hsr : star ((Real.sqrt (w (x J i)) : ℂ)) = Real.sqrt (w (x J i)) := by
              rw [Complex.star_def, Complex.conj_ofReal]
            rw [hsr]
            push_cast
            linear_combination ((prodW w k (x J) : ℂ) * ((‖c J‖ : ℂ) ^ 2)) * hs
          · have hφ' : ¬ x J i = φ J i := fun h => hφ h.symm
            simp [hφ', hφ]
        · intro a _ ha
          have : ¬ Function.update (x J) i a = x J := by
            rw [Function.update_eq_self_iff]; exact ha
          simp [this]
        · simp
      · intro g _ hg; simp [hg]
      · simp
    · intro f _ hf
      refine Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun a _ => ?_
      simp [hf]
    · simp
  have hswap : ∀ (T : (Fin k → α) → (Fin k → α) → α → Fin N.n → ℂ),
      ∑ f, ∑ g, ∑ a, ∑ J, T f g a J = ∑ J, ∑ f, ∑ g, ∑ a, T f g a J := by
    intro T
    calc ∑ f, ∑ g, ∑ a, ∑ J, T f g a J = ∑ f, ∑ g, ∑ J, ∑ a, T f g a J :=
          Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => Finset.sum_comm
      _ = ∑ f, ∑ J, ∑ g, ∑ a, T f g a J := Finset.sum_congr rfl fun f _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hswap]
  simp only [hterm]
  rw [Complex.re_sum]
  simp only [Complex.ofReal_re]

end RankOne

/-! ### The measure-and-prepare code -/

section Codes

/-- Bit complement on `Fin 2`. -/
def bflip (b : Fin 2) : Fin 2 := if b = 0 then 1 else 0

theorem bflip_eq_iff (b y : Fin 2) : bflip b = y ↔ ¬ b = y := by
  fin_cases b <;> fin_cases y <;> decide

theorem cstar_sqrt {t : ℝ} (ht : 0 ≤ t) : star (Real.sqrt t : ℂ) * Real.sqrt t = t := by
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt ht]

theorem norm_sqrt_sq {t : ℝ} (ht : 0 ≤ t) : ‖(Real.sqrt t : ℂ)‖ ^ 2 = t := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt ht]

variable {n M : ℕ}

/-- The `k`-th basis string. -/
def encX (n : ℕ) (k : Fin (Fintype.card (Fin n → Fin 2))) : Fin n → Fin 2 :=
  (Fintype.equivFin (Fin n → Fin 2)).symm k

/-- Decoder branch `j = (b, m)`: output `g m` (`b = 0`) or its complement (`b = 1`). -/
def decOut (g : Fin M → (Fin n → Fin 2)) (j : Fin (2 * M)) : Fin n → Fin 2 :=
  if (finProdFinEquiv.symm j).1 = 0 then g (finProdFinEquiv.symm j).2
  else fun i => bflip (g (finProdFinEquiv.symm j).2 i)

/-- The message read by decoder branch `j`. -/
def decMsg (j : Fin (2 * M)) : Fin M := (finProdFinEquiv.symm j).2

/-- Amplitude of decoder branch `j`. -/
def decCoef (θ : ℝ) (j : Fin (2 * M)) : ℂ :=
  if (finProdFinEquiv.symm j).1 = 0 then (Real.sqrt (1 - θ) : ℂ) else (Real.sqrt θ : ℂ)

/-- Computational-basis measurement followed by the classical encoder `f`. -/
def encChan (n M : ℕ) (f : (Fin n → Fin 2) → Fin M) : KChan (Fin n → Fin 2) (Fin M) where
  n := Fintype.card (Fin n → Fin 2)
  K k := rk1 (f (encX n k)) (encX n k) 1
  tp := by
    apply rk1_tp
    intro s
    simp only [star_one, mul_one]
    refine (Equiv.sum_comp (Fintype.equivFin (Fin n → Fin 2)).symm
      (fun x => if x = s then (1 : ℂ) else 0)).trans ?_
    simp

/-- Prepare `g m` with probability `1 - θ` and its bitwise complement with probability `θ`. -/
def decChan (n M : ℕ) (g : Fin M → (Fin n → Fin 2)) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    KChan (Fin M) (Fin n → Fin 2) where
  n := 2 * M
  K j := rk1 (decOut g j) (decMsg j) (decCoef θ j)
  tp := by
    apply rk1_tp
    intro s
    refine (Equiv.sum_comp finProdFinEquiv (fun j => if decMsg j = s then
      star (decCoef θ j) * decCoef θ j else 0)).symm.trans ?_
    simp only [decMsg, decCoef, Equiv.symm_apply_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [Fin.isValue, ite_true, one_ne_zero, ite_false, Finset.sum_ite_eq', Finset.mem_univ,
      cstar_sqrt h0, cstar_sqrt (sub_nonneg.mpr h1)]
    push_cast; ring

theorem comp_K (f : (Fin n → Fin 2) → Fin M) (g : Fin M → (Fin n → Fin 2)) {θ : ℝ} (h0 : 0 ≤ θ)
    (h1 : θ ≤ 1) (J : Fin (2 * M * Fintype.card (Fin n → Fin 2))) :
    ((encChan n M f).comp (decChan n M g θ h0 h1)).K J =
      rk1 (decOut g (finProdFinEquiv.symm J).1) (encX n (finProdFinEquiv.symm J).2)
        (if f (encX n (finProdFinEquiv.symm J).2) = decMsg (finProdFinEquiv.symm J).1 then
          decCoef θ (finProdFinEquiv.symm J).1 * 1 else 0) :=
  rk1_mul _ _ _ _ _ _

theorem qw_half (a : Fin 2) : qw (1 / 2) a = 1 / 2 := by
  fin_cases a <;> simp [qw] <;> norm_num

/-- Per-copy entanglement fidelity of the measure-and-prepare code. -/
theorem copyFid_code (f : (Fin n → Fin 2) → Fin M) (g : Fin M → (Fin n → Fin 2)) {θ : ℝ}
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (i : Fin n) :
    copyFid (qw (1 / 2)) (omega (prodW (qw (1 / 2)) n)
      ((encChan n M f).comp (decChan n M g θ h0 h1))) i =
      ∑ x, prodW (qw (1 / 2)) n x * (1 / 2) *
        ((1 - θ) * (if g (f x) i = x i then 1 else 0) + θ * (if g (f x) i = x i then 0 else 1)) := by
  have hw0 := qw_nonneg (p := 1 / 2) (by norm_num) (by norm_num)
  rw [copyFid_rk1 (qw (1 / 2)) hw0 _ _ _ _ (comp_K f g h0 h1) i]
  set T : Fin (2 * M) → Fin (Fintype.card (Fin n → Fin 2)) → ℝ := fun j k =>
    prodW (qw (1 / 2)) n (encX n k) *
      ‖if f (encX n k) = decMsg j then decCoef θ j * 1 else 0‖ ^ 2 *
      (if decOut g j i = encX n k i then qw (1 / 2) (encX n k i) else 0) with hT
  refine (Equiv.sum_comp finProdFinEquiv.symm (fun p => T p.1 p.2)).trans ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hk : ∀ k, ∑ j, T j k = prodW (qw (1 / 2)) n (encX n k) * (1 / 2) *
      ((1 - θ) * (if g (f (encX n k)) i = encX n k i then 1 else 0) +
        θ * (if g (f (encX n k)) i = encX n k i then 0 else 1)) := by
    intro k
    have hmsg : ∀ q : Fin 2 × Fin M, decMsg (finProdFinEquiv q) = q.2 := fun q => by
      unfold decMsg; rw [Equiv.symm_apply_apply]
    refine (Equiv.sum_comp finProdFinEquiv (fun j => T j k)).symm.trans ?_
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    rw [Finset.sum_eq_single (f (encX n k)), Finset.sum_eq_single (f (encX n k))]
    · simp only [hT, decMsg, decCoef, decOut, Equiv.symm_apply_apply, if_pos rfl, mul_one,
        Fin.isValue, ite_true, one_ne_zero, ite_false, norm_sqrt_sq h0,
        norm_sqrt_sq (sub_nonneg.mpr h1), bflip_eq_iff, qw_half]
      by_cases hm : g (f (encX n k)) i = encX n k i
      · simp [hm]; ring
      · simp [hm]; ring
    all_goals first
      | (intro m _ hm
         simp only [hT, hmsg]
         rw [if_neg (Ne.symm hm)]
         simp)
      | simp
  simp only [hk]
  exact Equiv.sum_comp (Fintype.equivFin (Fin n → Fin 2)).symm
    (fun x => prodW (qw (1 / 2)) n x * (1 / 2) *
      ((1 - θ) * (if g (f x) i = x i then 1 else 0) + θ * (if g (f x) i = x i then 0 else 1)))

end Codes

/-! ### The classical side: uniform bits, Hamming distortion, test channel `BSC(δ)` -/

section Classical

/-- The uniform bit source. -/
def halfP : ProbDist (Fin 2) where
  pmf := qw (1 / 2)
  nonneg := qw_nonneg (by norm_num) (by norm_num)
  sum_one := sum_qw' _

/-- Hamming distortion on bits. -/
def hamD : Distortion (Fin 2) (Fin 2) where
  dist := fun x y => if x = y then 0 else 1
  nonneg := fun x y => by split_ifs <;> norm_num

/-- The joint law of `(X, X̂)` for the backward test channel `BSC(δ)`. -/
def bscQ (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) : ProbDist (Fin 2 × Fin 2) where
  pmf := fun z => if z.1 = z.2 then (1 - δ) / 2 else δ / 2
  nonneg := fun z => by split_ifs <;> linarith
  sum_one := by simp [Fintype.sum_prod_type, Fin.sum_univ_two]; ring

variable {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1)

include h0 h1 in
theorem bscQ_fst : (bscQ δ h0 h1).fst = halfP := by
  unfold ProbDist.fst halfP
  congr 1
  funext a
  fin_cases a <;> simp [bscQ, qw, Fin.sum_univ_two] <;> ring

include h0 h1 in
theorem bscQ_snd : (bscQ δ h0 h1).snd = halfP := by
  unfold ProbDist.snd halfP
  congr 1
  funext a
  fin_cases a <;> simp [bscQ, qw, Fin.sum_univ_two] <;> ring

include h0 h1 in
theorem bscQ_dist :
    ∑ z : Fin 2 × Fin 2, (bscQ δ h0 h1).pmf z * hamD.dist z.1 z.2 = δ := by
  simp [bscQ, hamD, Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring

theorem shannonEntropy_halfP : shannonEntropy halfP = 1 := by
  unfold shannonEntropy
  simp only [halfP, qw_half, Fin.sum_univ_two, negPLogP_half]
  norm_num

include h0 h1 in
theorem mutualInfo_bscQ : mutualInfo (bscQ δ h0 h1) = 1 - binaryEntropy δ := by
  unfold mutualInfo
  rw [bscQ_fst h0 h1, bscQ_snd h0 h1, shannonEntropy_halfP]
  have e1 : negPLogP ((1 - δ) / 2) = 1 / 2 * negPLogP (1 - δ) + (1 - δ) * (1 / 2) := by
    rw [show (1 - δ) / 2 = 1 / 2 * (1 - δ) by ring,
      negPLogP_mul' (by norm_num) (by linarith), negPLogP_half]
  have e2 : negPLogP (δ / 2) = 1 / 2 * negPLogP δ + δ * (1 / 2) := by
    rw [show δ / 2 = 1 / 2 * δ by ring, negPLogP_mul' (by norm_num) h0, negPLogP_half]
  have hH : shannonEntropy (bscQ δ h0 h1) = 1 + binaryEntropy δ := by
    unfold shannonEntropy
    simp only [bscQ, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [Fin.isValue, ite_true, show ((0 : Fin 2) = 1) = False by decide,
      show ((1 : Fin 2) = 0) = False by decide, ite_false, e1, e2, binaryEntropy]
    ring
  rw [hH]; ring

include h0 h1 in
/-- `R(δ) ≤ 1 - h(δ)` for the uniform bit source with Hamming distortion. -/
theorem rd_halfP_le : rateDistortion halfP hamD δ ≤ 1 - binaryEntropy δ :=
  (InfoTheory.Bridge.rateDistortion_le_mutualInfo (bscQ_fst h0 h1)
    (le_of_eq (bscQ_dist h0 h1))).trans_eq (mutualInfo_bscQ h0 h1)

end Classical

/-! ### Distortion of the measure-and-prepare code -/

section Distortion

variable {n M : ℕ}

/-- Expected Hamming distortion of the classical code `(f, g)` on uniform bits. -/
def hamErr (f : (Fin n → Fin 2) → Fin M) (g : Fin M → (Fin n → Fin 2)) : ℝ :=
  ∑ x, prodW (qw (1 / 2)) n x * InfoTheory.Bridge.blockDist hamD x (g (f x))

theorem avgDist_code (hn : 1 ≤ n) (f : (Fin n → Fin 2) → Fin M) (g : Fin M → (Fin n → Fin 2))
    {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    avgDist (qw (1 / 2)) n ((encChan n M f).comp (decChan n M g θ h0 h1)) =
      (1 + hamErr f g) / 2 + θ * (1 / 2 - hamErr f g) := by
  have hW := sum_prodW (sum_qw' (1 / 2)) n
  set Sm : Fin n → ℝ := fun i => ∑ x, prodW (qw (1 / 2)) n x * (if g (f x) i = x i then 0 else 1)
    with hSm
  have hcf : ∀ i, copyFid (qw (1 / 2)) (omega (prodW (qw (1 / 2)) n)
      ((encChan n M f).comp (decChan n M g θ h0 h1))) i =
      (1 - θ) / 2 - (1 - 2 * θ) / 2 * Sm i := by
    intro i
    rw [copyFid_code]
    have e : ∀ x, prodW (qw (1 / 2)) n x * (1 / 2) *
        ((1 - θ) * (if g (f x) i = x i then 1 else 0) + θ * (if g (f x) i = x i then 0 else 1)) =
        (1 - θ) / 2 * prodW (qw (1 / 2)) n x -
          (1 - 2 * θ) / 2 * (prodW (qw (1 / 2)) n x * (if g (f x) i = x i then 0 else 1)) := by
      intro x; by_cases h : g (f x) i = x i <;> simp [h] <;> ring
    simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, hW, hSm]
    ring
  have he : hamErr f g = (1 / (n : ℝ)) * ∑ i, Sm i := by
    unfold hamErr InfoTheory.Bridge.blockDist
    simp only [hSm, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
    simp only [hamD]
    by_cases h : g (f x) i = x i
    · simp [h]
    · have h' : ¬ x i = g (f x) i := fun e => h e.symm
      simp [h, h']; ring
  unfold avgDist
  simp only [hcf]
  rw [he]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

end Distortion

/-! ### Achievability -/

section Achievability

/-- Codebook sizes `max 1 ⌊2^{nR}⌋`. -/
def cbSize (R : ℝ) (n : ℕ) : ℕ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)))

theorem cbSize_eq (R : ℝ) (n : ℕ) : cbSize R n = max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R))) :=
  rfl

theorem cbSize_pos (R : ℝ) (n : ℕ) : 0 < cbSize R n := by
  rw [cbSize_eq]; exact lt_of_lt_of_le Nat.one_pos (le_max_left _ _)

theorem cbSize_le {R : ℝ} (hR : 0 ≤ R) (n : ℕ) : (cbSize R n : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg _) hR)
  rw [cbSize_eq, Nat.cast_max, Nat.cast_one]
  exact max_le h1 (Nat.floor_le (by linarith))

/-- For `1/2 < D ≤ 3/4` and every `R > 1 - h(2D - 1)`, the rate `R` is achievable for the
maximally mixed qubit at entanglement-fidelity distortion `D`. -/
theorem achievable_measure {D R : ℝ} (hD1 : 1 / 2 < D) (hD2 : D ≤ 3 / 4)
    (hR : 1 - binaryEntropy (2 * D - 1) < R) : Achievable (qw (1 / 2)) R D := by
  set δ := 2 * D - 1 with hδdef
  have hδ0 : 0 < δ := by linarith
  have hδ1 : δ ≤ 1 / 2 := by linarith
  have hR0 : 0 ≤ R := by
    have := Known.binaryEntropy_le_one hδ0.le (by linarith : δ ≤ 1); linarith
  -- a slightly smaller classical distortion level `δ'`
  obtain ⟨δ', hδ'0, hδ'δ, hδ'R⟩ : ∃ δ', 0 ≤ δ' ∧ δ' < δ ∧ 1 - binaryEntropy δ' < R := by
    have hc := InfoTheory.Bridge.binaryEntropy_continuousOn.continuousWithinAt
      (show δ ∈ Set.Icc (0 : ℝ) 1 from ⟨hδ0.le, by linarith⟩)
    obtain ⟨η, hη, hηc⟩ := Metric.continuousWithinAt_iff.1 hc (R - (1 - binaryEntropy δ))
      (by linarith)
    refine ⟨max (δ / 2) (δ - η / 2), le_max_of_le_left (by linarith),
      max_lt (by linarith) (by linarith), ?_⟩
    have hmem : max (δ / 2) (δ - η / 2) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_max_of_le_left (by linarith), max_le (by linarith) (by linarith)⟩
    have hd : dist (max (δ / 2) (δ - η / 2)) δ < η := by
      rw [Real.dist_eq, abs_lt]
      constructor
      · have := le_max_right (δ / 2) (δ - η / 2); linarith
      · have := max_lt (show δ / 2 < δ by linarith) (show δ - η / 2 < δ by linarith); linarith
    have := hηc hmem hd
    rw [Real.dist_eq, abs_lt] at this
    linarith [this.1]
  have hδ'1 : δ' ≤ 1 := by linarith
  -- classical codes from Shannon's rate–distortion theorem
  obtain ⟨N, hN⟩ := InfoTheory.Bridge.rateDistortion_achievability halfP hamD
    ⟨bscQ δ' hδ'0 hδ'1, bscQ_fst hδ'0 hδ'1, le_of_eq (bscQ_dist hδ'0 hδ'1)⟩
    ((rd_halfP_le hδ'0 hδ'1).trans_lt hδ'R) (sub_pos.mpr hδ'δ)
  have hcode : ∀ n, ∃ (enc : (Fin n → Fin 2) → Fin (cbSize R n))
      (dec : Fin (cbSize R n) → (Fin n → Fin 2)), N ≤ n → hamErr enc dec ≤ δ := by
    intro n
    by_cases hn : N ≤ n
    · obtain ⟨enc, dec, hc⟩ := hN n hn
      exact ⟨enc, dec, fun _ => le_of_le_of_eq hc (by ring)⟩
    · exact ⟨fun _ => ⟨0, cbSize_pos R n⟩, fun _ _ => 0, fun h => absurd h hn⟩
  choose enc dec hcd using hcode
  set e : ℕ → ℝ := fun n => hamErr (enc n) (dec n) with he
  set θ : ℕ → ℝ := fun n =>
    if (1 + e n) / 2 ≤ D ∧ e n < 1 / 2 then (D - (1 + e n) / 2) / (1 / 2 - e n) else 0 with hθ
  have hθ0 : ∀ n, 0 ≤ θ n := by
    intro n
    simp only [hθ]
    split_ifs with h
    · exact div_nonneg (by linarith [h.1]) (by linarith [h.2])
    · exact le_rfl
  have hθ1 : ∀ n, θ n ≤ 1 := by
    intro n
    simp only [hθ]
    split_ifs with h
    · rw [div_le_one (by linarith [h.2])]; linarith [h.1, h.2]
    · norm_num
  refine ⟨cbSize R, fun n => encChan n (cbSize R n) (enc n),
    fun n => decChan n (cbSize R n) (dec n) (θ n) (hθ0 n) (hθ1 n),
    fun n => cbSize_le hR0 n, D, ?_, le_rfl⟩
  refine tendsto_const_nhds.congr' ?_
  rw [EventuallyEq, eventually_atTop]
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hnN : N ≤ n := le_of_max_le_left hn
  rw [avgDist_code hn1]
  have hen : e n ≤ δ := hcd n hnN
  change D = (1 + e n) / 2 + θ n * (1 / 2 - e n)
  by_cases hlt : e n < 1 / 2
  · have hcond : (1 + e n) / 2 ≤ D ∧ e n < 1 / 2 := ⟨by linarith, hlt⟩
    have hne : (1 / 2 - e n) ≠ 0 := by linarith
    simp only [hθ, if_pos hcond]
    rw [div_mul_cancel₀ _ hne]
    ring
  · have hcond : ¬ ((1 + e n) / 2 ≤ D ∧ e n < 1 / 2) := fun h => hlt h.2
    simp only [hθ, if_neg hcond]
    linarith

/-- **Measure-and-prepare bound.** `R_Q(I/2, D) ≤ 1 - h(2D - 1)` for `1/2 < D ≤ 3/4`. -/
theorem RQ_half_le_measure {D : ℝ} (hD1 : 1 / 2 < D) (hD2 : D ≤ 3 / 4) :
    RQ (qw (1 / 2)) D ≤ 1 - binaryEntropy (2 * D - 1) := by
  have hnn : 0 ≤ 1 - binaryEntropy (2 * D - 1) := by
    have := Known.binaryEntropy_le_one (by linarith : (0 : ℝ) ≤ 2 * D - 1) (by linarith); linarith
  refine le_of_forall_gt_imp_ge_of_dense fun R hR => ?_
  exact csInf_le ⟨0, fun r hr => hr.1⟩ ⟨by linarith, achievable_measure hD1 hD2 hR⟩

end Achievability

end InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity
