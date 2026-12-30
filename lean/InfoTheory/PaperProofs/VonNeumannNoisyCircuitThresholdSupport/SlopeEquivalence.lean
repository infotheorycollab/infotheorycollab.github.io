import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.NandSim

/-!
# Exact Linear-Response Equivalence (Theorem 10)

* `slope_equivalence`: reliable computation, reliable computation by mixtures, and existence of a finite
  circuit of uniform-input slope larger than one are equivalent at every `δ ∈ [0, 1/2)`.
* `nand_simulation_of_slope`: constant-factor depth `NAND` simulation.
* `reliable_set_eq`: the reliable noise rates are exactly `[0, δ*(3))`, and `δ*(3) ≥ 1/6`.
* `threshold_eq_sixth_iff`, `integer_test_readOnce`: the integer inequality at `δ = 1/6`, and its
  restriction to circuits whose primary inputs are read once.
-/

open scoped BigOperators Polynomial
open InfoTheory
open InfoTheory.Problems.VonNeumannNoisyCircuitThreshold
open InfoTheory.PaperProofs.NoisyCircuitLinearResponse (spinSum)
open InfoTheory.Solutions.VonNeumannNoisyCircuitThresholdSupport (uniformInputSlope biasedContrast
  hasDerivAt_biasedContrast)

namespace InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

lemma isReliablyComputable_of_amplifier {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1 / 2) {D : ℕ} {g : ℝ[X]}
    (hg : Amplifier False δ D g) : IsReliablyComputable 3 δ := by
  obtain ⟨ε, hε, h⟩ := reliable_of_amplifier h0 h1 hg
  refine ⟨h0, h1, ε, hε, fun n hn f => ?_⟩
  obtain ⟨G, C, -, hC⟩ := h n hn f
  exact ⟨G, C, hC⟩

/-- **Theorem 10(1), exact equivalence.** -/
theorem slope_equivalence {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1 / 2) :
    (IsReliablyComputable 3 δ ↔ IsReliablyComputableByMixture δ) ∧
    (IsReliablyComputable 3 δ ↔ ∃ (n G : ℕ) (C : BoolCircuit n 3 G), 1 < uniformInputSlope C δ) := by
  have hca : (∃ (n G : ℕ) (C : BoolCircuit n 3 G), 1 < uniformInputSlope C δ) → IsReliablyComputable 3 δ := by
    rintro ⟨n, G, C, hC⟩
    obtain ⟨D, g, hg⟩ := exists_amplifier C h1 hC
    exact isReliablyComputable_of_amplifier h0 h1 hg
  have hbc : IsReliablyComputableByMixture δ → ∃ (n G : ℕ) (C : BoolCircuit n 3 G), 1 < uniformInputSlope C δ := by
    intro h
    obtain ⟨n, G, C, -, hC⟩ := mixture_reliable_imp_exists_slope_gt_one h
    exact ⟨n, G, C, hC⟩
  exact ⟨⟨reliable_imp_mixture_reliable, fun h => hca (hbc h)⟩,
    ⟨fun h => hbc (reliable_imp_mixture_reliable h), hca⟩⟩

/-- **Theorem 10(1), depth.** -/
theorem nand_simulation_of_slope {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1 / 2) {m G₀ : ℕ} (C₀ : BoolCircuit m 3 G₀)
    (hC₀ : 1 < uniformInputSlope C₀ δ) :
    ∃ (D₀ : ℕ) (c : ℝ), 0 < c ∧ ∀ (n Gn : ℕ), 1 ≤ n → ∀ N : BoolCircuit n 2 Gn, (∀ v, N.gateFn v = nandFn) →
      ∃ (G : ℕ) (C : BoolCircuit n 3 G),
        wireHeight C C.outWire.1 C.outWire.2 ≤ D₀ * (wireHeight N N.outWire.1 N.outWire.2 + 1) ∧
        ∀ x, |circuitOutputProb C δ x -
          (if evalWire N x (fun _ => false) N.outWire.1 N.outWire.2 then (1 : ℝ) else 0)| ≤ 1 / 2 - c / 8 := by
  obtain ⟨D, g, hg⟩ := exists_amplifier C₀ h1 hC₀
  exact nand_simulation h0 h1 hg

/-! ## The reliable set -/

lemma reliable_of_le {δ δ' : ℝ} (h : IsReliablyComputable 3 δ) (h0 : 0 ≤ δ') (hle : δ' ≤ δ) :
    IsReliablyComputable 3 δ' := by
  obtain ⟨n, G, C, hC⟩ := (slope_equivalence h.1 h.2.1).2.mp h
  obtain ⟨e, he⟩ := slope_gt_one_antitone C h0 hle h.2.1 hC
  exact (slope_equivalence h0 (hle.trans_lt h.2.1)).2.mpr ⟨n, G, _, he⟩

lemma bddAbove_reliable : BddAbove {δ : ℝ | IsReliablyComputable 3 δ} := ⟨1 / 2, fun _ h => h.2.1.le⟩

lemma reliable_below_sixth {δ : ℝ} (h0 : 0 ≤ δ) (h : δ < 1 / 6) : IsReliablyComputable 3 δ := by
  obtain ⟨D, g, hg⟩ := maj_amplifier False h
  exact isReliablyComputable_of_amplifier h0 (by linarith) hg

/-- `δ*(3) ≥ 1/6`. -/
theorem threshold_ge_sixth : 1 / 6 ≤ noisyCircuitThreshold 3 := by
  apply le_of_forall_lt
  intro a ha
  have h : IsReliablyComputable 3 (max 0 ((a + 1 / 6) / 2)) :=
    reliable_below_sixth (le_max_left _ _) (max_lt (by norm_num) (by linarith))
  refine lt_of_lt_of_le ?_ (le_csSup bddAbove_reliable h)
  exact lt_of_lt_of_le (by linarith) (le_max_right _ _)

/-- **Theorem 10(2), openness.** The reliable noise rates are exactly `[0, δ*(3))`. -/
theorem reliable_set_eq : {δ : ℝ | IsReliablyComputable 3 δ} = Set.Ico 0 (noisyCircuitThreshold 3) := by
  ext δ
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    obtain ⟨n, G, C, hC⟩ := (slope_equivalence h.1 h.2.1).2.mp h
    have hn : 1 < uniformInputSlope C δ := hC
    have hev : ∀ᶠ δ' in nhds δ, 1 < uniformInputSlope C δ' ∧ δ' < 1 / 2 :=
      ((continuous_uniformInputSlope C).continuousAt.eventually (lt_mem_nhds hn)).and (gt_mem_nhds h.2.1)
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
    have h2 := hball (y := δ + r / 2) (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith)
    have h3 : IsReliablyComputable 3 (δ + r / 2) :=
      (slope_equivalence (by linarith [h.1]) h2.2).2.mpr ⟨n, G, C, h2.1⟩
    have h4 := le_csSup bddAbove_reliable h3
    unfold noisyCircuitThreshold; linarith
  · rintro ⟨h0, h1⟩
    obtain ⟨δ', hδ', hlt⟩ := exists_lt_of_lt_csSup ⟨0, reliable_below_sixth le_rfl (by norm_num)⟩ h1
    exact reliable_of_le hδ' h0 hlt.le

/-! ## The integer inequality -/

/-- Integer spin of a bit. -/
def spinZ (b : Bool) : ℤ := if b then 1 else -1

/-- The integer inequality at `δ = 1/6` for one circuit. -/
def IntegerTest {n G : ℕ} (C : BoolCircuit n 3 G) : Prop :=
  ∑ x : Fin n → Bool, ∑ e : Fin G → Bool, (∑ i, spinZ (x i)) *
    spinZ (evalWire C x e C.outWire.1 C.outWire.2) * 5 ^ (G - (Finset.univ.filter fun g : Fin G => e g).card) ≤
    2 ^ n * 6 ^ G

lemma integerTest_iff {n G : ℕ} (C : BoolCircuit n 3 G) : IntegerTest C ↔ uniformInputSlope C (1 / 6) ≤ 1 := by
  rw [slope_le_one_at_sixth_iff_integer_ineq]
  unfold IntegerTest
  rw [← Int.cast_le (R := ℝ)]
  push_cast
  have h : ∀ b : Bool, ((spinZ b : ℤ) : ℝ) = if b then 1 else -1 := by intro b; cases b <;> simp [spinZ]
  simp only [h]
  rfl

/-- **Theorem 10(2), critical reduction.** `δ*(3) = 1/6` holds iff the integer inequality holds for every
finite three-input circuit. -/
theorem threshold_eq_sixth_iff :
    noisyCircuitThreshold 3 = 1 / 6 ↔ ∀ (n G : ℕ) (C : BoolCircuit n 3 G), IntegerTest C := by
  have hmem : IsReliablyComputable 3 (1 / 6) ↔ 1 / 6 < noisyCircuitThreshold 3 := by
    have := Set.ext_iff.mp reliable_set_eq (1 / 6)
    simp only [Set.mem_setOf_eq, Set.mem_Ico] at this
    rw [this]; norm_num
  have heq := (slope_equivalence (δ := 1 / 6) (by norm_num) (by norm_num)).2
  constructor
  · intro h n G C
    rw [integerTest_iff]
    by_contra hcon
    push Not at hcon
    have := hmem.mp (heq.mpr ⟨n, G, C, hcon⟩)
    rw [h] at this; exact lt_irrefl _ this
  · intro h
    refine le_antisymm ?_ threshold_ge_sixth
    by_contra hcon
    push Not at hcon
    obtain ⟨n, G, C, hC⟩ := heq.mp (hmem.mpr hcon)
    have := (integerTest_iff C).mp (h n G C)
    linarith

/-! ## Read-once primary inputs -/

/-- Every primary input wire appears in at most one gate input slot. -/
def PrimReadOnce {n G : ℕ} (C : BoolCircuit n 3 G) : Prop :=
  ∀ k : Fin n, (Finset.univ.filter fun p : Fin G × Fin 3 => pw C p.1 p.2 = primW k).card ≤ 1

/-- Slot `j` of block `i`. -/
def blk {n : ℕ} (i : Fin n) (j : Fin 3) : Fin (n * 3) := ⟨i.1 * 3 + j.1, by omega⟩

lemma blk_inj {n : ℕ} {i i' : Fin n} {j j' : Fin 3} (h : blk i j = blk i' j') : i = i' ∧ j = j' := by
  have := congrArg Fin.val h; simp only [blk] at this
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

/-- One majority gate on three fresh inputs for each of `n` wires. -/
def majFront {n : ℕ} (hn : 0 < n) : BoolCircuit (n * 3) 3 n where
  inputs := fun i j => ⟨i.1 * 3 + j.1, by omega⟩
  gateFn := fun _ => maj3Fn
  outWire := gw ⟨0, hn⟩

lemma pw_majFront {n : ℕ} (hn : 0 < n) (i : Fin n) (j : Fin 3) : pw (majFront hn) i j = primW (blk i j) := rfl

lemma front_readOnce {n G : ℕ} (hn : 0 < n) (C : BoolCircuit n 3 G) :
    PrimReadOnce (appendC (majFront hn) C gw) := by
  intro k
  rw [Finset.card_le_one]
  have key : ∀ p : Fin (n + G) × Fin 3, pw (appendC (majFront hn) C gw) p.1 p.2 = primW k →
      ∃ i : Fin n, p.1 = Fin.castAdd G i ∧ blk i p.2 = k := by
    rintro ⟨g, j⟩ h
    refine Fin.addCases (fun i h => ?_) (fun g h => ?_) g h
    · dsimp only at h
      rw [pw_append_left, pw_majFront, castW_prim] at h
      exact ⟨i, rfl, primW_inj h⟩
    · exfalso
      dsimp only at h
      rw [pw_append_right] at h
      rcases wire_cases (pw C g j) with ⟨l, hl⟩ | ⟨g', hl⟩
      · rw [hl, embW_prim] at h
        have := congrArg Fin.val h; simp only [gw, castW, primW] at this; omega
      · rw [hl, embW_gw] at h
        have := congrArg Fin.val h; simp only [gw, primW] at this; omega
  intro p hp p' hp'
  obtain ⟨i, h1, h2⟩ := key p (Finset.mem_filter.mp hp).2
  obtain ⟨i', h1', h2'⟩ := key p' (Finset.mem_filter.mp hp').2
  obtain ⟨e1, e2⟩ := blk_inj (h2.trans h2'.symm)
  exact Prod.ext (by rw [h1, h1', e1]) e2

lemma sum_flip (δ : ℝ) (a c : Bool) :
    ∑ b : Bool, (if b then δ else 1 - δ) * (if xor a b = c then 1 else 0) = bpr ((1 - 2 * δ) * sgn a) c := by
  unfold bpr; rw [Fintype.sum_bool]; cases a <;> cases c <;> simp [sgn] <;> ring

/-- Response of the majority front end. -/
lemma biasedContrast_front {n G : ℕ} (hn : 0 < n) (C : BoolCircuit n 3 G) (δ t : ℝ) :
    biasedContrast (appendC (majFront hn) C gw) δ t =
      biasedContrast C δ ((1 - 2 * δ) / 2 * (3 * t - t ^ 3)) := by
  rw [biasedContrast_eq, biasedContrast_eq]
  -- output spin of the composed circuit on a fixed input
  have h1 : ∀ x : Fin (n * 3) → Bool, 2 * circuitOutputProb (appendC (majFront hn) C gw) δ x - 1 =
      ∑ b : Fin n → Bool, (∏ k, bpr ((1 - 2 * δ) * sgn (maj3Fn fun j => x (blk k j))) (b k)) *
        (2 * circuitOutputProb C δ b - 1) := by
    intro x
    have e1 : circuitOutputProb (appendC (majFront hn) C gw) δ x =
        ∑ e₁ : Fin n → Bool, pwt (nwt δ) e₁ *
          circuitOutputProb C δ (fun k => xor (maj3Fn fun j => x (blk k j)) (e₁ k)) := by
      rw [circuitOutputProb_eq]
      have h2 : ∀ e : Fin (n + G) → Bool, evalWire (appendC (majFront hn) C gw) x e
          (appendC (majFront hn) C gw).outWire.1 (appendC (majFront hn) C gw).outWire.2 =
          wv C (fun k => xor (maj3Fn fun j => x (blk k j)) (e (Fin.castAdd G k)))
            (fun g => e (Fin.natAdd n g)) C.outWire := by
        intro e
        refine (wv_append_right (majFront hn) C gw x e C.outWire).trans ?_
        congr 1
        funext k
        rw [wv_gate]
        have h3 : (fun j => wv (majFront hn) x (fun g => e (Fin.castAdd G g)) (pw (majFront hn) k j)) =
            fun j => x (blk k j) := by funext j; rw [pw_majFront]; exact wv_prim _ _ _ _
        rw [h3]; rfl
      simp only [h2]
      rw [sum_noise_append δ (fun e₁ e₂ => if wv C (fun k => xor (maj3Fn fun j => x (blk k j)) (e₁ k)) e₂
        C.outWire then 1 else 0)]
      apply Finset.sum_congr rfl; intro e₁ _
      rw [circuitOutputProb_eq]; rfl
    have e2 : 2 * circuitOutputProb (appendC (majFront hn) C gw) δ x - 1 = ∑ e₁ : Fin n → Bool, pwt (nwt δ) e₁ *
        (2 * circuitOutputProb C δ (fun k => xor (maj3Fn fun j => x (blk k j)) (e₁ k)) - 1) := by
      rw [e1]
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
      rw [sum_pwt (nwt_sum δ (G := n)), Finset.mul_sum]
      congr 1; apply Finset.sum_congr rfl; intro _ _; ring
    rw [e2, sum_pwt_joint (nwt_sum δ (G := n)) (fun k => {k})
      (fun k e₁ => xor (maj3Fn fun j => x (blk k j)) (e₁ k))
      (fun k a b h => by rw [h k (Finset.mem_singleton_self k)])
      (fun k l hkl => Finset.disjoint_singleton.mpr hkl) (fun b => 2 * circuitOutputProb C δ b - 1)]
    apply Finset.sum_congr rfl; intro b _
    congr 1
    apply Finset.prod_congr rfl; intro k _
    rw [sum_pwt_single (nwt_sum δ (G := n)) k
      (fun c => if xor (maj3Fn fun j => x (blk k j)) c = b k then (1 : ℝ) else 0)]
    exact sum_flip δ _ _
  simp only [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  have h2 : ∀ x : Fin (n * 3) → Bool, (∏ k, bpr t (x k)) *
      ((∏ k, bpr ((1 - 2 * δ) * sgn (maj3Fn fun j => x (blk k j))) (b k)) * (2 * circuitOutputProb C δ b - 1)) =
      pwt (fun _ => bpr t) x * (∏ k, bpr ((1 - 2 * δ) * sgn (maj3Fn fun j => x (blk k j))) (b k)) *
        (2 * circuitOutputProb C δ b - 1) := fun x => by unfold pwt; ring
  simp only [h2]
  rw [← Finset.sum_mul]
  congr 1
  have ht : ∀ i : Fin (n * 3), (fun _ : Fin (n * 3) => bpr t) i true + (fun _ : Fin (n * 3) => bpr t) i false = 1 :=
    fun _ => bpr_sum t
  rw [sum_pwt_prod ht Finset.univ (fun k => Finset.univ.image (blk k))
    (fun k x => bpr ((1 - 2 * δ) * sgn (maj3Fn fun j => x (blk k j))) (b k))
    (fun k _ x y h => by
      have : (fun j => x (blk k j)) = fun j => y (blk k j) := by
        funext j; exact h _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      rw [this])
    (fun k _ l _ hkl => Finset.disjoint_left.mpr fun i hi hi' => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨j', -, h'⟩ := Finset.mem_image.mp hi'
      exact hkl (blk_inj h').1.symm)]
  apply Finset.prod_congr rfl; intro k _
  rw [sum_pwt_joint ht (fun j : Fin 3 => {blk k j}) (fun j x => x (blk k j))
    (fun j x y h => h _ (Finset.mem_singleton_self _))
    (fun j l hjl => Finset.disjoint_singleton.mpr fun h => hjl (blk_inj h).2)
    (fun c => bpr ((1 - 2 * δ) * sgn (maj3Fn c)) (b k))]
  have h3 : ∀ (j : Fin 3) (c : Bool), ∑ x : Fin (n * 3) → Bool, pwt (fun _ => bpr t) x *
      (if x (blk k j) = c then (1 : ℝ) else 0) = bpr t c := by
    intro j c
    rw [sum_pwt_single ht (blk k j) (fun d => if d = c then (1 : ℝ) else 0), Fintype.sum_bool]
    cases c <;> simp
  simp only [h3]
  rw [sum_bits3]
  have h4 : ∀ a b c, maj3Fn ![a, b, c] = ((a && b) || (a && c) || (b && c)) := by decide
  simp only [h4, Fin.prod_univ_three, Fintype.sum_bool, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  unfold bpr
  cases b k <;> simp [sgn] <;> ring

lemma cubic_deriv : HasDerivAt (fun t : ℝ => (1 - 2 * (1 / 6 : ℝ)) / 2 * (3 * t - t ^ 3)) 1 0 := by
  have a : HasDerivAt (fun t : ℝ => 3 * t) (3 * 1) 0 := (hasDerivAt_id' (0 : ℝ)).const_mul 3
  have b : HasDerivAt (fun t : ℝ => t ^ 3) 0 0 := by simpa using hasDerivAt_pow 3 (0 : ℝ)
  have c : HasDerivAt (fun t : ℝ => 3 * t - t ^ 3) (3 * 1 - 0) 0 := a.sub b
  have d := c.const_mul ((1 - 2 * (1 / 6 : ℝ)) / 2)
  rwa [show (1 - 2 * (1 / 6 : ℝ)) / 2 * (3 * 1 - 0) = 1 by norm_num] at d

/-- The majority front end preserves the uniform-input slope at `δ = 1/6`. -/
lemma slope_front {n G : ℕ} (hn : 0 < n) (C : BoolCircuit n 3 G) :
    uniformInputSlope (appendC (majFront hn) C gw) (1 / 6) = uniformInputSlope C (1 / 6) := by
  obtain ⟨m, hm, hd, h0⟩ : ∃ m : ℝ → ℝ, (∀ t, biasedContrast (appendC (majFront hn) C gw) (1 / 6) t =
      biasedContrast C (1 / 6) (m t)) ∧ HasDerivAt m 1 0 ∧ m 0 = 0 :=
    ⟨_, fun t => biasedContrast_front hn C (1 / 6) t, cubic_deriv, by norm_num⟩
  have h1 := hasDerivAt_biasedContrast (appendC (majFront hn) C gw) (1 / 6)
  have h3 : HasDerivAt (biasedContrast C (1 / 6)) (uniformInputSlope C (1 / 6)) (m 0) := by
    rw [h0]; exact hasDerivAt_biasedContrast C (1 / 6)
  have h4 := HasDerivAt.comp (0 : ℝ) h3 hd
  have h5 : biasedContrast (appendC (majFront hn) C gw) (1 / 6) = biasedContrast C (1 / 6) ∘ m := funext hm
  rw [h5] at h1
  have := h1.unique h4
  rw [this, mul_one]

/-- **Theorem 10(2), read-once reduction.** It suffices to test the integer inequality on circuits in which
every primary input wire appears in at most one gate input slot. -/
theorem integer_test_readOnce :
    (∀ (n G : ℕ) (C : BoolCircuit n 3 G), IntegerTest C) ↔
      ∀ (n G : ℕ) (C : BoolCircuit n 3 G), PrimReadOnce C → IntegerTest C := by
  refine ⟨fun h n G C _ => h n G C, fun h n G C => ?_⟩
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    rw [integerTest_iff]
    have : uniformInputSlope C (1 / 6) = 0 := by
      unfold uniformInputSlope
      have : ∀ x : Fin 0 → Bool, spinSum x = 0 := fun x => by unfold spinSum; simp
      simp [this]
    rw [this]; norm_num
  · have h2 := h _ _ _ (front_readOnce hn C)
    rw [integerTest_iff, slope_front] at h2
    rwa [integerTest_iff]

end InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport
