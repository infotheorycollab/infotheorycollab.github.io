import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.Barriers
import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.MajOneLayer

/-!
# The Exact One-Layer Majority Barrier (Theorem 9, Part 2)

For a noiseless-output `MAJ_3` gate with three fresh `BSC(δ)` inputs and `ρ = 1 - 2δ`, every nonnegative
subset mutual-information inequality has weighted cost at least `κ(ρ)²`, where
`κ(ρ) = (3/2) ρ + (√3 - 3/2) ρ³`. The test law gives mass `(√3-1)/4` to `000` and `111` and `(3-√3)/12` to
the other six points, and the perturbation is the majority sign. An inequality of cost at most `1` exists
if and only if `κ(ρ) ≤ 1`.
-/

open scoped BigOperators
open InfoTheory
open InfoTheory.Problems.VonNeumannNoisyCircuitThreshold

namespace InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

/-- `κ(ρ) = (3/2) ρ + (√3 - 3/2) ρ³`. -/
noncomputable def majKappa (ρ : ℝ) : ℝ := 3 / 2 * ρ + (Real.sqrt 3 - 3 / 2) * ρ ^ 3

private lemma sum_cube3 (f : (Fin 3 → Bool) → ℝ) :
    ∑ u : Fin 3 → Bool, f u = f ![false, false, false] + f ![false, false, true] + f ![false, true, false] +
      f ![false, true, true] + f ![true, false, false] + f ![true, false, true] + f ![true, true, false] +
      f ![true, true, true] := by
  let e : (Fin 3 → Bool) ≃ Bool × Bool × Bool :=
    { toFun := fun u => (u 0, u 1, u 2)
      invFun := fun t => ![t.1, t.2.1, t.2.2]
      left_inv := fun u => by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  rw [← Equiv.sum_comp e.symm]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, e, Equiv.coe_fn_symm_mk]
  ring

/-- Fisher quantity of a marginal whose signed vector factors through the marginal law. -/
lemma fisherQuad_of_factor {q : ProbDist (Fin 3 → Bool)} {v : (Fin 3 → Bool) → ℝ} (A : Finset (Fin 3))
    (g : (A → Bool) → ℝ)
    (h : ∀ y, margVec (U := fun _ => Bool) A v y = g y * (q.map (restrictTuple A)).pmf y) :
    fisherQuad (q.map (restrictTuple A)).pmf (margVec (U := fun _ => Bool) A v) =
      ∑ u, v u * g (restrictTuple A u) := by
  classical
  have h1 : fisherQuad (q.map (restrictTuple A)).pmf (margVec (U := fun _ => Bool) A v) =
      ∑ y, g y * margVec (U := fun _ => Bool) A v y := by
    unfold fisherQuad
    refine Finset.sum_congr rfl fun y _ => ?_
    have h0 := (q.map (restrictTuple A)).nonneg y
    rw [h y]
    split_ifs with hp
    · field_simp
    · have : (q.map (restrictTuple A)).pmf y = 0 := le_antisymm (not_lt.mp hp) h0
      rw [this]; ring
  rw [h1]
  simp only [margVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single (restrictTuple A u)]
  · rw [if_pos rfl]; ring
  · intro y _ hy; rw [if_neg (Ne.symm hy), mul_zero]
  · intro hh; exact absurd (Finset.mem_univ _) hh

/-- Sign of a bit. -/
def sg (b : Bool) : ℝ := if b then 1 else -1

/-- The test law: mass `(√3-1)/4` at `000` and `111`, and `(3-√3)/12` elsewhere. -/
noncomputable def majTest : ProbDist (Fin 3 → Bool) where
  pmf := fun u => if u 0 = u 1 ∧ u 1 = u 2 then (Real.sqrt 3 - 1) / 4 else (3 - Real.sqrt 3) / 12
  nonneg := fun u => by
    have h1 : 1 ≤ Real.sqrt 3 := Real.one_le_sqrt.mpr (by norm_num)
    have h2 : Real.sqrt 3 ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    split_ifs <;> linarith
  sum_one := by rw [sum_cube3]; simp; ring

/-- The test perturbation: the majority sign times the test law. -/
noncomputable def majPert (u : Fin 3 → Bool) : ℝ :=
  majTest.pmf u * ((sg (u 0) + sg (u 1) + sg (u 2) - sg (u 0) * sg (u 1) * sg (u 2)) / 2)

set_option maxHeartbeats 1600000 in
/-- Every marginal Fisher quantity of the test pair is at most `|A|/3`. -/
lemma majTest_fisher (A : Finset (Fin 3)) :
    fisherQuad (majTest.map (restrictTuple A)).pmf (margVec (U := fun _ => Bool) A majPert) ≤ (A.card : ℝ) / 3 := by
  classical
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hr : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  set r := Real.sqrt 3 with hrdef
  have hA_card : A.card =
      (if (0 : Fin 3) ∈ A then 1 else 0) + (if (1 : Fin 3) ∈ A then 1 else 0) +
      (if (2 : Fin 3) ∈ A then 1 else 0) := by
    have : A.card = ∑ i : Fin 3, if i ∈ A then 1 else 0 := by
      rw [← Finset.card_filter]; congr 1; ext i; simp
    rw [this, Fin.sum_univ_three]
  let t : (A → Bool) → Fin 3 → ℝ := fun y i => if h : i ∈ A then sg (y ⟨i, h⟩) else 0
  let c : ℝ := if A.card = 1 then r / 3 else 1 / 2
  let g : (A → Bool) → ℝ := fun y => c * (t y 0 + t y 1 + t y 2) - t y 0 * t y 1 * t y 2 / 2
  have hrest : ∀ (y : A → Bool) (u : Fin 3 → Bool), restrictTuple (U := fun _ => Bool) A u = y ↔
      (∀ h0 : (0 : Fin 3) ∈ A, u 0 = y ⟨0, h0⟩) ∧ (∀ h1 : (1 : Fin 3) ∈ A, u 1 = y ⟨1, h1⟩) ∧
      (∀ h2 : (2 : Fin 3) ∈ A, u 2 = y ⟨2, h2⟩) := by
    intro y u; constructor
    · intro h; exact ⟨fun h0 => congrFun h ⟨0, h0⟩, fun h1 => congrFun h ⟨1, h1⟩, fun h2 => congrFun h ⟨2, h2⟩⟩
    · intro ⟨h0, h1, h2⟩; ext ⟨i, hi⟩; fin_cases i
      · exact h0 hi
      · exact h1 hi
      · exact h2 hi
  rw [fisherQuad_of_factor A g]
  · rw [sum_cube3]
    simp only [g, c, t, majPert, majTest, restrictTuple, hA_card]
    by_cases h0 : (0 : Fin 3) ∈ A <;> by_cases h1 : (1 : Fin 3) ∈ A <;> by_cases h2 : (2 : Fin 3) ∈ A <;>
      simp [h0, h1, h2, sg, ← hrdef] <;> nlinarith
  · intro y
    simp only [margVec, ProbDist.map]
    rw [sum_cube3, sum_cube3]
    simp_rw [hrest]
    simp only [g, c, t, majPert, majTest, hA_card, ← hrdef]
    by_cases h0 : (0 : Fin 3) ∈ A <;> by_cases h1 : (1 : Fin 3) ∈ A <;> by_cases h2 : (2 : Fin 3) ∈ A
    · cases hy0 : y ⟨0, h0⟩ <;> cases hy1 : y ⟨1, h1⟩ <;> cases hy2 : y ⟨2, h2⟩ <;>
        simp [h0, h1, h2, hy0, hy1, hy2, sg] <;> ring
    · cases hy0 : y ⟨0, h0⟩ <;> cases hy1 : y ⟨1, h1⟩ <;>
        simp [h0, h1, h2, hy0, hy1, sg] <;> ring
    · cases hy0 : y ⟨0, h0⟩ <;> cases hy2 : y ⟨2, h2⟩ <;>
        simp [h0, h1, h2, hy0, hy2, sg] <;> ring
    · cases hy0 : y ⟨0, h0⟩ <;> simp [h0, h1, h2, hy0, sg] <;> ring
    · cases hy1 : y ⟨1, h1⟩ <;> cases hy2 : y ⟨2, h2⟩ <;>
        simp [h0, h1, h2, hy1, hy2, sg] <;> ring
    · cases hy1 : y ⟨1, h1⟩ <;> simp [h0, h1, h2, hy1, sg] <;> ring
    · cases hy2 : y ⟨2, h2⟩ <;> simp [h0, h1, h2, hy2, sg] <;> ring
    · simp [h0, h1, h2, sg]; try ring

/-- **Theorem 9 (Part 2, lower bound).** For `δ ∈ (0, 1/2)` and `ρ = 1 - 2δ`, any universal subset
inequality `I(X; T(U)) ≤ ∑_A α_A I(X; U_A)` with `α_A ≥ 0` for the channel `T_{MAJ_3,0,δ}^{(3-fresh)}` forces
`∑_A |A| α_A ≥ κ(ρ)²`. -/
theorem one_layer_maj3_exact_barrier {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (α : Finset (Fin 3) → ℝ) (hα : ∀ A, 0 ≤ α A)
    (hmi : ∀ (X : Type) [Fintype X] (P : ProbDist (X × (Fin 3 → Bool))),
      miNats (jointWithChannel P (effectiveGateChannel maj3Fn Finset.univ 0 δ le_rfl (by norm_num) hδ0.le (by linarith))) ≤
        ∑ A : Finset (Fin 3), α A *
          miNats (ProbDist.map (fun xu => (xu.1, restrictTuple A xu.2)) P)) :
    majKappa (1 - 2 * δ) ^ 2 ≤ ∑ A : Finset (Fin 3), (A.card : ℝ) * α A := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  let T := effectiveGateChannel maj3Fn Finset.univ 0 δ le_rfl (by norm_num) hδ0.le (by linarith)
  have hsum : ∑ u, majPert u = 0 := by
    rw [sum_cube3]; simp [majPert, majTest, sg]; ring
  have hloc := local_fisher_of_global_mi T Finset.univ α hmi majTest majPert hsum
    (fun u hu => by unfold majPert; rw [hu, zero_mul])
  have hT : ∀ u, (T u).pmf true = _ := maj3_three_fresh_prob hδ0.le (by linarith)
  have hTf : ∀ u, (T u).pmf false = 1 - (T u).pmf true := fun u => by
    have := (T u).sum_one; rw [Fintype.sum_bool] at this; linarith
  have ht : (applyChannel T majTest).pmf true = 1 / 2 := by
    simp only [applyChannel, hT]
    rw [sum_cube3]; simp [majTest]; ring
  have hf : (applyChannel T majTest).pmf false = 1 / 2 := by
    have h1 := (applyChannel T majTest).sum_one
    rw [Fintype.sum_bool] at h1; linarith
  have hv : pushVec T majPert true =
      (Real.sqrt 3 * (1 - 2 * δ) + (2 - Real.sqrt 3) * (1 - 2 * δ) ^ 3) / 4 := by
    simp only [pushVec, hT]
    rw [sum_cube3]; simp [majPert, majTest, sg]; ring
  have hvf : pushVec T majPert false = -pushVec T majPert true := by
    simp only [pushVec, hTf]
    have : ∑ u, majPert u * (1 - (T u).pmf true) = (∑ u, majPert u) - ∑ u, majPert u * (T u).pmf true := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun u _ => by ring
    rw [this, hsum, zero_sub]
  have hL : fisherQuad (applyChannel T majTest).pmf (pushVec T majPert) = majKappa (1 - 2 * δ) ^ 2 / 3 := by
    unfold fisherQuad majKappa
    rw [Fintype.sum_bool, ht, hf, hvf, hv]
    norm_num
    linear_combination (((1 - 2 * δ) + (-1) * (1 - 2 * δ) ^ 3) ^ 2 / 4 - ((1 - 2 * δ) ^ 3) ^ 2 / 3) * h3
  rw [hL] at hloc
  have hR : ∑ A : Finset (Fin 3), α A * fisherQuad (majTest.map (restrictTuple A)).pmf
      (margVec (U := fun _ => Bool) A majPert) ≤ (∑ A : Finset (Fin 3), (A.card : ℝ) * α A) / 3 := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun A _ => ?_
    have := mul_le_mul_of_nonneg_left (majTest_fisher A) (hα A)
    linarith
  linarith

lemma sqrt3_bounds : 1.7320508 < Real.sqrt 3 ∧ Real.sqrt 3 < 1.7320509 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩

lemma majKappa_strictMono {a b : ℝ} (ha : 0 ≤ a) (h : a < b) : majKappa a < majKappa b := by
  unfold majKappa
  have h1 : a ^ 3 < b ^ 3 := pow_lt_pow_left₀ h ha (by norm_num)
  have h2 : 0 < Real.sqrt 3 - 3 / 2 := by linarith [sqrt3_bounds.1]
  nlinarith [mul_lt_mul_of_pos_left h1 h2]

/-- The barrier `κ(1-2δ)²` exceeds `1` for every `δ ≤ 0.18585`, and `κ(1-2δ)² < 1` at `δ = 0.185852`. At
`δ = 0.18445` it exceeds `1.0099`. -/
theorem one_layer_maj3_exact_values :
    (∀ δ : ℝ, δ ≤ 0.18585 → 1 < majKappa (1 - 2 * δ) ^ 2) ∧
    1.0099 < majKappa (1 - 2 * 0.18445) ^ 2 ∧ majKappa (1 - 2 * 0.185852) ^ 2 < 1 := by
  obtain ⟨h1, h2⟩ := sqrt3_bounds
  refine ⟨fun δ hδ => ?_, ?_, ?_⟩
  · have h0 : 1 < majKappa (1 - 2 * 0.18585) := by unfold majKappa; norm_num; linarith
    have hm : majKappa (1 - 2 * 0.18585) ≤ majKappa (1 - 2 * δ) := by
      rcases eq_or_lt_of_le hδ with h | h
      · rw [h]
      · exact (majKappa_strictMono (by norm_num) (by linarith)).le
    nlinarith
  · have h0 : 1.00496 < majKappa (1 - 2 * 0.18445) := by unfold majKappa; norm_num; linarith
    nlinarith
  · have h0 : majKappa (1 - 2 * 0.185852) < 1 := by unfold majKappa; norm_num; linarith
    have h0' : 0 < majKappa (1 - 2 * 0.185852) := by unfold majKappa; norm_num; linarith
    nlinarith

/-- **Theorem 9 (Part 2, exactness).** For `δ ∈ (0, 1/2)`, some universal subset inequality for
`T_{MAJ_3,0,δ}^{(3-fresh)}` with nonnegative coefficients has weighted cost at most `1` if and only if
`κ(1-2δ) ≤ 1`. -/
theorem one_layer_maj3_iff {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    (∃ α : Finset (Fin 3) → ℝ, (∀ A, 0 ≤ α A) ∧
      (∀ (X : Type) [Fintype X] (P : ProbDist (X × (Fin 3 → Bool))),
        miNats (jointWithChannel P (effectiveGateChannel maj3Fn Finset.univ 0 δ le_rfl (by norm_num) hδ0.le (by linarith))) ≤
          ∑ A : Finset (Fin 3), α A *
            miNats (ProbDist.map (fun xu => (xu.1, restrictTuple A xu.2)) P)) ∧
      ∑ A : Finset (Fin 3), (A.card : ℝ) * α A ≤ 1) ↔ majKappa (1 - 2 * δ) ≤ 1 := by
  constructor
  · rintro ⟨α, hα, hmi, hc⟩
    have := (one_layer_maj3_exact_barrier hδ0 hδ1 α hα hmi).trans hc
    nlinarith [sq_nonneg (majKappa (1 - 2 * δ) - 1)]
  · intro hk
    obtain ⟨hs, _⟩ := sqrt3_bounds
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    set ρ := 1 - 2 * δ with hρ
    have hρ0 : 0 < ρ := by rw [hρ]; linarith
    have hρ1 : ρ < 1 := by rw [hρ]; linarith
    have hc3 : 0 < ρ ^ 3 := by positivity
    let p₁ := ρ * (1 - ρ ^ 2) / 2
    let D := 1 - 3 * p₁
    have hD : Real.sqrt 3 * ρ ^ 3 ≤ D := by
      have : majKappa ρ = 3 * p₁ + Real.sqrt 3 * ρ ^ 3 := by unfold majKappa; simp only [p₁]; ring
      simp only [D]; linarith
    have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD
    have hp0 : 0 ≤ p₁ := by
      have : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
      have := mul_nonneg hρ0.le (by linarith : 0 ≤ 1 - ρ ^ 2)
      simp only [p₁]; linarith
    let s : NoiseSplit := ⟨0, δ, le_rfl, by norm_num, hδ0.le, hδ1.le⟩
    have h := (maj_one_layer s rfl (φ := maj3Fn) (isMaj_iff.mpr ⟨1, fun _ => false, false, fun u => by simp⟩)
      (p₁ := p₁) (t₁ := ρ ^ 6 / D) rfl rfl (by
        change ρ ^ 3 ≤ D
        nlinarith)).collect
    refine ⟨_, fun A => Finset.sum_nonneg fun i _ => ?_, h, ?_⟩
    · split_ifs
      · rcases i with _ | j
        · exact div_nonneg (by positivity) hD0.le
        · exact hp0
      · exact le_rfl
    · have hc := sum_collect (oneWt p₁ (ρ ^ 6 / D)) oneSupp (fun S => (S.card : ℝ))
      simp_rw [mul_comm ((_ : Finset (Fin 3)).card : ℝ)]
      rw [hc, Fintype.sum_option, Fin.sum_univ_three]
      simp only [oneWt, oneSupp, Finset.card_singleton, Finset.card_univ, Fintype.card_fin, Nat.cast_one, mul_one]
      push_cast
      have h6 : 3 * ρ ^ 6 ≤ D ^ 2 := by
        have := mul_self_le_mul_self (by positivity) hD
        nlinarith
      have : ρ ^ 6 / D * 3 ≤ D := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hD0]; nlinarith
      simp only [D] at this ⊢
      linarith

/-- **Theorem 9 (Part 2, threshold form).** There is `δ₁ ∈ (0.18585, 0.185852)` with `κ(1 - 2δ₁) = 1` such that,
for `δ ∈ (0, 1/2)`, a universal subset inequality of weighted cost at most `1` exists if and only if
`δ₁ ≤ δ`. -/
theorem one_layer_maj3_root : ∃ δ₁ : ℝ, 0.18585 < δ₁ ∧ δ₁ < 0.185852 ∧ majKappa (1 - 2 * δ₁) = 1 ∧
    ∀ (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2),
      ((∃ α : Finset (Fin 3) → ℝ, (∀ A, 0 ≤ α A) ∧
        (∀ (X : Type) [Fintype X] (P : ProbDist (X × (Fin 3 → Bool))),
          miNats (jointWithChannel P (effectiveGateChannel maj3Fn Finset.univ 0 δ le_rfl (by norm_num) hδ0.le (by linarith))) ≤
            ∑ A : Finset (Fin 3), α A *
              miNats (ProbDist.map (fun xu => (xu.1, restrictTuple A xu.2)) P)) ∧
        ∑ A : Finset (Fin 3), (A.card : ℝ) * α A ≤ 1) ↔ δ₁ ≤ δ) := by
  obtain ⟨h1, h2⟩ := sqrt3_bounds
  have ha : 1 < majKappa (1 - 2 * 0.18585) := by unfold majKappa; norm_num; linarith
  have hb : majKappa (1 - 2 * 0.185852) < 1 := by unfold majKappa; norm_num; linarith
  have hc : Continuous fun δ : ℝ => majKappa (1 - 2 * δ) := by unfold majKappa; fun_prop
  obtain ⟨d, ⟨hd1, hd2⟩, hd⟩ := intermediate_value_Icc' (by norm_num : (0.18585 : ℝ) ≤ 0.185852)
    hc.continuousOn ⟨hb.le, ha.le⟩
  dsimp only at hd
  refine ⟨d, lt_of_le_of_ne hd1 ?_, lt_of_le_of_ne hd2 ?_, hd, fun δ hδ0 hδ1 => ?_⟩
  · rintro rfl; linarith
  · rintro rfl; linarith
  · have he : majKappa (1 - 2 * δ) ≤ 1 ↔ majKappa (1 - 2 * δ) ≤ majKappa (1 - 2 * d) := by rw [hd]
    rw [one_layer_maj3_iff hδ0 hδ1, he]
    constructor
    · intro h; by_contra hlt; push Not at hlt
      exact absurd (majKappa_strictMono (by linarith) (by linarith : 1 - 2 * d < 1 - 2 * δ)) (not_lt.mpr h)
    · intro h
      rcases eq_or_lt_of_le h with h | h
      · rw [h]
      · exact (majKappa_strictMono (by linarith) (by linarith)).le

/-- The weighted cost forced by the `L`-gate skip chain is at least `3η` for every `η ≥ 1/3`, so it exceeds `1`
for every `η > 1/3` and every depth. -/
theorem skip_chain_cost_ge {η : ℝ} (hη : 1 / 3 ≤ η) (L : ℕ) :
    3 * η ≤ 2 * η * ∑ t ∈ Finset.range (L + 1), η ^ t + η ^ (L + 1) := by
  induction L with
  | zero => simp; linarith
  | succ L ih =>
    rw [Finset.sum_range_succ]
    have h : 0 ≤ η ^ (L + 1) * (3 * η - 1) := mul_nonneg (by positivity) (by linarith)
    have e : η ^ (L + 1 + 1) = η ^ (L + 1) * η := pow_succ _ _
    rw [e]; nlinarith

end InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport
