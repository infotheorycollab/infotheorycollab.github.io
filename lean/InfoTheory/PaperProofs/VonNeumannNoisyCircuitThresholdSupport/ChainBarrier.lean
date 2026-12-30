import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.TreeMixture
import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.CircuitModel

/-!
# Weak-Input Skip Chains and Gate-Dependent Splits (Theorem 9(3))

`skip_chain_barrier`: every universal subset inequality for the `L`-gate `f_25` weak-input skip chain has
weighted cost at least `2η ∑_{t<L} η^t + η^L`. `split_requirement`: with gate-dependent splits every universal
inequality at a `1`-fresh `f_25` gate forces `η (w_B(u₀) + w_B(u₁) + w_B(z)) ≤ w_B(v)`, and `pure_f25_forces`
turns this into `3η ≤ 1` for uniformly bounded output weights.
-/

open scoped BigOperators
open InfoTheory
open InfoTheory.Problems.VonNeumannNoisyCircuitThreshold

namespace InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

section chain
variable (d₁ d₂ : ℝ) (h10 : 0 ≤ d₁) (h11 : d₁ ≤ 1) (h20 : 0 ≤ d₂) (h21 : d₂ ≤ 1)

/-- Half-noised output `f_25(a, b, V) ⊕ Bern(d₁)`. -/
noncomputable def fHalf (a b : Bool) (V : ProbDist Bool) : ProbDist Bool :=
  thru V fun v => bscChannel d₁ h10 h11 (f25Fn ![a, b, v])

/-- Fully noised chain value after `t` gates: `v₀ = z ⊕ Bern(d₂)`, and
`v_{t+1} = f_25(s(2t), s(2t+1), v_t) ⊕ Bern(d₁) ⊕ Bern(d₂)`. -/
noncomputable def chainV (s : ℕ → Bool) (z : Bool) : ℕ → ProbDist Bool
  | 0 => bscChannel d₂ h20 h21 z
  | t + 1 => thru (fHalf d₁ h10 h11 (s (2 * t)) (s (2 * t + 1)) (chainV s z t)) (bscChannel d₂ h20 h21)

/-- Inputs of the `(L+1)`-gate chain: strong inputs `0, …, 2L+1` and the weak input `2L+2`. -/
def strongIn {L : ℕ} (u : Fin (2 * (L + 1) + 1) → Bool) : ℕ → Bool :=
  fun k => if h : k < 2 * (L + 1) + 1 then u ⟨k, h⟩ else true

/-- The `(L+1)`-gate weak-input skip chain; the last gate has `Bern(d₁)` output noise only. -/
noncomputable def chainCh (L : ℕ) : Channel (Fin (2 * (L + 1) + 1) → Bool) Bool := fun u =>
  fHalf d₁ h10 h11 (strongIn u (2 * L)) (strongIn u (2 * L + 1))
    (chainV d₁ d₂ h10 h11 h20 h21 (strongIn u) (u (Fin.last _)) L)

lemma bmean_fHalf (a b : Bool) (V : ProbDist Bool) : bmean (fHalf d₁ h10 h11 a b V) =
    (1 - 2 * d₁) * if a = b then (if a then -bmean V else 1) else -1 := by
  unfold bmean fHalf thru
  simp only [Fintype.sum_bool, pmf_false_eq V]
  have h : ∀ a b v, f25Fn ![a, b, v] = ((!a && !b) || (a && b && !v)) := by decide
  simp only [h]
  cases a <;> cases b <;> simp [bscChannel, ProbDist.bernoulli] <;> ring

variable {d₁ d₂ h10 h11 h20 h21}

/-- Each further gate with strong inputs `(1,1)` multiplies the spin mean by `-(1-2d₁)(1-2d₂)`. -/
lemma chain_pass (s : ℕ → Bool) (z : Bool) (t : ℕ) (k : ℕ) (h : ∀ i, 2 * t ≤ i → i < 2 * (t + k) → s i = true) :
    bmean (chainV d₁ d₂ h10 h11 h20 h21 s z (t + k)) =
      (-((1 - 2 * d₁) * (1 - 2 * d₂))) ^ k * bmean (chainV d₁ d₂ h10 h11 h20 h21 s z t) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := ih fun i hi hi' => h i hi (by omega)
    rw [← add_assoc, chainV, bmean_thru_bsc, bmean_fHalf, h _ (by omega) (by omega), h _ (by omega) (by omega)]
    simp only [if_true]
    rw [h1, pow_succ]; ring

/-- Spin mean of the chain output when all strong inputs from gate `t + 1` on are `(1,1)`. -/
lemma chain_out {L : ℕ} (u : Fin (2 * (L + 1) + 1) → Bool) (t : ℕ) (ht : t ≤ L)
    (h : ∀ i, 2 * t ≤ i → i < 2 * (L + 1) → strongIn u i = true) :
    bmean (chainCh d₁ d₂ h10 h11 h20 h21 L u) = -(1 - 2 * d₁) * ((-((1 - 2 * d₁) * (1 - 2 * d₂))) ^ (L - t) *
      bmean (chainV d₁ d₂ h10 h11 h20 h21 (strongIn u) (u (Fin.last _)) t)) := by
  unfold chainCh
  rw [bmean_fHalf, h _ (by omega) (by omega), h _ (by omega) (by omega)]
  simp only [if_true]
  have := chain_pass (d₁ := d₁) (d₂ := d₂) (h10 := h10) (h11 := h11) (h20 := h20) (h21 := h21) (strongIn u)
    (u (Fin.last _)) t (L - t) (fun i hi hi' => h i hi (by omega))
  rw [show t + (L - t) = L by omega] at this
  rw [this]; ring

lemma neg_mul_pow_sq (a b : ℝ) (k : ℕ) : ((-(a * b)) ^ k) ^ 2 = (a ^ 2 * b ^ 2) ^ k := by
  rw [← pow_mul, mul_comm k 2, pow_mul, neg_sq, mul_pow]

/-- Two inputs with opposite spin means `±m` force `m² ≤ ∑_{A ∋ j} α_A`. -/
lemma opposite_test {K : ℕ} {T : Channel (Fin K → Bool) Bool} {α : Finset (Fin K) → ℝ}
    (hmi : ∀ (X : Type) [Fintype X] (P : ProbDist (X × (Fin K → Bool))),
      miNats (jointWithChannel P T) ≤
        ∑ A : Finset (Fin K), α A * miNats (ProbDist.map (fun xu => (xu.1, restrictTuple A xu.2)) P))
    {j : Fin K} {u₀ u₁ : Fin K → Bool} (hne : u₀ j ≠ u₁ j) (hother : ∀ i, i ≠ j → u₀ i = u₁ i)
    {m : ℝ} (h0 : bmean (T u₀) = m) (h1 : bmean (T u₁) = -m) :
    m ^ 2 ≤ ∑ A : Finset (Fin K), if j ∈ A then α A else 0 := by
  unfold bmean at h0 h1
  have h := two_point_coord_lower_bound T α hmi j u₀ u₁ hne hother (by linarith)
  have e : (T u₀).pmf true - (T u₁).pmf true = m := by linarith
  rwa [e] at h

/-- **Theorem 9(3)(b).** Every universal subset inequality for the `L`-gate weak-input `f_25` skip chain
(`L ≥ 1`) has weighted cost at least `2η ∑_{t<L} η^t + η^L`, and this bound is `1` at `η = 1/3`. -/
theorem skip_chain_barrier (L : ℕ) (α : Finset (Fin (2 * (L + 1) + 1)) → ℝ)
    (hmi : ∀ (X : Type) [Fintype X] (P : ProbDist (X × (Fin (2 * (L + 1) + 1) → Bool))),
      miNats (jointWithChannel P (chainCh d₁ d₂ h10 h11 h20 h21 L)) ≤
        ∑ A, α A * miNats (ProbDist.map (fun xu => (xu.1, restrictTuple A xu.2)) P)) :
    2 * ((1 - 2 * d₁) ^ 2 * (1 - 2 * d₂) ^ 2) * (∑ t ∈ Finset.range (L + 1), ((1 - 2 * d₁) ^ 2 * (1 - 2 * d₂) ^ 2) ^ t) +
        ((1 - 2 * d₁) ^ 2 * (1 - 2 * d₂) ^ 2) ^ (L + 1) ≤
      ∑ A, α A * ((if (⟨2 * (L + 1), by omega⟩ : Fin (2 * (L + 1) + 1)) ∈ A then (1 : ℝ) else 0) +
        (1 - 2 * d₂) ^ 2 * ((A.erase ⟨2 * (L + 1), by omega⟩).card : ℝ)) := by
  refine f25_skip_chain_barrier_from_marginals (L + 1) (sq_nonneg _) α (fun t b => ?_) ?_
  · -- strong input `b` of gate `t`
    have ht := t.2
    have hb := b.2
    set j : Fin (2 * (L + 1) + 1) := ⟨2 * t.1 + b.1, by omega⟩ with hj
    let base : Bool → Fin (2 * (L + 1) + 1) → Bool := fun c i =>
      if i = j then c else if 2 * (t.1 + 1) ≤ i.1 then true else false
    have hstr : ∀ c i, 2 * (t.1 + 1) ≤ i → strongIn (base c) i = true := by
      intro c i hi
      unfold strongIn
      split_ifs with h
      · have h1 : (⟨i, h⟩ : Fin (2 * (L + 1) + 1)) ≠ j := by
          intro h2; have := congrArg Fin.val h2; simp only [hj] at this; omega
        change (if _ then c else if 2 * (t.1 + 1) ≤ i then true else false) = true
        rw [if_neg h1, if_pos hi]
      · rfl
    have hj1 : ∀ c, strongIn (base c) (2 * t.1 + b.1) = c := by
      intro c; unfold strongIn
      rw [dif_pos (by omega)]
      change (if _ then c else _) = c
      rw [if_pos rfl]
    have hj2 : ∀ c, strongIn (base c) (2 * t.1 + (1 - b.1)) = false := by
      intro c; unfold strongIn
      rw [dif_pos (by omega)]
      have h1 : (⟨2 * t.1 + (1 - b.1), by omega⟩ : Fin (2 * (L + 1) + 1)) ≠ j := by
        intro h2; have := congrArg Fin.val h2; simp only [hj] at this; omega
      change (if _ then c else if 2 * (t.1 + 1) ≤ 2 * t.1 + (1 - b.1) then true else false) = false
      rw [if_neg h1, if_neg (by omega)]
    -- spin mean after gate `t`
    have hgate : ∀ c V, bmean (fHalf d₁ h10 h11 (strongIn (base c) (2 * t.1)) (strongIn (base c) (2 * t.1 + 1)) V) =
        (1 - 2 * d₁) * -sp c := by
      intro c V
      rw [bmean_fHalf]
      have h1 := hj1 c
      have h2 := hj2 c
      rcases (by omega : b.1 = 0 ∨ b.1 = 1) with hb0 | hb0
      · rw [hb0] at h1 h2
        simp only [Nat.add_zero, Nat.sub_zero] at h1 h2
        rw [h1, h2]; cases c <;> simp
      · rw [hb0] at h1 h2
        simp only [Nat.sub_self, Nat.add_zero] at h1 h2
        rw [h1, h2]; cases c <;> simp
    have hval : ∀ c, bmean (chainCh d₁ d₂ h10 h11 h20 h21 L (base c)) =
        (1 - 2 * d₁) * (-((1 - 2 * d₁) * (1 - 2 * d₂))) ^ (L - t.1) * -sp c := by
      intro c
      rcases (by omega : t.1 = L ∨ t.1 < L) with hL | hL
      · unfold chainCh
        have h1 := hgate c (chainV d₁ d₂ h10 h11 h20 h21 (strongIn (base c)) (base c (Fin.last _)) L)
        rw [hL] at h1
        rw [h1, hL]; simp
      · rw [chain_out (base c) (t.1 + 1) (by omega) (fun i hi _ => hstr c i hi), chainV, bmean_thru_bsc, hgate c,
          show L - t.1 = (L - (t.1 + 1)) + 1 by omega, pow_succ]
        ring
    have h := opposite_test hmi (j := j) (u₀ := base false) (u₁ := base true)
      (by simp [base]) (fun i hi => by simp [base, hi]) (hval false) (by rw [hval true]; simp)
    refine le_trans (le_of_eq ?_) h
    rw [show L + 1 - 1 - t.1 = L - t.1 by omega, sp_false, neg_neg, mul_one,
      mul_pow (1 - 2 * d₁) ((-((1 - 2 * d₁) * (1 - 2 * d₂))) ^ (L - t.1)) 2, neg_mul_pow_sq]
  · -- weak input
    let base : Bool → Fin (2 * (L + 1) + 1) → Bool := fun c i => if i = Fin.last _ then c else true
    have hstr : ∀ c i, i < 2 * (L + 1) → strongIn (base c) i = true := by
      intro c i hi
      unfold strongIn
      rw [dif_pos (by omega)]
      change (if _ then c else true) = true
      rw [if_neg]
      intro h2; have := congrArg Fin.val h2; simp only [Fin.val_last] at this; omega
    have hval : ∀ c, bmean (chainCh d₁ d₂ h10 h11 h20 h21 L (base c)) =
        -(1 - 2 * d₁) * ((-((1 - 2 * d₁) * (1 - 2 * d₂))) ^ L * (1 - 2 * d₂)) * sp c := by
      intro c
      rw [chain_out (base c) 0 (Nat.zero_le _) (fun i _ hi => hstr c i hi), chainV, bmean_bsc]
      have : base c (Fin.last _) = c := if_pos rfl
      rw [this, Nat.sub_zero]; ring
    have h := opposite_test hmi (j := Fin.last _) (u₀ := base true) (u₁ := base false)
      (by simp [base]) (fun i hi => by simp [base, hi]) (hval true) (by rw [hval false]; simp)
    refine le_trans (le_of_eq ?_) h
    have e : ∀ q r : ℝ, (-(1 - 2 * d₁) * (q * (1 - 2 * d₂)) * r) ^ 2 =
        q ^ 2 * ((1 - 2 * d₁) ^ 2 * (1 - 2 * d₂) ^ 2) * r ^ 2 := fun q r => by ring
    rw [e, sp_true, neg_mul_pow_sq, pow_succ]
    ring

end chain

/-- The bound of `skip_chain_barrier` equals `1` at `η = 1/3`, and is `3η` for a single gate. -/
theorem skip_chain_value (L : ℕ) :
    2 * (1 / 3 : ℝ) * (∑ t ∈ Finset.range (L + 1), (1 / 3 : ℝ) ^ t) + (1 / 3 : ℝ) ^ (L + 1) = 1 ∧
      ∀ η : ℝ, 2 * η * (∑ t ∈ Finset.range 1, η ^ t) + η ^ 1 = 3 * η := by
  constructor
  · have h := f25_skip_chain_barrier_algebra (L + 1) (1 / 3)
    linarith
  · intro η; simp; ring

/-! ## Gate-dependent splits -/

/-- **Theorem 9(3)(c), local requirement.** Gate `v` has output split `(d₁, d₂')`, its fresh weak input `z` has
second-stage noise `d₂`, and `η = (1-2d₁)²(1-2d₂')²`. If a universal `1`-fresh inequality for `f_25` is paid
for by the potential weights (`w_B` for the fully noised wires `u₀, u₁`, `w_A` for the half-noised `z`), then
`η (w_B(u₀) + w_B(u₁) + w_B(z)) ≤ w_B(v)`, where `w_B = η₂ w_A` at `v` and at `z`. -/
theorem split_requirement {d₁ d₂ d₂' : ℝ} (h10 : 0 ≤ d₁) (h11 : d₁ ≤ 1) (h20 : 0 ≤ d₂) (h21 : d₂ ≤ 1)
    (α : Finset (Fin 3) → ℝ)
    (hmi : ∀ (X : Type) [Fintype X] (P : ProbDist (X × (Fin 3 → Bool))),
      miNats (jointWithChannel P (effectiveGateChannel f25Fn {2} d₁ d₂ h10 h11 h20 h21)) ≤
        ∑ A : Finset (Fin 3), α A * miNats (ProbDist.map (fun xu => (xu.1, restrictTuple A xu.2)) P))
    {wBu₀ wBu₁ wAz wAv : ℝ} (hu₀ : 0 ≤ wBu₀) (hu₁ : 0 ≤ wBu₁) (hz : 0 ≤ wAz)
    (hpay : ∑ A : Finset (Fin 3), α A * ((if (0 : Fin 3) ∈ A then wBu₀ else 0) + (if (1 : Fin 3) ∈ A then wBu₁ else 0) +
      (if (2 : Fin 3) ∈ A then wAz else 0)) ≤ wAv) :
    ((1 - 2 * d₁) ^ 2 * (1 - 2 * d₂') ^ 2) * (wBu₀ + wBu₁ + (1 - 2 * d₂) ^ 2 * wAz) ≤ (1 - 2 * d₂') ^ 2 * wAv := by
  have hT : ∀ a b c : Bool, bmean (effectiveGateChannel f25Fn {2} d₁ d₂ h10 h11 h20 h21 ![a, b, c]) =
      (1 - 2 * d₁) * if a = b then (if a then -((1 - 2 * d₂) * sp c) else 1) else -1 := by
    intro a b c
    have key : ∀ f : (Fin 3 → Bool) → ℝ, ∑ b, f b = ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, f ![a, b, c] := by
      intro f
      let e : (Fin 3 → Bool) ≃ Bool × Bool × Bool :=
        { toFun := fun x => (x 0, x 1, x 2)
          invFun := fun t => ![t.1, t.2.1, t.2.2]
          left_inv := fun x => by funext i; fin_cases i <;> rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
      rw [← e.symm.sum_comp, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro a _
      rw [Fintype.sum_prod_type]
      rfl
    unfold bmean effectiveGateChannel ProbDist.bernoulli
    dsimp only
    rw [key]
    cases a <;> cases b <;> cases c <;>
      simp [Fin.prod_univ_three, f25Fn, sp] <;> ring
  have t0 := opposite_test hmi (j := 0) (u₀ := ![false, false, false]) (u₁ := ![true, false, false]) (by simp)
    (fun i hi => by fin_cases i <;> simp_all) (m := 1 - 2 * d₁) (by rw [hT]; simp) (by rw [hT]; simp)
  have t1 := opposite_test hmi (j := 1) (u₀ := ![false, false, false]) (u₁ := ![false, true, false]) (by simp)
    (fun i hi => by fin_cases i <;> simp_all) (m := 1 - 2 * d₁) (by rw [hT]; simp) (by rw [hT]; simp)
  have t2 := opposite_test hmi (j := 2) (u₀ := ![true, true, false]) (u₁ := ![true, true, true]) (by simp)
    (fun i hi => by fin_cases i <;> simp_all) (m := (1 - 2 * d₁) * (1 - 2 * d₂)) (by rw [hT]; simp)
    (by rw [hT]; simp; ring)
  have hsum : ∑ A : Finset (Fin 3), α A * ((if (0 : Fin 3) ∈ A then wBu₀ else 0) + (if (1 : Fin 3) ∈ A then wBu₁ else 0) +
      (if (2 : Fin 3) ∈ A then wAz else 0)) =
      (∑ A : Finset (Fin 3), if (0 : Fin 3) ∈ A then α A else 0) * wBu₀ +
      (∑ A : Finset (Fin 3), if (1 : Fin 3) ∈ A then α A else 0) * wBu₁ +
      (∑ A : Finset (Fin 3), if (2 : Fin 3) ∈ A then α A else 0) * wAz := by
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro A _
    split_ifs <;> ring
  rw [hsum] at hpay
  have p0 := mul_le_mul_of_nonneg_right t0 hu₀
  have p1 := mul_le_mul_of_nonneg_right t1 hu₁
  have p2 := mul_le_mul_of_nonneg_right t2 hz
  have hfin : (1 - 2 * d₁) ^ 2 * (wBu₀ + wBu₁ + (1 - 2 * d₂) ^ 2 * wAz) ≤ wAv := by
    have e : (1 - 2 * d₁) ^ 2 * (wBu₀ + wBu₁ + (1 - 2 * d₂) ^ 2 * wAz) = (1 - 2 * d₁) ^ 2 * wBu₀ +
        (1 - 2 * d₁) ^ 2 * wBu₁ + ((1 - 2 * d₁) * (1 - 2 * d₂)) ^ 2 * wAz := by ring
    rw [e]; linarith
  have h := mul_le_mul_of_nonneg_left hfin (sq_nonneg (1 - 2 * d₂'))
  calc _ = (1 - 2 * d₂') ^ 2 * ((1 - 2 * d₁) ^ 2 * (wBu₀ + wBu₁ + (1 - 2 * d₂) ^ 2 * wAz)) := by ring
    _ ≤ _ := h

/-- Weights that are at least `1` on the primary inputs and meet the split-independent requirement at every
gate whose weak input is fresh (read by that slot only). -/
def MeetsRequirement {n G : ℕ} (C : BoolCircuit n 3 G) (η : ℝ) (w : Fin (n + G) → ℝ) : Prop :=
  (∀ k : Fin n, 1 ≤ w (primW k)) ∧
    ∀ v : Fin G, (∀ v' j', pw C v' j' = pw C v 2 → v' = v ∧ j' = 2) →
      η * (w (pw C v 0) + w (pw C v 1) + w (pw C v 2)) ≤ w (gw v)

/-- The balanced read-once `f_25` formula with `G` gates: gate `g` reads wires `3g, 3g+1, 3g+2`. -/
def f25Tree (G : ℕ) (hG : 0 < G) : BoolCircuit (2 * G + 1) 3 G where
  inputs := fun g j => ⟨3 * g.1 + j.1, by omega⟩
  gateFn := fun _ => f25Fn
  outWire := gw ⟨G - 1, by omega⟩

lemma f25Tree_readOnce (G : ℕ) (hG : 0 < G) (v v' : Fin G) (j j' : Fin 3)
    (h : pw (f25Tree G hG) v' j' = pw (f25Tree G hG) v j) : v' = v ∧ j' = j := by
  have h1 : 3 * v'.1 + j'.1 = 3 * v.1 + j.1 := congrArg Fin.val h
  have := j.2; have := j'.2
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

/-- In the balanced tree the weight grows by a factor `3η` per level. -/
lemma f25Tree_growth {η : ℝ} (hη : 1 ≤ 3 * η) (D G : ℕ) (hG : 0 < G) (hGD : 2 * G + 1 = 3 ^ D)
    {w : Fin (2 * G + 1 + G) → ℝ} (hw : MeetsRequirement (f25Tree G hG) η w) (k r : ℕ) (hkr : k + r = D)
    (u : Fin (2 * G + 1 + G)) (hu : 3 ^ (D + 1) ≤ 2 * u.1 + 3 ^ (r + 1)) : (3 * η) ^ k ≤ w u := by
  induction k generalizing r u with
  | zero =>
    rw [pow_zero]
    obtain ⟨m, hm⟩ : ∃ m, u.1 = m := ⟨_, rfl⟩
    clear hu
    induction m using Nat.strong_induction_on generalizing u with
    | ind m ih =>
      rcases wire_cases u with ⟨k, rfl⟩ | ⟨v, rfl⟩
      · exact hw.1 k
      · have h1 : ∀ j, 1 ≤ w (pw (f25Tree G hG) v j) := fun j => by
          have hv : (pw (f25Tree G hG) v j).1 = 3 * v.1 + j.1 := rfl
          have hm' : 2 * G + 1 + v.1 = m := hm
          exact ih _ (by have := j.2; have := v.2; omega) _ rfl
        have h2 := hw.2 v fun v' j' h => f25Tree_readOnce G hG v v' 2 j' h
        have := h1 0; have := h1 1; have := h1 2
        nlinarith
  | succ k ih =>
    have hp1 : (3 : ℕ) ^ (D + 1) = 3 * 3 ^ D := by ring
    have hp2 : (3 : ℕ) ^ (r + 1 + 1) = 3 * 3 ^ (r + 1) := by ring
    have hp3 : (3 : ℕ) ^ (r + 1) ≤ 3 ^ D := Nat.pow_le_pow_right (by norm_num) (by omega)
    rcases wire_cases u with ⟨q, rfl⟩ | ⟨v, rfl⟩
    · exfalso
      have h1 : (primW q : Fin (2 * G + 1 + G)).1 = q.1 := rfl
      have := q.2; omega
    · have hv : (gw v : Fin (2 * G + 1 + G)).1 = 2 * G + 1 + v.1 := rfl
      have h1 : ∀ j, (3 * η) ^ k ≤ w (pw (f25Tree G hG) v j) := fun j => by
        have hj : (pw (f25Tree G hG) v j).1 = 3 * v.1 + j.1 := rfl
        exact ih (r + 1) (by omega) _ (by omega)
      have h2 := hw.2 v fun v' j' h => f25Tree_readOnce G hG v v' 2 j' h
      have := h1 0; have := h1 1; have := h1 2
      rw [pow_succ]
      nlinarith

/-- **Theorem 9(3)(c), pure `f_25` circuits.** If on every read-once circuit of `f_25` gates there are weights
meeting the requirement with output weight bounded by one constant `M`, then `3η ≤ 1`. -/
theorem pure_f25_forces {η M : ℝ}
    (h : ∀ (n G : ℕ) (C : BoolCircuit n 3 G), (∀ v, C.gateFn v = f25Fn) →
      (∀ v v' j j', pw C v' j' = pw C v j → v' = v ∧ j' = j) →
      ∃ w : Fin (n + G) → ℝ, MeetsRequirement C η w ∧ w C.outWire ≤ M) : 3 * η ≤ 1 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨D, hD⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hcon).eventually_gt_atTop M).exists
  have hodd : (3 : ℕ) ^ (D + 1) % 2 = 1 := by rw [Nat.pow_mod]; simp
  have hge : 3 ≤ (3 : ℕ) ^ (D + 1) := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨G, hG⟩ : ∃ G, 2 * G + 1 = 3 ^ (D + 1) := ⟨3 ^ (D + 1) / 2, by omega⟩
  have hG0 : 0 < G := by omega
  obtain ⟨w, hw, hM⟩ := h _ _ (f25Tree G hG0) (fun _ => rfl) (fun v v' j j' => f25Tree_readOnce G hG0 v v' j j')
  have h3 := f25Tree_growth hcon.le (D + 1) G hG0 hG hw (D + 1) 0 (by omega) (f25Tree G hG0).outWire (by
    have h4 : (f25Tree G hG0).outWire.1 = 2 * G + 1 + (G - 1) := rfl
    have h5 : (3 : ℕ) ^ (D + 1 + 1) = 3 * 3 ^ (D + 1) := by ring
    omega)
  have h5 : (3 * η) ^ D ≤ (3 * η) ^ (D + 1) := pow_le_pow_right₀ hcon.le (Nat.le_succ D)
  linarith

end InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport
