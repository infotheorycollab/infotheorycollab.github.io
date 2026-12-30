import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.CircuitRules

/-!
# Terminal Bound and Pinsker Step for the Circuit Functional

`tM_terminal` evaluates the functional once only primary inputs remain, and `sqSens_le_of_tM`
converts a bound at the output gate into a bound on the squared sensitivity of the circuit's
actual output probability `circuitOutputProb`.
-/

open scoped BigOperators
open InfoTheory
open InfoTheory.Problems.VonNeumannNoisyCircuitThreshold

namespace InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

lemma miRV_const {Ω 𝒰 𝒵 : Type*} [Fintype Ω] [Fintype 𝒰] [Fintype 𝒵] (P : ProbDist Ω)
    (U : Ω → 𝒰) (Z : Ω → 𝒵) (h : ∀ ω ω', Z ω = Z ω') : miRV P U Z ≤ 0 := by
  refine (miRV_mono P U (Z' := fun _ => ()) (fun ω ω' _ => h ω ω')).trans (le_of_eq ?_)
  unfold miRV
  rw [miNats_eq_lmi]
  unfold lmi
  simp

lemma sel_law {G : ℕ} (s : NoiseSplit) (b : Bool) :
    ((circP (G := G) s).map (fun ω => ω .sel)).pmf b = 1 / 2 := by
  have h := map_coord_xor (ncθ (G := G) s) (ncθ_nonneg s) (ncθ_le_one s) .sel false
  simp only [Bool.false_xor] at h
  unfold circP
  rw [h]
  cases b <;> simp [bscChannel, ProbDist.bernoulli, ncθ]
  norm_num

lemma miRV_sel_self {G : ℕ} (s : NoiseSplit) :
    miRV (circP (G := G) s) (fun ω => ω .sel) (fun ω => ω .sel) = Real.log 2 := by
  unfold miRV
  rw [← map_map (circP (G := G) s) (fun ω => ω .sel) (fun b => (b, b)), miNats_eq_lmi]
  have hm : (fun a b => (((circP (G := G) s).map (fun ω => ω .sel)).map (fun b => (b, b))).pmf (a, b)) =
      fun a b : Bool => if a = b then (1 / 2 : ℝ) else 0 := by
    funext a b
    rw [map_pmf]
    simp_rw [sel_law]
    cases a <;> cases b <;> simp
  rw [hm]
  unfold lmi
  simp only [Fintype.sum_bool]
  norm_num
  have hl : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
  rw [hl]; ring

/-- Terminal bound: once only primary inputs are observed, `∑_i I(U^{(i)}; X_I) ≤ |I| ln 2`. -/
theorem tM_terminal {n K G : ℕ} (s : NoiseSplit) (C : BoolCircuit n K G) (x : Fin n → Bool)
    (I : Finset (Fin n)) : tM s C x ⟨∅, ∅, I⟩ ≤ (I.card : ℝ) * Real.log 2 := by
  have hstep : ∀ i : Fin n, miRV (circP s) (fun ω => ω .sel) (obs C x i ⟨∅, ∅, I⟩) ≤
      if i ∈ I then Real.log 2 else 0 := by
    intro i
    split_ifs with hi
    · rw [← miRV_sel_self (G := G) s]
      apply miRV_mono
      intro ω ω' h
      rw [obs_eq_iff]
      exact ⟨by simp, by simp, fun k _ => by rw [h]⟩
    · apply miRV_const
      intro ω ω'
      rw [obs_eq_iff]
      refine ⟨by simp, by simp, fun k hk => ?_⟩
      have hki : k ≠ i := fun h => hi (h ▸ hk)
      have : ∀ b, inAt x i b k = x k := by
        intro b; unfold inAt flipInput; cases b <;> simp [hki]
      rw [this, this]
  unfold tM
  refine (Finset.sum_le_sum (fun i _ => hstep i)).trans (le_of_eq ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 2
  congr 1; ext i; simp

/-- Pinsker lower bound on the mutual information between a fair bit and a bit. -/
lemma miNats_ge_sq (Q : ProbDist (Bool × Bool)) (h : ∀ b, Q.fst.pmf b = 1 / 2) :
    1 / 2 * (2 * Q.pmf (false, true) - 2 * Q.pmf (true, true)) ^ 2 ≤ miNats Q := by
  rw [miNats_eq_sum_klNats]
  have hk : ∀ b, 2 * (2 * Q.pmf (b, true) - (Q.pmf (true, true) + Q.pmf (false, true))) ^ 2 ≤
      klNats (condDist Q b) Q.snd := by
    intro b
    have hp := Bridge.pinsker_inequality (condDist Q b) Q.snd (absCont_condDist_snd Q b)
    refine le_trans (le_of_eq ?_) hp
    have ht : (condDist Q b).pmf true = 2 * Q.pmf (b, true) := by
      unfold condDist
      rw [dif_pos (by rw [h]; norm_num)]
      simp only [h]; ring
    have hs : Q.snd.pmf true = Q.pmf (true, true) + Q.pmf (false, true) := by
      simp [ProbDist.snd, Fintype.sum_bool]
    have h1 := (condDist Q b).sum_one
    have h2 := Q.snd.sum_one
    rw [Fintype.sum_bool] at h1 h2
    have htv : tvDistance (condDist Q b) Q.snd =
        |2 * Q.pmf (b, true) - (Q.pmf (true, true) + Q.pmf (false, true))| := by
      unfold tvDistance
      rw [Fintype.sum_bool]
      have hf : (condDist Q b).pmf false - Q.snd.pmf false =
          -((condDist Q b).pmf true - Q.snd.pmf true) := by linarith
      rw [hf, abs_neg, ht, hs]; ring
    rw [htv, sq_abs]
  rw [Fintype.sum_bool, h, h]
  have h1 := hk true
  have h2 := hk false
  nlinarith

/-- Split of a configuration into selector and the two noise vectors. -/
def ncSplit (G : ℕ) : (NC G → Bool) ≃ Bool × (Fin G → Bool) × (Fin G → Bool) where
  toFun ω := (ω .sel, fun g => ω (.n1 g), fun g => ω (.n2 g))
  invFun p := fun k => match k with
    | .sel => p.1
    | .n1 g => p.2.1 g
    | .n2 g => p.2.2 g
  left_inv ω := by funext k; cases k <;> rfl
  right_inv p := rfl

/-- `NC G` as a sum type. -/
def ncSum (G : ℕ) : NC G ≃ Unit ⊕ (Fin G ⊕ Fin G) where
  toFun k := match k with
    | .sel => .inl ()
    | .n1 g => .inr (.inl g)
    | .n2 g => .inr (.inr g)
  invFun k := match k with
    | .inl _ => .sel
    | .inr (.inl g) => .n1 g
    | .inr (.inr g) => .n2 g
  left_inv k := by cases k <;> rfl
  right_inv k := by rcases k with _ | _ | _ <;> rfl

lemma circP_split {G : ℕ} (s : NoiseSplit) (p : Bool × (Fin G → Bool) × (Fin G → Bool)) :
    (circP s).pmf ((ncSplit G).symm p) = 1 / 2 * (bernWeight s.d₁ p.2.1 * bernWeight s.d₂ p.2.2) := by
  unfold circP prodBern
  dsimp only
  rw [← (ncSum G).symm.prod_comp, Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [Finset.univ_unique, Finset.prod_singleton, ncSum, Equiv.coe_fn_symm_mk, ncSplit, ncθ]
  unfold bernWeight
  congr 1
  split_ifs <;> norm_num

lemma sum_bern_xor {G : ℕ} (d₁ d₂ : ℝ) (F : (Fin G → Bool) → ℝ) :
    ∑ e₁ : Fin G → Bool, ∑ e₂ : Fin G → Bool, bernWeight d₁ e₁ * bernWeight d₂ e₂ *
      F (fun g => xor (e₁ g) (e₂ g)) =
    ∑ ζ : Fin G → Bool, bernWeight (d₁ + d₂ - 2 * d₁ * d₂) ζ * F ζ := by
  have hre : ∀ e₁ : Fin G → Bool, ∑ e₂ : Fin G → Bool, bernWeight d₁ e₁ * bernWeight d₂ e₂ *
      F (fun g => xor (e₁ g) (e₂ g)) =
      ∑ ζ : Fin G → Bool, bernWeight d₁ e₁ * bernWeight d₂ (fun g => xor (e₁ g) (ζ g)) * F ζ := by
    intro e₁
    let eq : (Fin G → Bool) ≃ (Fin G → Bool) :=
      { toFun := fun η g => xor (e₁ g) (η g)
        invFun := fun ζ g => xor (e₁ g) (ζ g)
        left_inv := fun η => by funext g; dsimp; cases e₁ g <;> cases η g <;> rfl
        right_inv := fun ζ => by funext g; dsimp; cases e₁ g <;> cases ζ g <;> rfl }
    rw [← eq.sum_comp]
    apply Finset.sum_congr rfl; intro ζ _
    have hinv : (fun g => xor (e₁ g) (eq ζ g)) = ζ := eq.left_inv ζ
    rw [hinv]; rfl
  simp_rw [hre]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro ζ _
  rw [← Finset.sum_mul, bernWeight_conv]

/-- Joint law of the selector and a noisy wire: the wire is evaluated at total gate noise `δ`. -/
lemma sel_wire_law {n K G : ℕ} (s : NoiseSplit) (C : BoolCircuit n K G) (x : Fin n → Bool)
    (i : Fin n) (w : Fin (n + G)) (b : Bool) :
    ((circP s).map (fun ω => (ω .sel, wireV C x i ω w))).pmf (b, true) =
      1 / 2 * ∑ η : Fin G → Bool, bernWeight s.δ η *
        (if wv C (inAt x i b) η w then 1 else 0) := by
  rw [map_pmf, ← (ncSplit G).symm.sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single b]
  · rw [Fintype.sum_prod_type]
    unfold NoiseSplit.δ
    rw [← sum_bern_xor, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro e₁ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro e₂ _
    rw [circP_split]
    have : wireV C x i ((ncSplit G).symm (b, e₁, e₂)) w =
        wv C (inAt x i b) (fun g => xor (e₁ g) (e₂ g)) w := rfl
    rw [this]
    have hsel : (ncSplit G).symm (b, e₁, e₂) .sel = b := rfl
    rw [hsel]
    cases wv C (inAt x i b) (fun g => xor (e₁ g) (e₂ g)) w <;> simp
  · intro c _ hc
    apply Finset.sum_eq_zero; intro p _
    rw [if_neg]
    intro h
    simp only [Prod.mk.injEq] at h
    exact hc h.1
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Pinsker step.** If `tM` at the output gate is at most `L`, the squared sensitivity of the
circuit at noise `δ₀ = d₁ + d₂ - 2 d₁ d₂` is at most `2 L`. -/
theorem sqSens_le_of_tM {n K G : ℕ} (s : NoiseSplit) (C : BoolCircuit n K G) (x : Fin n → Bool)
    {g₀ : Fin G} (hout : C.outWire = gw g₀) {L : ℝ} (h : tM s C x ⟨∅, {g₀}, ∅⟩ ≤ L) :
    squaredSensitivity C s.δ x ≤ 2 * L := by
  have hp : ∀ y, circuitOutputProb C s.δ y =
      ∑ η : Fin G → Bool, bernWeight s.δ η * (if wv C y η (gw g₀) then 1 else 0) := by
    intro y
    unfold circuitOutputProb bernWeight wv
    rw [← hout]
    apply Finset.sum_congr rfl; intro η _; ring
  have hstep : ∀ i : Fin n, 1 / 2 * (circuitOutputProb C s.δ x -
      circuitOutputProb C s.δ (flipInput x i)) ^ 2 ≤
      miRV (circP s) (fun ω => ω .sel) (obs C x i ⟨∅, {g₀}, ∅⟩) := by
    intro i
    have h1 : miRV (circP s) (fun ω => ω .sel) (fun ω => wireV C x i ω (gw g₀)) ≤
        miRV (circP s) (fun ω => ω .sel) (obs C x i ⟨∅, {g₀}, ∅⟩) := by
      apply miRV_mono
      intro ω ω' he
      rw [obs_eq_iff] at he
      exact he.2.1 g₀ (Finset.mem_singleton_self _)
    refine le_trans ?_ h1
    have hfst : ∀ b, ((circP s).map (fun ω => (ω .sel, wireV C x i ω (gw g₀)))).fst.pmf b = 1 / 2 := by
      intro b
      rw [← sel_law (G := G) s b]
      classical
      simp only [ProbDist.fst]
      simp_rw [map_pmf]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro ω _
      by_cases hb : ω .sel = b <;> simp [hb]
    have h2 := miNats_ge_sq _ hfst
    rw [sel_wire_law, sel_wire_law] at h2
    rw [hp, hp]
    refine le_trans (le_of_eq ?_) h2
    simp only [inAt]
    norm_num
    ring
  have hsum : 1 / 2 * squaredSensitivity C s.δ x ≤ tM s C x ⟨∅, {g₀}, ∅⟩ := by
    unfold squaredSensitivity tM
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => hstep i)
  linarith

/-- If the output wire is a primary input, the squared sensitivity is at most `1`. -/
lemma sqSens_primary {n K G : ℕ} (C : BoolCircuit n K G) (δ : ℝ) (x : Fin n → Bool) {k : Fin n}
    (hout : C.outWire = primW k) : squaredSensitivity C δ x ≤ 1 := by
  have hp : ∀ y, circuitOutputProb C δ y = if y k then 1 else 0 := by
    intro y
    unfold circuitOutputProb
    have : ∀ η : Fin G → Bool, evalWire C y η C.outWire.1 C.outWire.2 = y k := by
      intro η
      have := wv_prim C y η k
      rw [← hout] at this; exact this
    simp_rw [this, ← Finset.mul_sum]
    have h1 := sum_bernWeight (G := G) δ
    unfold bernWeight at h1
    rw [h1, mul_one]
  unfold squaredSensitivity
  simp_rw [hp]
  rw [Finset.sum_eq_single k]
  · unfold flipInput; cases x k <;> simp
  · intro i _ hik
    have : flipInput x i k = x k := by unfold flipInput; simp [Ne.symm hik]
    rw [this]; simp
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Reduction of a uniform squared-sensitivity bound to a bound on the output-gate functional. -/
theorem sqSens_le_of_tM_all {n K G : ℕ} (s : NoiseSplit) (C : BoolCircuit n K G)
    (x : Fin n → Bool) {L : ℝ} (hL : 1 ≤ 2 * L)
    (h : ∀ g₀ : Fin G, C.outWire = gw g₀ → tM s C x ⟨∅, {g₀}, ∅⟩ ≤ L) :
    squaredSensitivity C s.δ x ≤ 2 * L := by
  rcases wire_cases C.outWire with ⟨k, hk⟩ | ⟨g, hg⟩
  · exact (sqSens_primary C s.δ x hk).trans hL
  · exact sqSens_le_of_tM s C x hg (h g hg)

end InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport
