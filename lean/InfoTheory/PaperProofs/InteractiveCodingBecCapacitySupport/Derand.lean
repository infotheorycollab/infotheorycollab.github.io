import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.PrivateCapacity
import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.FiniteInfo
import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.MaskMoments
import Mathlib.Analysis.Complex.ExponentialBounds

open Filter Set
open scoped BigOperators Classical Topology

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

/-! ### Hoeffding's lemma and inequality for bounded finite random variables -/

private theorem hoeffding_cgf_bound {μ t : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (ht : 0 ≤ t) :
    Real.exp (-t * μ) * (1 - μ + μ * Real.exp t) ≤ Real.exp (t ^ 2 / 8) := by
  have hpos : ∀ s : ℝ, 0 < 1 - μ + μ * Real.exp s := by
    intro s
    rcases hμ0.eq_or_lt with rfl | hμpos
    · norm_num
    · have hexp : 0 < Real.exp s := Real.exp_pos s
      nlinarith
  -- Equivalent to `g(t) := log(1 - μ + μ e^t) - μ t ≤ t^2 / 8`.
  have hgoal : Real.log (1 - μ + μ * Real.exp t) - μ * t ≤ t ^ 2 / 8 := by
    let g : ℝ → ℝ := fun s => Real.log (1 - μ + μ * Real.exp s) - μ * s
    let g' : ℝ → ℝ := fun s => (μ * Real.exp s) / (1 - μ + μ * Real.exp s) - μ
    have hg_deriv : ∀ s : ℝ, HasDerivAt g (g' s) s := by
      intro s
      have h1 : HasDerivAt (fun x : ℝ => 1 - μ + μ * Real.exp x) (μ * Real.exp s) s := by
        simpa using ((Real.hasDerivAt_exp s).const_mul μ).const_add (1 - μ)
      have h2 : HasDerivAt (fun x : ℝ => Real.log (1 - μ + μ * Real.exp x))
          ((1 - μ + μ * Real.exp s)⁻¹ * (μ * Real.exp s)) s := by
        simpa [Function.comp_def] using (Real.hasDerivAt_log (hpos s).ne').comp s h1
      have h3 : HasDerivAt (fun x : ℝ => μ * x) μ s := by
        simpa using (hasDerivAt_id' s).const_mul μ
      refine (h2.sub h3).congr_deriv ?_
      dsimp only [g']
      ring
    have hg'_deriv : ∀ s : ℝ,
        HasDerivAt g' (((μ * Real.exp s) / (1 - μ + μ * Real.exp s)) *
          (1 - (μ * Real.exp s) / (1 - μ + μ * Real.exp s))) s := by
      intro s
      have hnum : HasDerivAt (fun x : ℝ => μ * Real.exp x) (μ * Real.exp s) s := by
        simpa using (Real.hasDerivAt_exp s).const_mul μ
      have hden : HasDerivAt (fun x : ℝ => 1 - μ + μ * Real.exp x) (μ * Real.exp s) s := by
        simpa using hnum.const_add (1 - μ)
      have hq := (hnum.div hden (hpos s).ne').sub_const μ
      refine hq.congr_deriv ?_
      field_simp [(hpos s).ne']
    have hg'_le : ∀ s : ℝ, 0 ≤ s → g' s ≤ s / 4 := by
      intro s hs
      let h1 : ℝ → ℝ := fun x => x / 4 - g' x
      have hh1_deriv : ∀ x : ℝ, HasDerivAt h1
          (1 / 4 - ((μ * Real.exp x) / (1 - μ + μ * Real.exp x)) *
            (1 - (μ * Real.exp x) / (1 - μ + μ * Real.exp x))) x := by
        intro x
        have hx : HasDerivAt (fun z : ℝ => z / 4) (1 / 4) x := by
          simpa using (hasDerivAt_id' x).div_const (4 : ℝ)
        exact hx.sub (hg'_deriv x)
      have hmono : MonotoneOn h1 (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact fun x _ => (hh1_deriv x).continuousAt.continuousWithinAt
        · exact fun x _ => (hh1_deriv x).differentiableAt.differentiableWithinAt
        · intro x _
          rw [(hh1_deriv x).deriv]
          have hsq : 0 ≤ ((μ * Real.exp x) / (1 - μ + μ * Real.exp x) - 1 / 2) ^ 2 := sq_nonneg _
          linarith
      have h0 : h1 0 ≤ h1 s := hmono (Set.mem_Ici.mpr le_rfl) hs hs
      have hz : h1 0 = 0 := by simp [h1, g', Real.exp_zero]
      have h0' : 0 ≤ s / 4 - g' s := by simpa [h1, hz] using h0
      linarith
    let h2 : ℝ → ℝ := fun x => x ^ 2 / 8 - g x
    have hh2_deriv : ∀ x : ℝ, HasDerivAt h2 (x / 4 - g' x) x := by
      intro x
      have hx : HasDerivAt (fun z : ℝ => z ^ 2 / 8) (x / 4) x := by
        have hp := (hasDerivAt_pow 2 x).div_const (8 : ℝ)
        exact hp.congr_deriv (by ring)
      exact hx.sub (hg_deriv x)
    have hmono2 : MonotoneOn h2 (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact fun x _ => (hh2_deriv x).continuousAt.continuousWithinAt
      · exact fun x _ => (hh2_deriv x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        rw [(hh2_deriv x).deriv]
        linarith [hg'_le x hx.le]
    have h0 : h2 0 ≤ h2 t := hmono2 (Set.mem_Ici.mpr le_rfl) ht ht
    have hz : h2 0 = 0 := by simp [h2, g, Real.exp_zero, Real.log_one]
    have h0' : 0 ≤ t ^ 2 / 8 - g t := by simpa [h2, hz] using h0
    dsimp only [g] at h0'
    linarith
  have hexp := Real.exp_le_exp.mpr hgoal
  rw [Real.exp_sub, Real.exp_log (hpos t)] at hexp
  rw [div_eq_mul_inv, ← Real.exp_neg, mul_comm, show -(μ * t) = -t * μ by ring] at hexp
  exact hexp

theorem hoeffding_lemma {α : Type*} [Fintype α] (P : ProbDist α)
    (f : α → ℝ) (hf0 : ∀ a, 0 ≤ f a) (hf1 : ∀ a, f a ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    distExpect P (fun a => Real.exp (t * (f a - distExpect P f))) ≤ Real.exp (t ^ 2 / 8) := by
  let μ := distExpect P f
  have hμ0 : 0 ≤ μ := distExpect_nonneg P hf0
  have hμ1 : μ ≤ 1 := (distExpect_mono P hf1).trans_eq (distExpect_const P 1)
  have hconv : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → Real.exp (t * x) ≤ (1 - x) + x * Real.exp t := by
    intro x hx0 hx1
    have h := (convexOn_exp).2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
      (sub_nonneg.mpr hx1) hx0 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
    simpa [mul_comm t x] using h
  have h1 : distExpect P (fun a => Real.exp (t * (f a - μ))) =
      Real.exp (-t * μ) * distExpect P (fun a => Real.exp (t * f a)) := by
    rw [← distExpect_const_mul]
    congr 1
    funext a
    rw [← Real.exp_add]
    congr 1
    ring
  have h2 : distExpect P (fun a => Real.exp (t * f a)) ≤ 1 - μ + μ * Real.exp t := by
    calc distExpect P (fun a => Real.exp (t * f a))
        ≤ distExpect P (fun a => (1 - f a) + f a * Real.exp t) :=
          distExpect_mono P fun a => hconv (f a) (hf0 a) (hf1 a)
      _ = 1 - μ + μ * Real.exp t := by
          rw [distExpect_add, distExpect_sub, distExpect_const]
          have hmul : distExpect P (fun a => f a * Real.exp t) = μ * Real.exp t := by
            simpa only [mul_comm (Real.exp t)] using distExpect_const_mul P (Real.exp t) f
          rw [hmul]
  rw [h1]
  exact (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans (hoeffding_cgf_bound hμ0 hμ1 ht)

/-- Expectation of a product over an i.i.d. distribution factors as a power. -/
theorem distExpect_iid_prod {α : Type*} [Fintype α] (P : ProbDist α) (L : ℕ) (g : α → ℝ) :
    distExpect (Bridge.iidDist P L) (fun ks => ∏ u : Fin L, g (ks u)) =
      (distExpect P g) ^ L := by
  unfold distExpect Bridge.iidDist
  dsimp only
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (_ : Fin L) (a : α) => P.pmf a * g a)).symm.trans (by simp)

/-- Hoeffding's upper tail inequality for `L` i.i.d. `[0, 1]`-valued random variables. -/
theorem hoeffding_iid_upper {α : Type*} [Fintype α] (P : ProbDist α) (L : ℕ)
    (f : α → ℝ) (hf0 : ∀ a, 0 ≤ f a) (hf1 : ∀ a, f a ≤ 1) {η : ℝ} (hη : 0 < η) :
    distProb (Bridge.iidDist P L)
        (fun ks => distExpect P f + η < (∑ u : Fin L, f (ks u)) / (L : ℝ)) ≤
      Real.exp (-2 * (L : ℝ) * η ^ 2) := by
  rcases Nat.eq_zero_or_pos L with rfl | hLpos
  · simp only [Nat.cast_zero, div_zero, mul_zero, zero_mul, Real.exp_zero]
    exact distProb_le_one _ _
  have hL : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hLpos
  let μ := distExpect P f
  let t : ℝ := 4 * η
  have ht : 0 ≤ t := by linarith
  have hmarkov := distMarkov (Bridge.iidDist P L)
    (f := fun ks => Real.exp (t * ∑ u : Fin L, (f (ks u) - μ)))
    (fun _ => (Real.exp_pos _).le) (c := Real.exp (t * (L : ℝ) * η)) (Real.exp_pos _)
  have hprob_le : distProb (Bridge.iidDist P L)
      (fun ks => μ + η < (∑ u : Fin L, f (ks u)) / (L : ℝ)) ≤
      distProb (Bridge.iidDist P L)
        (fun ks => Real.exp (t * (L : ℝ) * η) ≤ Real.exp (t * ∑ u : Fin L, (f (ks u) - μ))) := by
    unfold distProb
    apply distExpect_mono
    intro ks
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      apply h2
      apply Real.exp_le_exp.mpr
      have hsum : (L : ℝ) * (μ + η) < ∑ u : Fin L, f (ks u) := by
        have := (lt_div_iff₀ hL).mp h1
        linarith
      have hsub : ∑ u : Fin L, (f (ks u) - μ) = (∑ u : Fin L, f (ks u)) - (L : ℝ) * μ := by
        simp [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [hsub]
      nlinarith
    · norm_num
    · exact le_rfl
  have hexp_eq : distExpect (Bridge.iidDist P L)
      (fun ks => Real.exp (t * ∑ u : Fin L, (f (ks u) - μ))) =
      (distExpect P (fun a => Real.exp (t * (f a - μ)))) ^ L := by
    rw [← distExpect_iid_prod]
    congr 1
    funext ks
    rw [Finset.mul_sum, Real.exp_sum]
  have hmgf : (distExpect P (fun a => Real.exp (t * (f a - μ)))) ^ L ≤
      Real.exp ((L : ℝ) * (t ^ 2 / 8)) := by
    calc (distExpect P (fun a => Real.exp (t * (f a - μ)))) ^ L
        ≤ (Real.exp (t ^ 2 / 8)) ^ L :=
          pow_le_pow_left₀ (distExpect_nonneg P fun _ => (Real.exp_pos _).le)
            (hoeffding_lemma P f hf0 hf1 ht) L
      _ = Real.exp ((L : ℝ) * (t ^ 2 / 8)) := by rw [← Real.exp_nat_mul]
  have hdiv := (le_div_iff₀' (Real.exp_pos (t * (L : ℝ) * η))).mpr
    (hmarkov.trans (hexp_eq.trans_le hmgf))
  rw [← Real.exp_sub] at hdiv
  refine hprob_le.trans (hdiv.trans_eq ?_)
  congr 1
  dsimp only [t]
  ring

/-- Probabilistic-method existence of a good deterministic list of `L` masks. -/
theorem exists_good_mask_list {T M L : ℕ}
    (f : (Fin T → Bool) → (Fin M → Bool) → ℝ)
    (hf0 : ∀ z k, 0 ≤ f z k) (hf1 : ∀ z k, f z k ≤ 1)
    {δ η : ℝ} (hη : 0 < η)
    (hmean : ∀ z, distExpect (ProbDist.uniform : ProbDist (Fin M → Bool)) (f z) ≤ δ)
    (hunion : (2 : ℝ) ^ T * Real.exp (-2 * (L : ℝ) * η ^ 2) < 1) :
    ∃ ks : Fin L → (Fin M → Bool),
      ∀ z : Fin T → Bool, (∑ u : Fin L, f z (ks u)) / (L : ℝ) ≤ δ + η := by
  let Q := Bridge.iidDist (ProbDist.uniform : ProbDist (Fin M → Bool)) L
  have hbad_z : ∀ z : Fin T → Bool,
      distProb Q (fun ks => δ + η < (∑ u : Fin L, f z (ks u)) / (L : ℝ)) ≤
        Real.exp (-2 * (L : ℝ) * η ^ 2) := by
    intro z
    have hmono : distProb Q (fun ks => δ + η < (∑ u : Fin L, f z (ks u)) / (L : ℝ)) ≤
        distProb Q (fun ks => distExpect ProbDist.uniform (f z) + η <
          (∑ u : Fin L, f z (ks u)) / (L : ℝ)) := by
      unfold distProb
      apply distExpect_mono
      intro ks
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; exact h2 (lt_of_le_of_lt (add_le_add_left (hmean z) η) h1)
      · norm_num
      · exact le_rfl
    exact hmono.trans (hoeffding_iid_upper ProbDist.uniform L (f z) (hf0 z) (hf1 z) hη)
  have hbad_any : distProb Q (fun ks => ∃ z : Fin T → Bool,
      δ + η < (∑ u : Fin L, f z (ks u)) / (L : ℝ)) < 1 := by
    have hle : distProb Q (fun ks => ∃ z : Fin T → Bool,
        δ + η < (∑ u : Fin L, f z (ks u)) / (L : ℝ)) ≤
        ∑ z : Fin T → Bool, distProb Q (fun ks => δ + η < (∑ u : Fin L, f z (ks u)) / (L : ℝ)) := by
      unfold distProb
      rw [← distExpect_finset_sum]
      apply distExpect_mono
      intro ks
      split_ifs with h
      · obtain ⟨z, hz⟩ := h
        calc (1 : ℝ) = (if δ + η < (∑ u : Fin L, f z (ks u)) / (L : ℝ) then 1 else 0) := by
              simp [hz]
          _ ≤ ∑ z' : Fin T → Bool,
                if δ + η < (∑ u : Fin L, f z' (ks u)) / (L : ℝ) then 1 else 0 :=
              Finset.single_le_sum (f := fun z' : Fin T → Bool =>
                if δ + η < (∑ u : Fin L, f z' (ks u)) / (L : ℝ) then (1 : ℝ) else 0)
                (fun z' _ => by split_ifs <;> norm_num) (Finset.mem_univ z)
      · exact Finset.sum_nonneg fun z' _ => by split_ifs <;> norm_num
    have hcard : (Fintype.card (Fin T → Bool) : ℝ) = (2 : ℝ) ^ T := by
      simp [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    calc distProb Q _ ≤ ∑ _z : Fin T → Bool, Real.exp (-2 * (L : ℝ) * η ^ 2) :=
          hle.trans (Finset.sum_le_sum fun z _ => hbad_z z)
      _ = (2 : ℝ) ^ T * Real.exp (-2 * (L : ℝ) * η ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      _ < 1 := hunion
  by_contra hall
  push_neg at hall
  have h1 : distProb Q (fun ks => ∃ z : Fin T → Bool,
      δ + η < (∑ u : Fin L, f z (ks u)) / (L : ℝ)) = 1 := by
    unfold distProb
    conv_rhs => rw [← distExpect_const Q 1]
    congr 1
    funext ks
    exact ite_eq_left (hall ks)
  linarith

/-! ### Prefix-repetition private-coin wrapper -/

private theorem geom_sum_two_lt (b : ℕ) : ∑ i ∈ Finset.range b, 2 ^ i < 2 ^ b := by
  induction b with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

/-- Decode a `b`-bit index from a prefix of `b * r` slots where each bit is repeated `r` times. -/
private def decodePrefixIndex (b r : ℕ) (obs : Fin (b * r) → Option Bool) : Fin (2 ^ b) :=
  let bit (i : Fin b) : Bool :=
    match (List.ofFn fun j : Fin r => obs ⟨i.val * r + j.val, by
      calc i.val * r + j.val < i.val * r + r := Nat.add_lt_add_left j.isLt _
        _ = (i.val + 1) * r := by ring
        _ ≤ b * r := Nat.mul_le_mul_right r i.isLt⟩).findSome? id with
    | some v => v
    | none => false
  let val : ℕ := ∑ i : Fin b, cond (bit i) (2 ^ i.val) 0
  ⟨val, by
    have hle : val ≤ ∑ i ∈ Finset.range b, 2 ^ i := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => 2 ^ i)]
      exact Finset.sum_le_sum fun i _ => by cases bit i <;> simp
    exact lt_of_le_of_lt hle (geom_sum_two_lt b)⟩

/-- A `b`-bit index `u < 2^b` is reconstructed from its `Nat.testBit` values. -/
private theorem sum_testBit_eq (b : ℕ) (u : Fin (2 ^ b)) :
    (∑ i : Fin b, if u.val.testBit i.val then 2 ^ i.val else 0) = u.val := by
  have h (n : ℕ) : ∀ m < 2 ^ n, (∑ i ∈ Finset.range n, if m.testBit i then 2 ^ i else 0) = m := by
    induction n with
    | zero =>
      intro m hm
      simp at hm ⊢
      omega
    | succ k ih =>
      intro m hm
      rw [Finset.sum_range_succ']
      have hdiv : m / 2 < 2 ^ k := by
        rw [pow_succ'] at hm
        omega
      have hshift : (∑ i ∈ Finset.range k, if m.testBit (i + 1) then 2 ^ (i + 1) else 0) =
          2 * ∑ i ∈ Finset.range k, if (m / 2).testBit i then 2 ^ i else 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Nat.testBit_div_two]
        split_ifs <;> ring
      rw [hshift, ih (m / 2) hdiv, Nat.testBit_zero]
      simp only [pow_zero]
      by_cases hodd : m % 2 = 1
      · simp [hodd]; omega
      · have heven : m % 2 = 0 := by omega
        simp [heven]; omega
  rw [Fin.sum_univ_eq_sum_range (fun i => if u.val.testBit i then 2 ^ i else 0)]
  exact h b u.val u.isLt

/-- Prefix good event: every one of the `b` repeated index bits has at least one unerased copy. -/
private def prefixGood (b r N₀ : ℕ) (e : Fin (b * r + N₀) → Bool) : Prop :=
  ∀ i : Fin b, ∃ j : Fin r, e ⟨i.val * r + j.val, by
    calc i.val * r + j.val < i.val * r + r := Nat.add_lt_add_left j.isLt _
      _ = (i.val + 1) * r := by ring
      _ ≤ b * r := Nat.mul_le_mul_right r i.isLt
      _ ≤ b * r + N₀ := Nat.le_add_right _ _⟩ = false

/-- Build a private-coin simulation from a list of `2^b` fixed-schedule deterministic strategies
by prepending `b * r` Alice repetition slots to transmit the random index `u ∈ Fin (2^b)`. -/
noncomputable def prefixPrivateSim {X Y : Type*} {T N₀ : ℕ} (b r : ℕ) (hr : 0 < r)
    (sched₀ : Fin N₀ → Bool)
    (strat : Fin (2 ^ b) → OrderedStrategy X Y T N₀)
    (_hsched : ∀ u, (strat u).schedule = sched₀) :
    PrivateSimulation X Y T (b * r + N₀) where
  schedule t := if h : t.val < b * r then false else sched₀ ⟨t.val - b * r, by omega⟩
  aliceTapes := 2 ^ b
  bobTapes := 1
  aliceLaw := ProbDist.uniform
  bobLaw := ProbDist.uniform
  alice u :=
    { encode := fun t x hist =>
        if h : t.val < b * r then
          u.val.testBit (t.val / r)
        else
          (strat u).alice ⟨t.val - b * r, by omega⟩ x
            (fun i => hist ⟨b * r + i.val, by have hi := i.isLt; dsimp only at hi; omega⟩)
      decode := fun x hist =>
        (strat u).decodeAlice x (fun i => hist ⟨b * r + i.val, by omega⟩) }
  bob _ :=
    { encode := fun t y hist =>
        if h : t.val < b * r then
          false
        else
          let uhat := decodePrefixIndex b r (fun i => hist ⟨i.val, by omega⟩)
          (strat uhat).bob ⟨t.val - b * r, by omega⟩ y
            (fun i => hist ⟨b * r + i.val, by have hi := i.isLt; dsimp only at hi; omega⟩)
      decode := fun y hist =>
        let uhat := decodePrefixIndex b r (fun i => hist ⟨i.val, by omega⟩)
        (strat uhat).decodeBob y (fun i => hist ⟨b * r + i.val, by omega⟩) }

private theorem prefixPrivateSim_decode_eq {X Y : Type*} {T N₀ : ℕ} (b r : ℕ) (hr : 0 < r)
    (sched₀ : Fin N₀ → Bool) (strat : Fin (2 ^ b) → OrderedStrategy X Y T N₀)
    (hsched : ∀ u, (strat u).schedule = sched₀)
    (u : Fin (2 ^ b)) (x : X) (y : Y) (e : Fin (b * r + N₀) → Bool)
    (hgood : prefixGood b r N₀ e) :
    let sim := prefixPrivateSim b r hr sched₀ strat hsched
    decodePrefixIndex b r (fun i =>
      heard sim.schedule true (Nat.le_add_right (b * r) N₀)
        (sim.fixed u ⟨0, Nat.one_pos⟩ |>.run x y e (b * r) (Nat.le_add_right (b * r) N₀)) i) = u := by
  intro sim
  apply Fin.ext
  unfold decodePrefixIndex
  dsimp only
  suffices hbit : ∀ i : Fin b,
      (match (List.ofFn fun j : Fin r =>
        heard sim.schedule true (Nat.le_add_right (b * r) N₀)
          ((sim.fixed u ⟨0, Nat.one_pos⟩).run x y e (b * r) (Nat.le_add_right (b * r) N₀))
          ⟨i.val * r + j.val, by
            calc i.val * r + j.val < i.val * r + r := Nat.add_lt_add_left j.isLt _
              _ = (i.val + 1) * r := by ring
              _ ≤ b * r := Nat.mul_le_mul_right r i.isLt⟩).findSome? id with
      | some v => v
      | none => false) = u.val.testBit i.val by
    have hsum : (∑ i : Fin b, cond (u.val.testBit i.val) (2 ^ i.val) 0) =
        ∑ i : Fin b, if u.val.testBit i.val then 2 ^ i.val else 0 := by
      apply Finset.sum_congr rfl; intro i _; cases u.val.testBit i.val <;> rfl
    simpa [hbit, hsum] using sum_testBit_eq b u
  intro i
  have hslot (j : Fin r) :
      let idx : Fin (b * r) := ⟨i.val * r + j.val, by
        calc i.val * r + j.val < i.val * r + r := Nat.add_lt_add_left j.isLt _
          _ = (i.val + 1) * r := by ring
          _ ≤ b * r := Nat.mul_le_mul_right r i.isLt⟩
      let full : Fin (b * r + N₀) := ⟨idx.val, lt_of_lt_of_le idx.isLt (Nat.le_add_right _ _)⟩
      heard sim.schedule true (Nat.le_add_right (b * r) N₀)
        ((sim.fixed u ⟨0, Nat.one_pos⟩).run x y e (b * r) (Nat.le_add_right (b * r) N₀)) idx =
        if e full then none else some (u.val.testBit i.val) := by
    intro idx full
    have hlt : full.val < b * r := idx.isLt
    have hsch : sim.schedule full = false := by simp [sim, prefixPrivateSim, hlt]
    have hrun := (sim.fixed u ⟨0, Nat.one_pos⟩).run_castLE x y e
      (Nat.succ_le_of_lt idx.isLt) (Nat.le_add_right (b * r) N₀) (Fin.last idx.val)
    have hlast := (sim.fixed u ⟨0, Nat.one_pos⟩).run_last x y e full
    have hobs : (sim.fixed u ⟨0, Nat.one_pos⟩).run x y e (b * r) (Nat.le_add_right (b * r) N₀) idx =
        if e full then none else some (u.val.testBit i.val) := by
      have heq : (sim.fixed u ⟨0, Nat.one_pos⟩).run x y e (b * r) (Nat.le_add_right (b * r) N₀) idx =
          (sim.fixed u ⟨0, Nat.one_pos⟩).run x y e (full.val + 1)
            (Nat.succ_le_of_lt full.isLt) (Fin.last full.val) := by
        have hidx : Fin.castLE (Nat.succ_le_of_lt idx.isLt) (Fin.last idx.val) = idx := Fin.ext rfl
        rw [← hidx]
        exact hrun
      rw [heq, hlast]
      have hsend : (sim.fixed u ⟨0, Nat.one_pos⟩).send x y full
          ((sim.fixed u ⟨0, Nat.one_pos⟩).run x y e full.val full.isLt.le) = u.val.testBit i.val := by
        simp only [OrderedStrategy.send, PrivateSimulation.fixed, sim, prefixPrivateSim, hlt]
        have hdiv : (i.val * r + j.val) / r = i.val := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt j.isLt, zero_add]
        simp [full, idx, hdiv]
      rw [hsend]
    have hcast_idx : Fin.castLE (Nat.le_add_right (b * r) N₀) idx = full := Fin.ext rfl
    simp [heard, hcast_idx, hsch, hobs]
  obtain ⟨j₀, hj₀⟩ := hgood i
  let f : Fin r → Option Bool := fun j =>
    heard sim.schedule true (Nat.le_add_right (b * r) N₀)
      ((sim.fixed u ⟨0, Nat.one_pos⟩).run x y e (b * r) (Nat.le_add_right (b * r) N₀))
      ⟨i.val * r + j.val, by
        calc i.val * r + j.val < i.val * r + r := Nat.add_lt_add_left j.isLt _
          _ = (i.val + 1) * r := by ring
          _ ≤ b * r := Nat.mul_le_mul_right r i.isLt⟩
  have hf_all : ∀ j : Fin r, f j = none ∨ f j = some (u.val.testBit i.val) := by
    intro j
    have hs := hslot j
    dsimp only [f]
    rw [hs]
    cases e _ <;> simp
  have hf_some : f j₀ = some (u.val.testBit i.val) := by
    have hs := hslot j₀
    dsimp only [f]
    rw [hs, hj₀]
    rfl
  cases hfind : (List.ofFn f).findSome? id with
  | none =>
    have hmem : some (u.val.testBit i.val) ∈ List.ofFn f := by
      rw [← hf_some]
      exact List.mem_ofFn.mpr ⟨j₀, rfl⟩
    have hnone := List.findSome?_eq_none_iff.mp hfind _ hmem
    simp at hnone
  | some v =>
    obtain ⟨x_el, hx_mem, hx_id⟩ := List.exists_of_findSome?_eq_some hfind
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx_mem
    rcases hf_all j with h0 | h1
    · rw [h0] at hx_id; simp at hx_id
    · rw [h1] at hx_id; simp at hx_id; exact hx_id.symm

/-- On `prefixGood`, the suffix execution of `prefixPrivateSim` agrees identically with `strat u`. -/
private theorem prefixPrivateSim_outputs_eq {X Y : Type*} {T N₀ : ℕ} (b r : ℕ) (hr : 0 < r)
    (sched₀ : Fin N₀ → Bool) (strat : Fin (2 ^ b) → OrderedStrategy X Y T N₀)
    (hsched : ∀ u, (strat u).schedule = sched₀)
    (u : Fin (2 ^ b)) (x : X) (y : Y) (e : Fin (b * r + N₀) → Bool)
    (hgood : prefixGood b r N₀ e) :
    let sim := prefixPrivateSim b r hr sched₀ strat hsched
    let e₀ : Fin N₀ → Bool := fun i => e ⟨b * r + i.val, by omega⟩
    (sim.fixed u ⟨0, Nat.one_pos⟩).outputs x y e = (strat u).outputs x y e₀ := by
  intro sim e₀
  have hrun_eq : ∀ (k : ℕ) (hk : k ≤ N₀) (i : Fin k),
      (sim.fixed u ⟨0, Nat.one_pos⟩).run x y e (b * r + k) (Nat.add_le_add_left hk _)
        ⟨b * r + i.val, by omega⟩ = (strat u).run x y e₀ k hk i := by
    intro k
    induction k with
    | zero => intro _ i; exact Fin.elim0 i
    | succ k ih =>
      intro hk i
      have hk' : k ≤ N₀ := Nat.le_of_succ_le hk
      by_cases hi : i.val < k
      · let i' : Fin k := ⟨i.val, hi⟩
        have hi_lt : b * r + i.val < b * r + k := Nat.add_lt_add_left hi _
        have h1 := (sim.fixed u ⟨0, Nat.one_pos⟩).run_castSucc x y e
          (Nat.add_le_add_left hk (b * r)) ⟨b * r + i.val, hi_lt⟩
        have h2 := (strat u).run_castSucc x y e₀ hk i'
        exact h1.trans ((ih hk' i').trans h2.symm)
      · have hik : i.val = k := by omega
        have hi_eq : i = Fin.last k := Fin.ext hik
        subst hi_eq
        let t₀ : Fin N₀ := ⟨k, hk⟩
        let t : Fin (b * r + N₀) := ⟨b * r + k, by omega⟩
        have h1 := (sim.fixed u ⟨0, Nat.one_pos⟩).run_last x y e t
        have h2 := (strat u).run_last x y e₀ t₀
        change (sim.fixed u ⟨0, Nat.one_pos⟩).run x y e (t.val + 1) t.isLt (Fin.last t.val) =
          (strat u).run x y e₀ (t₀.val + 1) t₀.isLt (Fin.last t₀.val)
        rw [h1, h2]
        have he : e t = e₀ t₀ := rfl
        rw [he]
        have hlt : ¬ (t.val < b * r) := by dsimp [t]; omega
        have hsch : (sim.fixed u ⟨0, Nat.one_pos⟩).schedule t = (strat u).schedule t₀ := by
          simp [sim, prefixPrivateSim, PrivateSimulation.fixed, hlt, hsched u, t, t₀]
        have hprior : ∀ (party : Bool) (j : Fin k),
            heard sim.schedule party (Nat.add_le_add_left hk' (b * r))
              ((sim.fixed u ⟨0, Nat.one_pos⟩).run x y e (b * r + k) (Nat.add_le_add_left hk' _))
              ⟨b * r + j.val, by omega⟩ =
            heard (strat u).schedule party hk' ((strat u).run x y e₀ k hk') j := by
          intro party j
          have hltj : ¬ (b * r + j.val < b * r) := by omega
          have hschj : sim.schedule ⟨b * r + j.val, by omega⟩ = (strat u).schedule ⟨j.val, by omega⟩ := by
            simp [sim, prefixPrivateSim, hltj, hsched u]
          unfold heard
          have hc1 : Fin.castLE (Nat.add_le_add_left hk' (b * r)) ⟨b * r + j.val, by omega⟩ =
              ⟨b * r + j.val, by omega⟩ := rfl
          have hc2 : Fin.castLE hk' j = ⟨j.val, by omega⟩ := rfl
          rw [hc1, hc2, hschj]
          split_ifs
          · rfl
          · exact ih hk' j
        have hdec : decodePrefixIndex b r (fun j =>
            heard sim.schedule true t.isLt.le
              ((sim.fixed u ⟨0, Nat.one_pos⟩).run x y e t.val t.isLt.le)
              ⟨j.val, by omega⟩) = u := by
          have hcast : (fun j : Fin (b * r) =>
              heard sim.schedule true t.isLt.le
                ((sim.fixed u ⟨0, Nat.one_pos⟩).run x y e t.val t.isLt.le) ⟨j.val, by omega⟩) =
              fun j => heard sim.schedule true (Nat.le_add_right (b * r) N₀)
                ((sim.fixed u ⟨0, Nat.one_pos⟩).run x y e (b * r) (Nat.le_add_right (b * r) N₀)) j := by
            funext j
            unfold heard
            have hc : Fin.castLE t.isLt.le (⟨j.val, by omega⟩ : Fin t.val) =
                Fin.castLE (Nat.le_add_right (b * r) N₀) j := Fin.ext rfl
            rw [hc]
            split_ifs
            · rfl
            · exact (sim.fixed u ⟨0, Nat.one_pos⟩).run_castLE x y e (Nat.le_add_right (b * r) k) t.isLt.le j
          rw [hcast]
          exact prefixPrivateSim_decode_eq b r hr sched₀ strat hsched u x y e hgood
        have hsend : (sim.fixed u ⟨0, Nat.one_pos⟩).send x y t
            ((sim.fixed u ⟨0, Nat.one_pos⟩).run x y e t.val t.isLt.le) =
            (strat u).send x y t₀ ((strat u).run x y e₀ t₀.val t₀.isLt.le) := by
          have halice_congr : ∀ (t₁ t₂ : Fin N₀) (ht : t₁ = t₂)
              (h₁ : Fin t₁.val → Option Bool) (h₂ : Fin t₂.val → Option Bool),
              (∀ j : Fin t₁.val, h₁ j = h₂ ⟨j.val, ht ▸ j.isLt⟩) →
              (strat u).alice t₁ x h₁ = (strat u).alice t₂ x h₂ := by
            rintro t₁ _ rfl h₁ h₂ hh; exact congrArg ((strat u).alice t₁ x) (funext hh)
          have hbob_congr : ∀ (t₁ t₂ : Fin N₀) (ht : t₁ = t₂)
              (h₁ : Fin t₁.val → Option Bool) (h₂ : Fin t₂.val → Option Bool),
              (∀ j : Fin t₁.val, h₁ j = h₂ ⟨j.val, ht ▸ j.isLt⟩) →
              (strat u).bob t₁ y h₁ = (strat u).bob t₂ y h₂ := by
            rintro t₁ _ rfl h₁ h₂ hh; exact congrArg ((strat u).bob t₁ y) (funext hh)
          unfold OrderedStrategy.send
          rw [hsch]
          cases hs : (strat u).schedule t₀
          · simp only [Bool.false_eq_true, ↓reduceIte, PrivateSimulation.fixed, sim, prefixPrivateSim, hlt]
            apply halice_congr ⟨t.val - b * r, by omega⟩ t₀ (Fin.ext (by dsimp [t, t₀]; omega))
            intro j
            exact hprior false ⟨j.val, by have hj := j.isLt; dsimp [t] at hj; omega⟩
          · simp only [↓reduceIte, PrivateSimulation.fixed, sim, prefixPrivateSim, hlt]
            have hdec' : decodePrefixIndex b r (fun i =>
                heard (prefixPrivateSim b r hr sched₀ strat hsched).schedule true t.isLt.le
                  ((sim.fixed u ⟨0, Nat.one_pos⟩).run x y e t.val t.isLt.le) ⟨i.val, by omega⟩) = u := hdec
            change (strat (decodePrefixIndex b r (fun i =>
                heard (prefixPrivateSim b r hr sched₀ strat hsched).schedule true t.isLt.le
                  ((sim.fixed u ⟨0, Nat.one_pos⟩).run x y e t.val t.isLt.le) ⟨i.val, by omega⟩))).bob _ y _ = _
            rw [hdec']
            apply hbob_congr ⟨t.val - b * r, by omega⟩ t₀ (Fin.ext (by dsimp [t, t₀]; omega))
            intro j
            exact hprior true ⟨j.val, by have hj := j.isLt; dsimp [t] at hj; omega⟩
        rw [hsend]
  -- Now compare decoded outputs
  have hfull : ∀ (party : Bool) (i : Fin N₀),
      heard sim.schedule party le_rfl
        ((sim.fixed u ⟨0, Nat.one_pos⟩).run x y e (b * r + N₀) le_rfl) ⟨b * r + i.val, by omega⟩ =
      heard (strat u).schedule party le_rfl ((strat u).run x y e₀ N₀ le_rfl) i := by
    intro party i
    have hlti : ¬ (b * r + i.val < b * r) := by omega
    have hschi : sim.schedule ⟨b * r + i.val, by omega⟩ = (strat u).schedule i := by
      simp [sim, prefixPrivateSim, hlti, hsched u]
    unfold heard
    have hc1 : Fin.castLE le_rfl (⟨b * r + i.val, by omega⟩ : Fin (b * r + N₀)) =
        ⟨b * r + i.val, by omega⟩ := rfl
    have hc2 : Fin.castLE le_rfl i = i := rfl
    rw [hc1, hc2, hschi]
    split_ifs
    · rfl
    · exact hrun_eq N₀ le_rfl i
  have hdec_full : decodePrefixIndex b r (fun j =>
      heard sim.schedule true le_rfl
        ((sim.fixed u ⟨0, Nat.one_pos⟩).run x y e (b * r + N₀) le_rfl) ⟨j.val, by omega⟩) = u := by
    have hcast : (fun j : Fin (b * r) =>
        heard sim.schedule true le_rfl
          ((sim.fixed u ⟨0, Nat.one_pos⟩).run x y e (b * r + N₀) le_rfl) ⟨j.val, by omega⟩) =
        fun j => heard sim.schedule true (Nat.le_add_right (b * r) N₀)
          ((sim.fixed u ⟨0, Nat.one_pos⟩).run x y e (b * r) (Nat.le_add_right (b * r) N₀)) j := by
      funext j
      unfold heard
      have hc : Fin.castLE le_rfl (⟨j.val, by omega⟩ : Fin (b * r + N₀)) =
          Fin.castLE (Nat.le_add_right (b * r) N₀) j := Fin.ext rfl
      rw [hc]
      split_ifs
      · rfl
      · exact (sim.fixed u ⟨0, Nat.one_pos⟩).run_castLE x y e (Nat.le_add_right (b * r) N₀) le_rfl j
    rw [hcast]
    exact prefixPrivateSim_decode_eq b r hr sched₀ strat hsched u x y e hgood
  unfold OrderedStrategy.outputs
  simp only [PrivateSimulation.fixed, sim, prefixPrivateSim]
  congr 1
  · congr 1; funext i; exact hfull false i
  · have hdec_full' : decodePrefixIndex b r (fun i =>
        heard (prefixPrivateSim b r hr sched₀ strat hsched).schedule true le_rfl
          ((sim.fixed u ⟨0, Nat.one_pos⟩).run x y e (b * r + N₀) le_rfl) ⟨i.val, by omega⟩) = u := hdec_full
    change (strat (decodePrefixIndex b r (fun i =>
        heard (prefixPrivateSim b r hr sched₀ strat hsched).schedule true le_rfl
          ((sim.fixed u ⟨0, Nat.one_pos⟩).run x y e (b * r + N₀) le_rfl) ⟨i.val, by omega⟩))).decodeBob y _ = _
    rw [hdec_full']
    congr 1; funext i; exact hfull true i

/-- Probability that `prefixGood` fails under i.i.d. `Bern(ε)` erasures is at most `b * ε ^ r`. -/
private theorem prefixBad_prob_le {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1) (b r N₀ : ℕ) :
    maskExpect ε hε hε' (fun e : Fin (b * r + N₀) → Bool => if prefixGood b r N₀ e then 0 else 1) ≤
      (b : ℝ) * ε ^ r := by
  have hsingle : ∀ i : Fin b,
      maskExpect ε hε hε' (fun e : Fin (b * r + N₀) → Bool =>
        if ∀ j : Fin r, e ⟨i.val * r + j.val, by
          calc i.val * r + j.val < i.val * r + r := Nat.add_lt_add_left j.isLt _
            _ = (i.val + 1) * r := by ring
            _ ≤ b * r := Nat.mul_le_mul_right r i.isLt
            _ ≤ b * r + N₀ := Nat.le_add_right _ _⟩ = true then 1 else 0) = ε ^ r := by
    intro i
    let S : Finset (Fin (b * r + N₀)) := Finset.univ.image (fun j : Fin r =>
      ⟨i.val * r + j.val, by
        calc i.val * r + j.val < i.val * r + r := Nat.add_lt_add_left j.isLt _
          _ = (i.val + 1) * r := by ring
          _ ≤ b * r := Nat.mul_le_mul_right r i.isLt
          _ ≤ b * r + N₀ := Nat.le_add_right _ _⟩)
    have hcard : S.card = r := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro j₁ j₂ h
        have hval := congrArg Fin.val h
        dsimp only at hval
        exact Fin.ext (by omega)
    have hprod : ∀ e : Fin (b * r + N₀) → Bool,
        (if ∀ j : Fin r, e ⟨i.val * r + j.val, by
          calc i.val * r + j.val < i.val * r + r := Nat.add_lt_add_left j.isLt _
            _ = (i.val + 1) * r := by ring
            _ ≤ b * r := Nat.mul_le_mul_right r i.isLt
            _ ≤ b * r + N₀ := Nat.le_add_right _ _⟩ = true then (1 : ℝ) else 0) =
          ∏ t : Fin (b * r + N₀), if t ∈ S then (if e t then 1 else 0) else 1 := by
      intro e
      by_cases h : ∀ j : Fin r, e ⟨i.val * r + j.val, by
          calc i.val * r + j.val < i.val * r + r := Nat.add_lt_add_left j.isLt _
            _ = (i.val + 1) * r := by ring
            _ ≤ b * r := Nat.mul_le_mul_right r i.isLt
            _ ≤ b * r + N₀ := Nat.le_add_right _ _⟩ = true
      · rw [ite_eq_left h]
        symm
        exact Finset.prod_eq_one fun t _ => by
          change (if t ∈ S then (if e t then (1 : ℝ) else 0) else 1) = 1
          by_cases ht : t ∈ S
          · rw [ite_eq_left ht]
            rcases Finset.mem_image.mp ht with ⟨j, _, rfl⟩
            simp [h j]
          · rw [ite_eq_right ht]
      · simp only [h, ↓reduceIte]
        push_neg at h
        obtain ⟨j, hj⟩ := h
        let idx : Fin (b * r + N₀) := ⟨i.val * r + j.val, by
          calc i.val * r + j.val < i.val * r + r := Nat.add_lt_add_left j.isLt _
            _ = (i.val + 1) * r := by ring
            _ ≤ b * r := Nat.mul_le_mul_right r i.isLt
            _ ≤ b * r + N₀ := Nat.le_add_right _ _⟩
        symm
        apply Finset.prod_eq_zero (Finset.mem_univ idx)
        have hmem : idx ∈ S := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
        have hf : e idx = false := by cases he : e idx <;> simp_all [idx]
        simp [hmem, hf]
    unfold maskExpect
    change distExpect (Bridge.iidDist (ProbDist.bernoulli ε hε hε') (b * r + N₀)) _ = _
    simp_rw [hprod]
    unfold distExpect Bridge.iidDist
    dsimp only
    simp_rw [← Finset.prod_mul_distrib]
    rw [(Fintype.prod_sum (fun (t : Fin (b * r + N₀)) (v : Bool) =>
      (ProbDist.bernoulli ε hε hε').pmf v * (if t ∈ S then (if v then (1 : ℝ) else 0) else 1))).symm]
    have hfactor : ∀ t : Fin (b * r + N₀),
        (∑ v : Bool, (ProbDist.bernoulli ε hε hε').pmf v *
          (if t ∈ S then (if v then (1 : ℝ) else 0) else 1)) =
          if t ∈ S then ε else 1 := by
      intro t
      split_ifs with ht <;> simp [Fintype.sum_bool, ProbDist.bernoulli]
    simp_rw [hfactor]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    have hfilt : (Finset.univ.filter (fun t : Fin (b * r + N₀) => t ∈ S)) = S := by
      ext t; simp
    rw [hfilt, hcard]
  let idxOf (i : Fin b) (j : Fin r) : Fin (b * r + N₀) :=
    ⟨i.val * r + j.val, by
      calc i.val * r + j.val < i.val * r + r := Nat.add_lt_add_left j.isLt _
        _ = (i.val + 1) * r := by ring
        _ ≤ b * r := Nat.mul_le_mul_right r i.isLt
        _ ≤ b * r + N₀ := Nat.le_add_right _ _⟩
  have hle : maskExpect ε hε hε' (fun e : Fin (b * r + N₀) → Bool => if prefixGood b r N₀ e then 0 else 1) ≤
      ∑ i : Fin b, maskExpect ε hε hε' (fun e : Fin (b * r + N₀) → Bool =>
        if ∀ j : Fin r, e (idxOf i j) = true then 1 else 0) := by
    have hsum_eq : (∑ i : Fin b, maskExpect ε hε hε' (fun e : Fin (b * r + N₀) → Bool =>
        if ∀ j : Fin r, e (idxOf i j) = true then 1 else 0)) =
        maskExpect ε hε hε' (fun e => ∑ i : Fin b,
          if ∀ j : Fin r, e (idxOf i j) = true then 1 else 0) := by
      unfold maskExpect
      exact (distExpect_finset_sum _ _ _).symm
    rw [hsum_eq]
    apply maskExpect_mono
    intro e
    by_cases hg : prefixGood b r N₀ e
    · simp only [hg, ↓reduceIte]
      exact Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
    · simp only [hg, ↓reduceIte]
      unfold prefixGood at hg
      push_neg at hg
      obtain ⟨i, hi⟩ := hg
      have hi' : ∀ j : Fin r, e (idxOf i j) = true := by
        intro j; cases he : e (idxOf i j) <;> [exact absurd he (hi j); rfl]
      calc (1 : ℝ) = (if ∀ j : Fin r, e (idxOf i j) = true then 1 else 0) := by
            simp [hi']
        _ ≤ ∑ i' : Fin b, if ∀ j : Fin r, e (idxOf i' j) = true then 1 else 0 :=
            Finset.single_le_sum (f := fun i' : Fin b => if ∀ j : Fin r, e (idxOf i' j) = true then (1 : ℝ) else 0)
              (fun i' _ => by split_ifs <;> norm_num) (Finset.mem_univ i)
  calc _ ≤ ∑ _i : Fin b, ε ^ r := hle.trans (Finset.sum_le_sum fun i _ => (hsingle i).le)
    _ = (b : ℝ) * ε ^ r := by simp

/-- Marginalizing out the prefix erasures leaves the suffix i.i.d. `Bern(ε)` expectation. -/
private theorem maskExpect_suffix {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1) (m N₀ : ℕ)
    (g : (Fin N₀ → Bool) → ℝ) :
    maskExpect ε hε hε' (fun e : Fin (m + N₀) → Bool => g (fun i => e ⟨m + i.val, by omega⟩)) =
      maskExpect ε hε hε' g := by
  unfold maskExpect
  let equiv : (Fin (m + N₀) → Bool) ≃ (Fin m → Bool) × (Fin N₀ → Bool) :=
    { toFun := fun e => (fun i => e ⟨i.val, by omega⟩, fun j => e ⟨m + j.val, by omega⟩)
      invFun := fun p t => if h : t.val < m then p.1 ⟨t.val, h⟩ else p.2 ⟨t.val - m, by omega⟩
      left_inv := fun e => by
        funext t
        dsimp only
        split_ifs with h
        · rfl
        · congr 1; exact Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt h))
      right_inv := fun p => by
        ext i
        · simp [i.isLt]
        · have h : ¬ (m + i.val < m) := by omega
          simp [h] }
  rw [← equiv.symm.sum_comp]
  rw [Fintype.sum_prod_type]
  have hprod : ∀ (a : Fin m → Bool) (b : Fin N₀ → Bool),
      (Bridge.iidDist (ProbDist.bernoulli ε hε hε') (m + N₀)).pmf (equiv.symm (a, b)) =
        (Bridge.iidDist (ProbDist.bernoulli ε hε hε') m).pmf a *
        (Bridge.iidDist (ProbDist.bernoulli ε hε hε') N₀).pmf b := by
    intro a b
    unfold Bridge.iidDist
    dsimp only
    rw [Fin.prod_univ_add]
    congr 1
    · apply Finset.prod_congr rfl; intro i _; simp [equiv, i.isLt]
    · apply Finset.prod_congr rfl; intro j _
      have h : ¬ (m + j.val < m) := by omega
      simp [equiv, h]
  have hsim : ∀ a b, g (fun i => equiv.symm (a, b) ⟨m + i.val, by omega⟩) = g b := by
    intro a b; congr 1; funext i
    have h : ¬ (m + i.val < m) := by omega
    simp [equiv, h]
  simp_rw [hprod, hsim]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.sum_mul, ProbDist.sum_one, one_mul]

/-- **Lemma 9 (`lem:derand`, Hoeffding derandomization of shared masks).**
Any family of fixed-order shared-mask simulations of rate `R ∈ (0, 1)` whose per-transcript
conditional failure probability is bounded by `f(z, K) ∈ [0, 1]` with `E_K[f(z, K)] ≤ δ_T → 0`
yields private-coin achievability of every rate `R' ∈ (0, R)`. -/
theorem hoeffding_mask_derandomization {ε R : ℝ} (hε : 0 ≤ ε) (hε' : ε < 1)
    (hR0 : 0 < R) (hR1 : R < 1)
    (M : ℕ → ℕ)
    (sched : (T : ℕ) → Fin (Nat.floor ((T : ℝ) / R)) → Bool)
    (sim : (T : ℕ) → (Fin (M T) → Bool) →
      OrderedStrategy (TreeInput T 0) (TreeInput T 1) T (Nat.floor ((T : ℝ) / R)))
    (hsched : ∀ T k, (sim T k).schedule = sched T)
    (f : (T : ℕ) → (Fin T → Bool) → (Fin (M T) → Bool) → ℝ)
    (hf0 : ∀ T z k, 0 ≤ f T z k) (hf1 : ∀ T z k, f T z k ≤ 1)
    (hfail : ∀ T k x y,
      maskExpect ε hε hε'.le (fun e =>
        if (sim T k).outputs x y e = ((treeProtocol T).transcript x y, (treeProtocol T).transcript x y)
        then 0 else 1) ≤ f T ((treeProtocol T).transcript x y) k)
    (δ : ℕ → ℝ) (hδ_tend : Tendsto δ atTop (𝓝 0))
    (hmean : ∀ T z, distExpect (ProbDist.uniform : ProbDist (Fin (M T) → Bool)) (f T z) ≤ δ T) :
    ∀ R' ∈ Set.Ioo (0 : ℝ) R, PrivateAchievable ε hε hε'.le R' := by
  intro R' ⟨hR'0, hR'lt⟩
  refine ⟨⟨hR'0, le_of_lt (hR'lt.trans hR1)⟩, ?_⟩
  intro γ hγ
  -- Choose `T₀` large enough that:
  -- (1) `δ T ≤ γ / 3`
  -- (2) `T^(-1/4) ≤ γ / 3`
  -- (3) `b * ε ^ r ≤ γ / 3` where `b = ⌈2 * log2 T⌉`, `r = ⌈√T⌉`
  -- (4) `2^T * exp(-2 * 2^b * T^(-1/2)) < 1`
  -- (5) `b * r + ⌊T / R⌋ ≤ T / R'`
  have h1 : ∀ᶠ T : ℕ in atTop, δ T ≤ γ / 3 := by
    have h := (Metric.tendsto_atTop.mp hδ_tend) (γ / 3) (by linarith)
    filter_upwards [Filter.eventually_ge_atTop h.choose] with T hT
    have hd := h.choose_spec T hT
    rw [Real.dist_eq, sub_zero] at hd
    linarith [(abs_lt.mp hd).2]
  -- Simple explicit parameters: `r(T) = Nat.ceil (Real.sqrt T)` and `b(T) = Nat.ceil (2 * log2 T)`.
  -- For `T ≥ 16`: `b ≤ 2 * T^(1/4)`? Even simpler: `log2 T ≤ √T`, so `b ≤ 2 * √T + 1`,
  -- Wait: `b * r = O(√T * log T) = o(T)`!
  -- Actually `log2 T ≤ T^(1/4)` for large `T`, or simply `Real.log T / Real.log 2 ≤ 4 * T^(1/4)`.
  have hlog_sub : Tendsto (fun T : ℕ => ((Nat.ceil (2 * log2 (T : ℝ)) : ℝ) *
      (Nat.ceil (Real.sqrt (T : ℝ)) : ℝ)) / (T : ℝ)) atTop (𝓝 0) := by
    -- Bound `(⌈2 log2 T⌉ * ⌈√T⌉) / T ≤ (2 * log2 T + 1) * (√T + 1) / T → 0`
    have hupper : Tendsto (fun T : ℕ =>
        (2 * Real.log (T : ℝ) / Real.log 2 + 1) * (Real.sqrt (T : ℝ) + 1) / (T : ℝ)) atTop (𝓝 0) := by
      have hlog_div : Tendsto (fun T : ℕ => Real.log (T : ℝ) / Real.sqrt (T : ℝ)) atTop (𝓝 0) := by
        have hl := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero
        have hc := hl.comp tendsto_natCast_atTop_atTop
        refine hc.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with T _
        simp only [Function.comp_apply, Real.sqrt_eq_rpow]
      have hinv_sqrt : Tendsto (fun T : ℕ => (1 : ℝ) / Real.sqrt (T : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      have hinv_T : Tendsto (fun T : ℕ => (1 : ℝ) / (T : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hcomb : Tendsto (fun T : ℕ =>
          (2 / Real.log 2) * (Real.log (T : ℝ) / Real.sqrt (T : ℝ)) * (1 + 1 / Real.sqrt (T : ℝ)) +
          (1 / Real.sqrt (T : ℝ) + 1 / (T : ℝ))) atTop (𝓝 0) := by
        have h := (((hlog_div.const_mul (2 / Real.log 2)).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).add hinv_sqrt)).add
          (hinv_sqrt.add hinv_T))
        simpa using h
      refine hcomb.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with T hT
      have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
      have hsq : Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) = (T : ℝ) := Real.mul_self_sqrt hTpos.le
      have hsqpos : (0 : ℝ) < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hTpos
      have hlogpos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      have hsub1 : (1 : ℝ) / Real.sqrt (T : ℝ) * (1 + 1 / Real.sqrt (T : ℝ)) =
          (Real.sqrt (T : ℝ) + 1) / (T : ℝ) := by
        field_simp [hTpos.ne', hsqpos.ne']
        nlinarith [hsq]
      have hsub2 : 1 / Real.sqrt (T : ℝ) + 1 / (T : ℝ) = (Real.sqrt (T : ℝ) + 1) / (T : ℝ) := by
        field_simp [hTpos.ne', hsqpos.ne']
        nlinarith [hsq]
      calc (2 / Real.log 2) * (Real.log (T : ℝ) / Real.sqrt (T : ℝ)) * (1 + 1 / Real.sqrt (T : ℝ)) +
            (1 / Real.sqrt (T : ℝ) + 1 / (T : ℝ))
          = (2 * Real.log (T : ℝ) / Real.log 2) * (1 / Real.sqrt (T : ℝ) * (1 + 1 / Real.sqrt (T : ℝ))) +
            (1 / Real.sqrt (T : ℝ) + 1 / (T : ℝ)) := by ring
        _ = (2 * Real.log (T : ℝ) / Real.log 2) * ((Real.sqrt (T : ℝ) + 1) / (T : ℝ)) +
            (Real.sqrt (T : ℝ) + 1) / (T : ℝ) := by rw [hsub1, hsub2]
        _ = (2 * Real.log (T : ℝ) / Real.log 2 + 1) * (Real.sqrt (T : ℝ) + 1) / (T : ℝ) := by ring
    apply squeeze_zero_norm' _ hupper
    filter_upwards [Filter.eventually_ge_atTop 2] with T hT
    have hTpos : (0 : ℝ) < (T : ℝ) := by positivity
    have hlognn : 0 ≤ 2 * log2 (T : ℝ) := by
      unfold log2
      exact mul_nonneg (by norm_num) (div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ T)))
        (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le)
    have h1' : (Nat.ceil (2 * log2 (T : ℝ)) : ℝ) ≤ 2 * Real.log (T : ℝ) / Real.log 2 + 1 := by
      have hle := (Nat.ceil_lt_add_one hlognn).le
      have heq : 2 * log2 (T : ℝ) = 2 * Real.log (T : ℝ) / Real.log 2 := by unfold log2; ring
      linarith
    have h2' : (Nat.ceil (Real.sqrt (T : ℝ)) : ℝ) ≤ Real.sqrt (T : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (mul_le_mul h1' h2' (by positivity) (by linarith)) hTpos.le
  -- Also `b * ε ^ r → 0` as `T → ∞`
  have hprefix_err : Tendsto (fun T : ℕ =>
      (Nat.ceil (2 * log2 (T : ℝ)) : ℝ) * ε ^ (Nat.ceil (Real.sqrt (T : ℝ)))) atTop (𝓝 0) := by
    have hpow_tend : Tendsto (fun T : ℕ => (T : ℝ) * ε ^ (Nat.ceil (Real.sqrt (T : ℝ)))) atTop (𝓝 0) := by
      rcases hε.eq_or_lt with rfl | hεpos
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with T hT
        have hr : 1 ≤ Nat.ceil (Real.sqrt (T : ℝ)) := Nat.one_le_iff_ne_zero.mpr
          (Nat.ceil_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT))).ne'
        simp [zero_pow (by omega : Nat.ceil (Real.sqrt (T : ℝ)) ≠ 0)]
      · have hlog_neg : Real.log ε < 0 := Real.log_neg hεpos hε'
        have hc : 0 < -Real.log ε := by linarith
        -- `T * ε^(⌈√T⌉) ≤ T * exp(-c * √T) = (√T)^2 * exp(-c * √T) → 0`
        have hdom : Tendsto (fun T : ℕ =>
            ((Real.sqrt (T : ℝ)) ^ 2) * Real.exp (-(-Real.log ε) * Real.sqrt (T : ℝ))) atTop (𝓝 0) := by
          have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
            ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc)
          have h2 := h.const_mul (1 / (-Real.log ε) ^ 2)
          simp only [mul_zero] at h2
          refine h2.congr' ?_
          filter_upwards with T
          simp only [Function.comp_apply]
          have hmul : (1 / (-Real.log ε) ^ 2) * (((-Real.log ε) * Real.sqrt (T : ℝ)) ^ 2 *
              Real.exp (-((-Real.log ε) * Real.sqrt (T : ℝ)))) =
              (Real.sqrt (T : ℝ)) ^ 2 * Real.exp (-(-Real.log ε) * Real.sqrt (T : ℝ)) := by
            have heq : -((-Real.log ε) * Real.sqrt (T : ℝ)) = -(-Real.log ε) * Real.sqrt (T : ℝ) := by ring
            rw [heq]
            have hne : (-Real.log ε) ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
            have hmul2 : (1 / (-Real.log ε) ^ 2) * ((-Real.log ε) * Real.sqrt (T : ℝ)) ^ 2 =
                Real.sqrt (T : ℝ) ^ 2 := by
              rw [mul_pow, one_div, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
            rw [← mul_assoc, hmul2]
          exact hmul
        apply squeeze_zero_norm' _ hdom
        filter_upwards [Filter.eventually_ge_atTop 1] with T hT
        have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        rw [Real.sq_sqrt hTpos.le]
        apply mul_le_mul_of_nonneg_left _ hTpos.le
        rw [show ε ^ (Nat.ceil (Real.sqrt (T : ℝ))) =
            Real.exp ((Nat.ceil (Real.sqrt (T : ℝ)) : ℝ) * Real.log ε) by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hεpos, mul_comm]]
        apply Real.exp_le_exp.mpr
        have hle := Nat.le_ceil (Real.sqrt (T : ℝ))
        nlinarith
    apply squeeze_zero_norm' _ hpow_tend
    filter_upwards [Filter.eventually_ge_atTop 16] with T hT
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hε _)
    have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog_le : Real.log (T : ℝ) ≤ (T : ℝ) / 16 - 1 + Real.log 16 := by
      have h1 : Real.log ((T : ℝ) / 16) ≤ (T : ℝ) / 16 - 1 := Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div (by positivity) (by norm_num)] at h1
      linarith
    have hlog16 : Real.log 16 < 3 := by
      have h16 : (16 : ℝ) = 2 ^ (4 : ℕ) := by norm_num
      rw [h16, Real.log_pow]
      have hlt := Real.log_two_lt_d9
      norm_num at hlt ⊢
      linarith
    have h2log : 2 * log2 (T : ℝ) ≤ (T : ℝ) - 1 := by
      unfold log2
      rw [← mul_div_assoc, div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
      have hT16 : (16 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
      nlinarith [hlog2_gt, hlog_le, hlog16]
    have hceil : (Nat.ceil (2 * log2 (T : ℝ)) : ℝ) ≤ (T : ℝ) := by
      have hnn : 0 ≤ 2 * log2 (T : ℝ) := by
        unfold log2
        exact mul_nonneg (by norm_num) (div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ T)))
          (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le)
      linarith [Nat.ceil_lt_add_one hnn]
    exact hceil
  -- Combine all asymptotic conditions to obtain `T₀`
  have h2 : ∀ᶠ T : ℕ in atTop, ((T : ℝ) ^ (-(1 / 4 : ℝ))) ≤ γ / 3 := by
    have ht : Tendsto (fun T : ℕ => (T : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
    have h := (Metric.tendsto_atTop.mp ht) (γ / 3) (by linarith)
    filter_upwards [Filter.eventually_ge_atTop h.choose] with T hT
    have hd := h.choose_spec T hT
    rw [Real.dist_eq, sub_zero] at hd
    linarith [(abs_lt.mp hd).2]
  have h3 : ∀ᶠ T : ℕ in atTop,
      (Nat.ceil (2 * log2 (T : ℝ)) : ℝ) * ε ^ (Nat.ceil (Real.sqrt (T : ℝ))) ≤ γ / 3 := by
    have h := (Metric.tendsto_atTop.mp hprefix_err) (γ / 3) (by linarith)
    filter_upwards [Filter.eventually_ge_atTop h.choose] with T hT
    have hd := h.choose_spec T hT
    rw [Real.dist_eq, sub_zero] at hd
    linarith [(abs_lt.mp hd).2]
  have h4 : ∀ᶠ T : ℕ in atTop,
      ((Nat.ceil (2 * log2 (T : ℝ)) : ℝ) * (Nat.ceil (Real.sqrt (T : ℝ)) : ℝ)) / (T : ℝ) ≤
        1 / R' - 1 / R := by
    have hgap : 0 < 1 / R' - 1 / R := by
      rw [sub_pos, one_div_lt_one_div hR0 hR'0]
      exact hR'lt
    have h := (Metric.tendsto_atTop.mp hlog_sub) (1 / R' - 1 / R) hgap
    filter_upwards [Filter.eventually_ge_atTop h.choose] with T hT
    have hd := h.choose_spec T hT
    rw [Real.dist_eq, sub_zero] at hd
    linarith [(abs_lt.mp hd).2]
  have h5 : ∀ᶠ T : ℕ in atTop, (2 : ℝ) ^ T * Real.exp (-2 * ((2 : ℝ) ^ (Nat.ceil (2 * log2 (T : ℝ)))) *
      ((T : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2) < 1 := by
    filter_upwards [Filter.eventually_ge_atTop 16] with T hT
    have hTpos : (0 : ℝ) < (T : ℝ) := by positivity
    have hT16 : (16 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    have hpow2 : (T : ℝ) ^ 2 ≤ (2 : ℝ) ^ (Nat.ceil (2 * log2 (T : ℝ))) := by
      have hceil := Nat.le_ceil (2 * log2 (T : ℝ))
      have hr : (T : ℝ) ^ 2 = (2 : ℝ) ^ (2 * log2 (T : ℝ)) := by
        unfold log2
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [show Real.log 2 * (2 * (Real.log (T : ℝ) / Real.log 2)) = 2 * Real.log (T : ℝ) by
          field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']]
        rw [mul_comm, ← Real.rpow_def_of_pos hTpos, Real.rpow_two]
      rw [hr, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hceil
    have hsq : ((T : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 = (Real.sqrt (T : ℝ))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hTpos.le]
      rw [show (-(1 / 4 : ℝ)) * (2 : ℕ) = -(1 / 2 : ℝ) by norm_num]
      rw [Real.rpow_neg hTpos.le, Real.sqrt_eq_rpow]
    have hprod : (T : ℝ) * Real.sqrt (T : ℝ) ≤ (2 : ℝ) ^ (Nat.ceil (2 * log2 (T : ℝ))) *
        ((T : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 := by
      rw [hsq]
      have hsqpos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hTpos
      have h1 : (T : ℝ) * Real.sqrt (T : ℝ) = (T : ℝ) ^ 2 * (Real.sqrt (T : ℝ))⁻¹ := by
        field_simp [hsqpos.ne']
        nlinarith [Real.mul_self_sqrt hTpos.le]
      rw [h1]
      exact mul_le_mul_of_nonneg_right hpow2 (inv_nonneg.mpr hsqpos.le)
    have hsqrt_ge : (4 : ℝ) ≤ Real.sqrt (T : ℝ) := by
      have h16 : Real.sqrt 16 = 4 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [← h16]
      exact Real.sqrt_le_sqrt hT16
    have hexp_lt : (T : ℝ) * Real.log 2 < 2 * ((2 : ℝ) ^ (Nat.ceil (2 * log2 (T : ℝ))) *
        ((T : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2) := by
      have hlog2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
      nlinarith [hprod, hsqrt_ge, hT16]
    rw [show (2 : ℝ) ^ T = Real.exp ((T : ℝ) * Real.log 2) by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]]
    rw [← Real.exp_add]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hall := ((((h1.and h2).and h3).and h4).and h5).and (Filter.eventually_ge_atTop 16)
  rw [Filter.eventually_atTop] at hall
  obtain ⟨T₀, hT₀⟩ := hall
  refine ⟨T₀, fun T hT => ?_⟩
  obtain ⟨⟨⟨⟨⟨hδT, hηT⟩, hpreT⟩, hlenT⟩, hunionT⟩, hT16⟩ := hT₀ T hT
  have hTpos : (0 : ℝ) < (T : ℝ) := by positivity
  let b := Nat.ceil (2 * log2 (T : ℝ))
  let r := Nat.ceil (Real.sqrt (T : ℝ))
  have hr : 0 < r := Nat.ceil_pos.mpr (Real.sqrt_pos.mpr hTpos)
  let N₀ := Nat.floor ((T : ℝ) / R)
  let η : ℝ := (T : ℝ) ^ (-(1 / 4 : ℝ))
  have hηpos : 0 < η := Real.rpow_pos_of_pos hTpos _
  have hunion' : (2 : ℝ) ^ T * Real.exp (-2 * ((2 ^ b : ℕ) : ℝ) * η ^ 2) < 1 := by
    simpa [b, η, Nat.cast_pow] using hunionT
  obtain ⟨ks, hks⟩ := exists_good_mask_list (f T) (hf0 T) (hf1 T) hηpos (hmean T) hunion'
  let simPriv := prefixPrivateSim b r hr (sched T) (fun u => sim T (ks u)) (fun u => hsched T (ks u))
  refine ⟨b * r + N₀, ?_, simPriv, ?_⟩
  · -- Length bound: `b * r + ⌊T / R⌋ ≤ T / R'`
    have hfl : (N₀ : ℝ) ≤ (T : ℝ) / R := Nat.floor_le (by positivity)
    have hbr : (b : ℝ) * (r : ℝ) ≤ (T : ℝ) * (1 / R' - 1 / R) := by
      have h1 := (div_le_iff₀ hTpos).mp hlenT
      linarith
    push_cast
    have h1 : (T : ℝ) / R' = (T : ℝ) * (1 / R') := by ring
    have h2 : (T : ℝ) / R = (T : ℝ) * (1 / R) := by ring
    linarith
  · -- Worst-case error bound: `simPriv.error ≤ γ`
    intro x y
    unfold PrivateSimulation.error
    dsimp only [simPriv]
    have hbob : (∑ bb : Fin 1, (ProbDist.uniform : ProbDist (Fin 1)).pmf bb *
        (fun _ => (1 : ℝ)) bb) = 1 := by simp [ProbDist.uniform]
    have hcard : (Fintype.card (Fin (2 ^ b)) : ℝ) = ((2 ^ b : ℕ) : ℝ) := by simp
    have hstep (u : Fin (2 ^ b)) :
        maskExpect ε hε hε'.le (fun e =>
          if (simPriv.fixed u ⟨0, Nat.one_pos⟩).outputs x y e =
            ((treeProtocol T).transcript x y, (treeProtocol T).transcript x y) then 0 else 1) ≤
        (b : ℝ) * ε ^ r + f T ((treeProtocol T).transcript x y) (ks u) := by
      have hpw : ∀ e : Fin (b * r + N₀) → Bool,
          (if (simPriv.fixed u ⟨0, Nat.one_pos⟩).outputs x y e =
            ((treeProtocol T).transcript x y, (treeProtocol T).transcript x y) then (0 : ℝ) else 1) ≤
          (if prefixGood b r N₀ e then 0 else 1) +
          (if (sim T (ks u)).outputs x y (fun i => e ⟨b * r + i.val, by omega⟩) =
            ((treeProtocol T).transcript x y, (treeProtocol T).transcript x y) then 0 else 1) := by
        intro e
        by_cases hg : prefixGood b r N₀ e
        · rw [prefixPrivateSim_outputs_eq b r hr (sched T) (fun u => sim T (ks u))
            (fun u => hsched T (ks u)) u x y e hg]
          simp [hg]
        · simp only [hg, ↓reduceIte]
          split_ifs <;> norm_num
      calc _ ≤ maskExpect ε hε hε'.le (fun e => (if prefixGood b r N₀ e then 0 else 1) +
            (if (sim T (ks u)).outputs x y (fun i => e ⟨b * r + i.val, by omega⟩) =
              ((treeProtocol T).transcript x y, (treeProtocol T).transcript x y) then 0 else 1)) :=
            maskExpect_mono hpw
        _ = maskExpect ε hε hε'.le (fun e => if prefixGood b r N₀ e then 0 else 1) +
            maskExpect ε hε hε'.le (fun e =>
              if (sim T (ks u)).outputs x y (fun i => e ⟨b * r + i.val, by omega⟩) =
                ((treeProtocol T).transcript x y, (treeProtocol T).transcript x y) then 0 else 1) :=
            maskExpect_add _ _
        _ = maskExpect ε hε hε'.le (fun e => if prefixGood b r N₀ e then 0 else 1) +
            maskExpect ε hε hε'.le (fun e₀ =>
              if (sim T (ks u)).outputs x y e₀ =
                ((treeProtocol T).transcript x y, (treeProtocol T).transcript x y) then 0 else 1) := by
            congr 1
            exact maskExpect_suffix hε hε'.le (b * r) N₀ (fun e₀ =>
              if (sim T (ks u)).outputs x y e₀ =
                ((treeProtocol T).transcript x y, (treeProtocol T).transcript x y) then 0 else 1)
        _ ≤ (b : ℝ) * ε ^ r + f T ((treeProtocol T).transcript x y) (ks u) :=
            add_le_add (prefixBad_prob_le hε hε'.le b r N₀) (hfail T (ks u) x y)
    have hsum_le :
        (∑ a : Fin (2 ^ b), ∑ bb : Fin 1,
          (ProbDist.uniform : ProbDist (Fin (2 ^ b))).pmf a *
            (ProbDist.uniform : ProbDist (Fin 1)).pmf bb *
            maskExpect ε hε hε'.le (fun e =>
              if (simPriv.fixed a bb).outputs x y e =
                ((treeProtocol T).transcript x y, (treeProtocol T).transcript x y) then 0 else 1)) ≤
        (b : ℝ) * ε ^ r + (∑ u : Fin (2 ^ b), f T ((treeProtocol T).transcript x y) (ks u)) /
          ((2 ^ b : ℕ) : ℝ) := by
      have hsimp : ∀ a : Fin (2 ^ b),
          (∑ bb : Fin 1, (ProbDist.uniform : ProbDist (Fin (2 ^ b))).pmf a *
            (ProbDist.uniform : ProbDist (Fin 1)).pmf bb *
            maskExpect ε hε hε'.le (fun e =>
              if (simPriv.fixed a bb).outputs x y e =
                ((treeProtocol T).transcript x y, (treeProtocol T).transcript x y) then 0 else 1)) =
          (1 / ((2 ^ b : ℕ) : ℝ)) * maskExpect ε hε hε'.le (fun e =>
              if (simPriv.fixed a ⟨0, Nat.one_pos⟩).outputs x y e =
                ((treeProtocol T).transcript x y, (treeProtocol T).transcript x y) then 0 else 1) := by
        intro a
        rw [Fin.sum_univ_one]
        simp [ProbDist.uniform]
        rfl
      simp_rw [hsimp, ← Finset.mul_sum]
      calc (1 / ((2 ^ b : ℕ) : ℝ)) * ∑ a : Fin (2 ^ b),
            maskExpect ε hε hε'.le (fun e =>
              if (simPriv.fixed a ⟨0, Nat.one_pos⟩).outputs x y e =
                ((treeProtocol T).transcript x y, (treeProtocol T).transcript x y) then 0 else 1)
          ≤ (1 / ((2 ^ b : ℕ) : ℝ)) * ∑ a : Fin (2 ^ b),
              ((b : ℝ) * ε ^ r + f T ((treeProtocol T).transcript x y) (ks a)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact Finset.sum_le_sum fun a _ => hstep a
        _ = (b : ℝ) * ε ^ r + (∑ u : Fin (2 ^ b), f T ((treeProtocol T).transcript x y) (ks u)) /
              ((2 ^ b : ℕ) : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
            have h2b : ((2 ^ b : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [h2b]
    have hks' := hks ((treeProtocol T).transcript x y)
    have hfin : (∑ a : Fin (2 ^ b), ∑ bb : Fin 1,
        (ProbDist.uniform : ProbDist (Fin (2 ^ b))).pmf a *
          (ProbDist.uniform : ProbDist (Fin 1)).pmf bb *
          maskExpect ε hε hε'.le (fun e =>
            if (simPriv.fixed a bb).outputs x y e =
              ((treeProtocol T).transcript x y, (treeProtocol T).transcript x y) then 0 else 1)) ≤ γ := by
      linarith [hsum_le, hks', hδT, hηT, hpreT]
    exact hfin

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
