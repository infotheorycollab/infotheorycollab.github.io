import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.Amplify

/-!
# Constant-Factor Depth Simulation of NAND Circuits

Replicate, take sample majorities inside a noisy selection tree, and restore the contrast by a fixed number
of amplifier stages: `nand_simulation`.
-/

open scoped BigOperators Polynomial
open InfoTheory
open InfoTheory.Problems.VonNeumannNoisyCircuitThreshold

namespace InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

lemma sum_pwt_single {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ι → Bool → ℝ}
    (hw : ∀ i, w i true + w i false = 1) (k : ι) (F : Bool → ℝ) :
    ∑ b, pwt w b * F (b k) = ∑ c, w k c * F c := by
  have h : ∀ b : ι → Bool, pwt w b * F (b k) = ∏ i, w i (b i) * if i = k then F (b i) else 1 := by
    intro b
    unfold pwt
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single k (fun i _ hi => if_neg hi) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
  simp only [h]
  rw [← Fintype.prod_sum (fun i c => w i c * if i = k then F c else 1)]
  rw [Finset.prod_eq_single k _ (fun h => absurd (Finset.mem_univ _) h)]
  · apply Finset.sum_congr rfl; intro c _; rw [if_pos rfl]
  · intro i _ hi
    simp only [if_neg hi, mul_one]
    rw [Fintype.sum_bool]; exact hw i

lemma sum_bpr_bool (t : ℝ) (F : Bool → ℝ) : ∑ c, bpr t c * F c = bpr t true * F true + bpr t false * F false :=
  Fintype.sum_bool _

/-- Second moment of a centred sum of independent spins. -/
lemma second_moment {ι : Type*} [Fintype ι] [DecidableEq ι] (t : ι → ℝ) (J : Finset ι) :
    ∑ b, pwt (fun k => bpr (t k)) b * (∑ k ∈ J, (sgn (b k) - t k)) ^ 2 ≤ J.card := by
  have hw : ∀ i, (fun k => bpr (t k)) i true + (fun k => bpr (t k)) i false = 1 := fun i => bpr_sum _
  induction J using Finset.induction with
  | empty => simp
  | insert a J ha ih =>
    have h1 : ∀ b : ι → Bool, pwt (fun k => bpr (t k)) b * (∑ k ∈ insert a J, (sgn (b k) - t k)) ^ 2 =
        pwt (fun k => bpr (t k)) b * (sgn (b a) - t a) ^ 2 +
          2 * (pwt (fun k => bpr (t k)) b * ((sgn (b a) - t a) * ∑ k ∈ J, (sgn (b k) - t k))) +
          pwt (fun k => bpr (t k)) b * (∑ k ∈ J, (sgn (b k) - t k)) ^ 2 := by
      intro b; rw [Finset.sum_insert ha]; ring
    simp only [h1]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_pwt_mul hw {a} (f := fun b => sgn (b a) - t a) (g := fun b => ∑ k ∈ J, (sgn (b k) - t k))
        (fun x y h => by rw [h a (Finset.mem_singleton_self a)])
        (fun x y h => Finset.sum_congr rfl fun k hk => by
          rw [h k (fun hk' => ha (Finset.mem_singleton.mp hk' ▸ hk))]),
      sum_pwt_single hw a (fun c => sgn c - t a), sum_pwt_single hw a (fun c => (sgn c - t a) ^ 2),
      Finset.card_insert_of_notMem ha]
    rw [sum_bpr_bool, sum_bpr_bool]
    have e1 : bpr (t a) true * (sgn true - t a) + bpr (t a) false * (sgn false - t a) = 0 := by
      unfold bpr; simp only [sgn_true, sgn_false]; ring
    have e2 : bpr (t a) true * (sgn true - t a) ^ 2 + bpr (t a) false * (sgn false - t a) ^ 2 = 1 - t a ^ 2 := by
      unfold bpr; simp only [sgn_true, sgn_false]; ring
    rw [e1, e2, zero_mul, mul_zero, add_zero]
    push_cast; nlinarith [sq_nonneg (t a)]

/-- Sample majority over the coordinates in `J`. -/
noncomputable def majOn {N : ℕ} (J : Finset (Fin N)) (b : Fin N → Bool) : Bool :=
  decide (0 < ∑ k ∈ J, sgn (b k))

/-- Chebyshev bound for the sample majority. -/
lemma majOn_wrong {N : ℕ} {t : Fin N → ℝ} (h1 : ∀ k, -1 ≤ t k ∧ t k ≤ 1) {J : Finset (Fin N)} {τ c : ℝ} {s : Bool}
    (hJ : ∀ k ∈ J, t k = τ) (hc : 0 < c) (hs : c ≤ sgn s * τ) (hcard : 8 ≤ J.card * c ^ 2) :
    ∑ b, pwt (fun k => bpr (t k)) b * (if majOn J b = s then 0 else 1) ≤ 1 / 8 := by
  have hn : ∀ b, 0 ≤ pwt (fun k => bpr (t k)) b := pwt_nonneg fun k b => by
    unfold bpr; cases b <;> simp only [sgn_true, sgn_false] <;> linarith [(h1 k).1, (h1 k).2]
  set M : ℝ := (J.card : ℝ) with hM
  have hM0 : 0 < M := by
    have : 0 ≤ M := Nat.cast_nonneg _
    rcases this.lt_or_eq with h | h
    · exact h
    · rw [← h] at hcard; linarith
  have hpt : ∀ b : Fin N → Bool, (M * c) ^ 2 * (if majOn J b = s then (0 : ℝ) else 1) ≤
      (∑ k ∈ J, (sgn (b k) - t k)) ^ 2 := by
    intro b
    have e : ∑ k ∈ J, (sgn (b k) - t k) = (∑ k ∈ J, sgn (b k)) - M * τ := by
      rw [Finset.sum_sub_distrib, Finset.sum_congr rfl hJ, Finset.sum_const, nsmul_eq_mul]
    rw [e]
    split_ifs with h
    · rw [mul_zero]; exact sq_nonneg _
    · rw [mul_one]
      have hMc : 0 < M * c := mul_pos hM0 hc
      have hMt : M * c ≤ M * (sgn s * τ) := mul_le_mul_of_nonneg_left hs hM0.le
      unfold majOn at h
      cases s
      · simp only [decide_eq_false_iff_not, not_lt, not_le, sgn_false] at h hMt
        nlinarith
      · simp only [decide_eq_true_eq, not_lt, sgn_true] at h hMt
        nlinarith
  have h2 := second_moment t J
  have h3 : (M * c) ^ 2 * ∑ b, pwt (fun k => bpr (t k)) b * (if majOn J b = s then 0 else 1) ≤ M := by
    refine le_trans ?_ h2
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro b _
    calc (M * c) ^ 2 * (pwt (fun k => bpr (t k)) b * (if majOn J b = s then 0 else 1))
        = pwt (fun k => bpr (t k)) b * ((M * c) ^ 2 * (if majOn J b = s then 0 else 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hpt b) (hn b)
  set P := ∑ b, pwt (fun k => bpr (t k)) b * (if majOn J b = s then (0 : ℝ) else 1)
  have hP : 0 ≤ P := Finset.sum_nonneg fun b _ => mul_nonneg (hn b) (by split_ifs <;> norm_num)
  have h4 : M * (M * c ^ 2 * P) ≤ M * 1 := by
    calc M * (M * c ^ 2 * P) = (M * c) ^ 2 * P := by ring
      _ ≤ _ := by linarith
  have h5 := le_of_mul_le_mul_left h4 hM0
  have h6 : 8 * P ≤ M * c ^ 2 * P := mul_le_mul_of_nonneg_right hcard hP
  linarith

lemma nand_wrong (a b p q : Bool) : (if (!(a && b)) = (!(p && q)) then (0 : ℝ) else 1) ≤
    (if a = p then 0 else 1) + (if b = q then 0 else 1) := by
  cases a <;> cases b <;> cases p <;> cases q <;> norm_num

/-- **One simulated NAND gate.** Operands of contrast at least `c` give a result of contrast at least `c`,
with depth overhead independent of the operands. -/
lemma nand_step {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1 / 2) {Dg : ℕ} {g : ℝ[X]} (hg : Amplifier False δ Dg g) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∃ D₀ : ℕ, ∀ (n : ℕ), 0 < n → ∀ (D : ℕ) (ua ub : (Fin n → Bool) → ℝ)
      (fa fb : (Fin n → Bool) → Bool), Ach False δ n D ua → Ach False δ n D ub →
      (∀ x, c ≤ sgn (fa x) * ua x) → (∀ x, c ≤ sgn (fb x) * ub x) →
      ∃ u, Ach False δ n (D + D₀) u ∧ ∀ x, c ≤ sgn (!(fa x && fb x)) * u x := by
  obtain ⟨hr, hodd, hs⟩ := hg
  obtain ⟨c, hc0, hc1, hrest⟩ := exists_restore hodd hs
  obtain ⟨m, hm⟩ := exists_nat_gt (8 / (c / 4) ^ 2)
  have hc4 : 0 < (c / 4) ^ 2 := by positivity
  rw [div_lt_iff₀ hc4] at hm
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at hm; linarith
    · exact h
  set Ja : Finset (Fin (m + m)) := Finset.univ.image (Fin.castAdd m) with hJa
  set Jb : Finset (Fin (m + m)) := Finset.univ.image (Fin.natAdd m) with hJb
  have hca : Ja.card = m := by
    rw [hJa, Finset.card_image_of_injective _ (Fin.castAdd_injective m m), Finset.card_univ, Fintype.card_fin]
  have hcb : Jb.card = m := by
    rw [hJb, Finset.card_image_of_injective _ (Fin.natAdd_injective m m), Finset.card_univ, Fintype.card_fin]
  set Φ : (Fin (m + m) → Bool) → Bool := fun b => !(majOn Ja b && majOn Jb b) with hΦ
  have hu0 : 0 < (1 - 2 * δ) ^ (m + m + 1) := pow_pos (by linarith) _
  set u₀ := (1 - 2 * δ) ^ (m + m + 1) with hu
  obtain ⟨j, -, hj⟩ := hrest u₀ hu0
  obtain ⟨GH, H, hHd, -, hH⟩ := ach_table False δ (by omega : 0 < m + m) (m + m) le_rfl Φ
    (fun x y h => by rw [funext fun i => h i i.2])
  refine ⟨c / 4, by linarith, by linarith, m + m + 1 + j * Dg, fun n hn D ua ub fa fb ha hb hfa hfb => ?_⟩
  set v : Fin (m + m) → (Fin n → Bool) → ℝ := fun k => if k.1 < m then ua else ub with hv
  have hcomp := (ach_comp (T := False) (D := D) hn H (fun h => h.elim) (u := v) (fun k => by
    rw [hv]; dsimp only; split_ifs
    · exact ha
    · exact hb)).mono (show D + wht H H.outWire ≤ D + (m + m + 1) by omega)
  have hit := ach_iterate hr hn hcomp j
  refine ⟨_, hit.mono (by omega), fun x => ?_⟩
  set s := !(fa x && fb x) with hsd
  set w : Fin (m + m) → Bool → ℝ := fun k => bpr (v k x) with hw
  have hv1 : ∀ k, -1 ≤ v k x ∧ v k x ≤ 1 := by
    intro k; rw [hv]; dsimp only; split_ifs
    · exact ach_mem h0 (by linarith) ha x
    · exact ach_mem h0 (by linarith) hb x
  have hwn : ∀ b, 0 ≤ pwt w b := pwt_nonneg fun k b => by
    rw [hw]; dsimp only; unfold bpr
    cases b <;> simp only [sgn_true, sgn_false] <;> linarith [(hv1 k).1, (hv1 k).2]
  have hw1 : ∑ b, pwt w b = 1 := sum_pwt fun k => bpr_sum _
  have hPa : ∑ b, pwt w b * (if majOn Ja b = fa x then 0 else 1) ≤ 1 / 8 := by
    refine majOn_wrong hv1 (τ := ua x) (c := c / 4) (fun k hk => ?_) (by linarith) (hfa x) (by rw [hca]; exact hm.le)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hk
    rw [hv]; simp
  have hPb : ∑ b, pwt w b * (if majOn Jb b = fb x then 0 else 1) ≤ 1 / 8 := by
    refine majOn_wrong hv1 (τ := ub x) (c := c / 4) (fun k hk => ?_) (by linarith) (hfb x) (by rw [hcb]; exact hm.le)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hk
    rw [hv]; simp
  set val := ∑ b, (∏ k, bpr (v k x) (b k)) * (2 * circuitOutputProb H δ b - 1) with hval
  have hval' : val = ∑ b, pwt w b * (sgn (Φ b) * u₀) :=
    Finset.sum_congr rfl fun b _ => by rw [hH b]; rfl
  have hsgn : ∀ a b : Bool, sgn a * sgn b = 1 - 2 * if a = b then 0 else 1 := by
    intro a b; cases a <;> cases b <;> simp [sgn] <;> norm_num
  have hsval : sgn s * val = u₀ * (1 - 2 * ∑ b, pwt w b * if Φ b = s then 0 else 1) := by
    rw [hval', Finset.mul_sum]
    have : ∀ b, sgn s * (pwt w b * (sgn (Φ b) * u₀)) =
        u₀ * pwt w b - u₀ * 2 * (pwt w b * if Φ b = s then 0 else 1) := by
      intro b
      have h2 := hsgn (Φ b) s
      calc sgn s * (pwt w b * (sgn (Φ b) * u₀)) = u₀ * pwt w b * (sgn (Φ b) * sgn s) := by ring
        _ = _ := by rw [h2]; ring
    simp only [this]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw1]; ring
  have hPnn : 0 ≤ ∑ b, pwt w b * (if Φ b = s then (0 : ℝ) else 1) :=
    Finset.sum_nonneg fun b _ => mul_nonneg (hwn b) (by split_ifs <;> norm_num)
  have hPle : ∑ b, pwt w b * (if Φ b = s then (0 : ℝ) else 1) ≤ 1 / 4 := by
    have : ∑ b, pwt w b * (if Φ b = s then (0 : ℝ) else 1) ≤
        ∑ b, pwt w b * (if majOn Ja b = fa x then 0 else 1) + ∑ b, pwt w b * (if majOn Jb b = fb x then 0 else 1) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro b _
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (hwn b)
      exact nand_wrong _ _ _ _
    linarith
  have hlo : u₀ / 2 ≤ sgn s * val := by rw [hsval]; nlinarith
  have hhi : sgn s * val ≤ u₀ := by rw [hsval]; nlinarith
  have hfin2 : c / 4 ≤ sgn s * (fun t => g.eval t)^[j] val := by
    have h5 := hj _ hlo hhi
    rw [iterate_odd hodd] at h5
    exact h5
  exact hfin2

/-- The two-input `NAND` gate. -/
def nandFn (u : Fin 2 → Bool) : Bool := !(u 0 && u 1)

/-- **`NAND` simulation (Theorem 10(1)).** If some finite three-input circuit has uniform-input slope larger
than one at noise `δ`, then every noiseless depth-`d` circuit of two-input `NAND` gates is simulated by a
`δ`-noisy three-input circuit of depth at most `D₀ (d + 1)` with uniform error margin `c/8`. -/
theorem nand_simulation {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1 / 2) {Dg : ℕ} {g : ℝ[X]} (hg : Amplifier False δ Dg g) :
    ∃ (D₀ : ℕ) (c : ℝ), 0 < c ∧ ∀ (n Gn : ℕ), 1 ≤ n → ∀ N : BoolCircuit n 2 Gn, (∀ v, N.gateFn v = nandFn) →
      ∃ (G : ℕ) (C : BoolCircuit n 3 G),
        wireHeight C C.outWire.1 C.outWire.2 ≤ D₀ * (wireHeight N N.outWire.1 N.outWire.2 + 1) ∧
        ∀ x, |circuitOutputProb C δ x -
          (if evalWire N x (fun _ => false) N.outWire.1 N.outWire.2 then (1 : ℝ) else 0)| ≤ 1 / 2 - c / 8 := by
  obtain ⟨c, hc0, hc1, D₀, hstep⟩ := nand_step h0 h1 hg
  refine ⟨D₀, 4 * c, by linarith, fun n Gn hn N hN => ?_⟩
  have key : ∀ (m : ℕ) (w : Fin (n + Gn)), w.1 = m → ∃ u, Ach False δ n (D₀ * wht N w) u ∧
      ∀ x, c ≤ sgn (wv N x (fun _ => false) w) * u x := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro w hw
      rcases wire_cases w with ⟨k, rfl⟩ | ⟨v, rfl⟩
      · refine ⟨_, (ach_prim False δ k).mono (Nat.zero_le _), fun x => ?_⟩
        rw [wv_prim]; cases x k <;> simp [sgn] <;> linarith
      · have hlt : ∀ j, (pw N v j).1 < m := fun j => by
          have := (N.inputs v j).2; simp only [gw] at hw; simp only [pw]; omega
        obtain ⟨ua, ha, hfa⟩ := ih _ (hlt 0) _ rfl
        obtain ⟨ub, hb, hfb⟩ := ih _ (hlt 1) _ rfl
        set S := Finset.univ.sup fun j => wht N (pw N v j) with hS
        have hs : ∀ j, D₀ * wht N (pw N v j) ≤ D₀ * S := fun j =>
          Nat.mul_le_mul_left _ (Finset.le_sup (f := fun j => wht N (pw N v j)) (Finset.mem_univ j))
        obtain ⟨u, hu, hfu⟩ := hstep n hn (D₀ * S) ua ub _ _ (ha.mono (hs 0)) (hb.mono (hs 1)) hfa hfb
        refine ⟨u, hu.mono (le_of_eq (by rw [wht_gw, mul_add, mul_one, add_comm])), fun x => ?_⟩
        rw [wv_gate, hN v, Bool.xor_false]
        exact hfu x
  obtain ⟨u, ⟨G, C, hd, -, hC⟩, hu⟩ := key _ N.outWire rfl
  refine ⟨G, C, hd.trans (Nat.mul_le_mul_left _ (Nat.le_succ _)), fun x => ?_⟩
  have hm := circuitOutputProb_mem C h0 (by linarith) x
  have h2 := margin_of_spin hm.1 hm.2 (c := c) (b := wv N x (fun _ => false) N.outWire) (by rw [hC x]; exact hu x)
  refine h2.trans (by linarith)

end InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport
