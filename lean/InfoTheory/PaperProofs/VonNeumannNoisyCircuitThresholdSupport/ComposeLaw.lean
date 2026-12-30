import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.Compose

/-!
# Output Law of Composed Circuits

`Ach T δ n D u`: some `n`-input three-input-gate circuit of depth at most `D` has output spin mean `u x` on
every input `x` at gate noise `δ`; if `T` holds the circuit is a formula (no gate is read twice).
`ach_comp` composes a circuit with independent replicas.
-/

open scoped BigOperators
open InfoTheory
open InfoTheory.Problems.VonNeumannNoisyCircuitThreshold

namespace InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

/-- Spin of a bit. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

@[simp] lemma sgn_true : sgn true = 1 := rfl
@[simp] lemma sgn_false : sgn false = -1 := rfl

/-- Probability of the bit `b` when the spin mean is `u`. -/
noncomputable def bpr (u : ℝ) (b : Bool) : ℝ := (1 + sgn b * u) / 2

lemma bpr_sum (u : ℝ) : bpr u true + bpr u false = 1 := by unfold bpr; simp; ring

/-- `u` is the output spin mean of a depth-`D` circuit, which is a formula if `T` holds. -/
def Ach (T : Prop) (δ : ℝ) (n D : ℕ) (u : (Fin n → Bool) → ℝ) : Prop :=
  ∃ (G : ℕ) (C : BoolCircuit n 3 G), wht C C.outWire ≤ D ∧
    (T → TreeOut C (fun _ : Fin 1 => C.outWire)) ∧ ∀ x, 2 * circuitOutputProb C δ x - 1 = u x

lemma Ach.mono {T : Prop} {δ : ℝ} {n D D' : ℕ} {u : (Fin n → Bool) → ℝ} (h : Ach T δ n D u) (hD : D ≤ D') :
    Ach T δ n D' u := by
  obtain ⟨G, C, h1, h2⟩ := h; exact ⟨G, C, h1.trans hD, h2⟩

lemma Ach.congr {T : Prop} {δ : ℝ} {n D : ℕ} {u v : (Fin n → Bool) → ℝ} (h : Ach T δ n D u)
    (huv : ∀ x, u x = v x) : Ach T δ n D v := by
  obtain ⟨G, C, h1, h2, h3⟩ := h; exact ⟨G, C, h1, h2, fun x => (h3 x).trans (huv x)⟩

/-- Reading a primary input. -/
lemma ach_prim (T : Prop) (δ : ℝ) {n : ℕ} (i : Fin n) : Ach T δ n 0 (fun x => sgn (x i)) := by
  refine ⟨0, ⟨fun g => g.elim0, fun g => g.elim0, primW i⟩, le_of_eq (wht_prim _ i), fun _ g => g.elim0, fun x => ?_⟩
  rw [circuitOutputProb_eq]
  have h : ∀ e : Fin 0 → Bool, evalWire (⟨fun g => g.elim0, fun g => g.elim0, primW i⟩ : BoolCircuit n 3 0) x e
      (primW i : Fin (n + 0)).1 (primW i : Fin (n + 0)).2 = x i := fun e => wv_prim _ x e i
  simp only [h]
  rw [← Finset.sum_mul, sum_pwt (nwt_sum δ (G := 0)), one_mul]
  cases x i <;> simp <;> norm_num

lemma sum_noise_append (δ : ℝ) {a b : ℕ} (H : (Fin a → Bool) → (Fin b → Bool) → ℝ) :
    ∑ e : Fin (a + b) → Bool, pwt (nwt δ) e * H (fun i => e (Fin.castAdd b i)) (fun i => e (Fin.natAdd a i)) =
      ∑ e₁ : Fin a → Bool, pwt (nwt δ) e₁ * ∑ e₂ : Fin b → Bool, pwt (nwt δ) e₂ * H e₁ e₂ := by
  rw [← (Fin.appendEquiv a b).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro e₁ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro e₂ _
  have h1 : (fun i => (Fin.appendEquiv a b (e₁, e₂)) (Fin.castAdd b i)) = e₁ := by
    funext i; simp [Fin.appendEquiv]
  have h2 : (fun i => (Fin.appendEquiv a b (e₁, e₂)) (Fin.natAdd a i)) = e₂ := by
    funext i; simp [Fin.appendEquiv]
  rw [h1, h2, ← mul_assoc]
  congr 1
  unfold pwt
  rw [Fin.prod_univ_add]
  congr 1
  · apply Finset.prod_congr rfl; intro i _; rw [← congrFun h1 i]; rfl
  · apply Finset.prod_congr rfl; intro i _; rw [← congrFun h2 i]; rfl

lemma sum_out {n K G : ℕ} (C : BoolCircuit n K G) (δ : ℝ) (x : Fin n → Bool) (F : Bool → ℝ) :
    ∑ e, pwt (nwt δ) e * F (wv C x e C.outWire) =
      ∑ c, bpr (2 * circuitOutputProb C δ x - 1) c * F c := by
  have h1 : ∀ e : Fin G → Bool, pwt (nwt δ) e * F (wv C x e C.outWire) =
      F false * pwt (nwt δ) e +
        (F true - F false) * (pwt (nwt δ) e * if evalWire C x e C.outWire.1 C.outWire.2 then 1 else 0) := by
    intro e
    have : wv C x e C.outWire = evalWire C x e C.outWire.1 C.outWire.2 := rfl
    rw [this]
    cases evalWire C x e C.outWire.1 C.outWire.2 <;> simp <;> ring
  simp only [h1]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_pwt (nwt_sum δ (G := G)),
    ← circuitOutputProb_eq, Fintype.sum_bool]
  unfold bpr; simp only [sgn_true, sgn_false]; ring

lemma sum_snoc {m : ℕ} (p : Fin (m + 1) → Bool → ℝ) (F : (Fin (m + 1) → Bool) → ℝ) :
    ∑ b, (∏ k, p k (b k)) * F b = ∑ b : Fin m → Bool, (∏ k, p k.castSucc (b k)) *
      ∑ c, p (Fin.last m) c * F (Fin.snoc b c) := by
  rw [← (Fin.snocEquiv fun _ : Fin (m + 1) => Bool).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro c _
  have h : (Fin.snocEquiv fun _ : Fin (m + 1) => Bool) (c, b) = Fin.snoc b c := rfl
  rw [h, Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]; ring

lemma card_filter_snoc {m : ℕ} (p : Fin (m + 1) → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = (Finset.univ.filter fun k : Fin m => p k.castSucc).card +
      if p (Fin.last m) then 1 else 0 := by
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]

lemma treeOut_one {n K G : ℕ} {C : BoolCircuit n K G} (h : TreeOut C (fun _ : Fin 1 => C.outWire)) (g : Fin G) :
    fanout C (gw g) + (if C.outWire = gw g then 1 else 0) ≤ 1 := by
  refine le_trans (le_of_eq ?_) (h g)
  congr 1
  by_cases hc : C.outWire = gw g <;> simp [hc]

/-- Independent replicas side by side. -/
theorem ach_par {T : Prop} {δ : ℝ} {n D : ℕ} (hn : 0 < n) : ∀ (m : ℕ) (u : Fin m → (Fin n → Bool) → ℝ),
    (∀ k, Ach T δ n D (u k)) → ∃ (G : ℕ) (A : BoolCircuit n 3 G) (μ : Fin m → Fin (n + G)),
      (∀ k, wht A (μ k) ≤ D) ∧ (T → TreeOut A μ) ∧ ∀ (x : Fin n → Bool) (F : (Fin m → Bool) → ℝ),
        ∑ e, pwt (nwt δ) e * F (fun k => wv A x e (μ k)) = ∑ b, (∏ k, bpr (u k x) (b k)) * F b := by
  intro m
  induction m with
  | zero =>
    intro u _
    refine ⟨0, ⟨fun g => g.elim0, fun g => g.elim0, primW ⟨0, hn⟩⟩, fun k => k.elim0, fun k => k.elim0,
      fun _ g => g.elim0, fun x F => ?_⟩
    have h : ∀ b : Fin 0 → Bool, F b = F (fun k => k.elim0) := fun b => congrArg F (funext fun k => k.elim0)
    simp only [h]
    rw [← Finset.sum_mul, sum_pwt (nwt_sum δ (G := 0))]
    simp
  | succ m ih =>
    intro u hu
    obtain ⟨GA, A, μ, hd, hT, hlaw⟩ := ih (fun k => u k.castSucc) (fun k => hu _)
    obtain ⟨GB, B, hd', hT', hB⟩ := hu (Fin.last m)
    refine ⟨GA + GB, appendC A B primW, Fin.snoc (fun k => castW GB (μ k)) (embW primW B.outWire), ?_, ?_, ?_⟩
    · intro k
      refine Fin.lastCases ?_ (fun k => ?_) k
      · rw [Fin.snoc_last]
        have := wht_append_right (D := 0) A B primW (fun k => (wht_prim A k).le) B.outWire
        omega
      · rw [Fin.snoc_castSucc, wht_append_left]; exact hd k
    · intro ht g
      rw [card_filter_snoc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      refine Fin.addCases (fun g => ?_) (fun g => ?_) g
      · have h1 := fanout_append_left A B primW (gw g)
        rw [Finset.sum_eq_zero (fun k hk => ?_), add_zero] at h1
        · have h2 : embW primW B.outWire ≠ castW GB (gw g : Fin (n + GA)) := by
            rcases wire_cases B.outWire with ⟨k, hk⟩ | ⟨g', hk⟩
            · rw [hk, embW_prim]; intro h
              have := congrArg Fin.val (castW_inj h); simp only [primW, gw] at this; omega
            · rw [hk]; exact embW_ne_castW_gate
          rw [← castW_gw, if_neg h2]
          have h3 := hT ht g
          have h4 : (Finset.univ.filter fun k => castW GB (μ k) = castW GB (gw g : Fin (n + GA))) =
              Finset.univ.filter fun k => μ k = gw g :=
            Finset.filter_congr fun k _ => ⟨castW_inj, fun h => by rw [h]⟩
          rw [h4]; omega
        · have := congrArg Fin.val (Finset.mem_filter.mp hk).2; simp only [primW, gw] at this; omega
      · rw [fanout_append_right]
        have h4 : (Finset.univ.filter fun k => castW GB (μ k) = gw (Fin.natAdd GA g)) = ∅ := by
          apply Finset.filter_eq_empty_iff.mpr
          intro k _ h
          have := congrArg Fin.val h; simp only [gw, castW, Fin.natAdd] at this; omega
        rw [h4, Finset.card_empty, zero_add]
        simp only [embW_eq_right_gate]
        exact treeOut_one (hT' ht) g
    · intro x F
      rw [sum_snoc]
      have h1 : ∀ e : Fin (GA + GB) → Bool, (fun k : Fin (m + 1) => wv (appendC A B primW) x e
          ((Fin.snoc (fun k => castW GB (μ k)) (embW primW B.outWire) : Fin (m + 1) → Fin (n + (GA + GB))) k)) =
          Fin.snoc (fun k => wv A x (fun g => e (Fin.castAdd GB g)) (μ k))
            (wv B x (fun g => e (Fin.natAdd GA g)) B.outWire) := by
        intro e; funext k
        refine Fin.lastCases ?_ (fun k => ?_) k
        · simp only [Fin.snoc_last]
          rw [wv_append_right]
          congr 1
          funext k; exact wv_prim _ _ _ _
        · simp only [Fin.snoc_castSucc]; rw [wv_append_left]
      simp only [h1]
      rw [sum_noise_append δ (fun e₁ e₂ => F (Fin.snoc (fun k => wv A x e₁ (μ k)) (wv B x e₂ B.outWire)))]
      have h2 : ∀ e₁ : Fin GA → Bool, ∑ e₂ : Fin GB → Bool, pwt (nwt δ) e₂ *
          F (Fin.snoc (fun k => wv A x e₁ (μ k)) (wv B x e₂ B.outWire)) =
          ∑ c, bpr (u (Fin.last m) x) c * F (Fin.snoc (fun k => wv A x e₁ (μ k)) c) := by
        intro e₁
        rw [sum_out B δ x (fun c => F (Fin.snoc (fun k => wv A x e₁ (μ k)) c)), hB x]
      simp only [h2]
      exact hlaw x (fun b => ∑ c, bpr (u (Fin.last m) x) c * F (Fin.snoc b c))

/-- **Composition.** Feeding independent replicas with spin means `u k` to a circuit `H` gives the
multilinear extension of the output spin mean of `H`. -/
theorem ach_comp {T : Prop} {δ : ℝ} {n D m GH : ℕ} (hn : 0 < n) (H : BoolCircuit m 3 GH)
    (hH : T → ReadOnce H) {u : Fin m → (Fin n → Bool) → ℝ} (hu : ∀ k, Ach T δ n D (u k)) :
    Ach T δ n (D + wht H H.outWire)
      (fun x => ∑ b, (∏ k, bpr (u k x) (b k)) * (2 * circuitOutputProb H δ b - 1)) := by
  obtain ⟨GA, A, μ, hd, hT, hlaw⟩ := ach_par hn m u hu
  refine ⟨GA + GH, appendC A H μ, wht_append_right A H μ hd H.outWire, fun ht g => ?_, fun x => ?_⟩
  · have hf : (Finset.univ.filter fun _ : Fin 1 => (appendC A H μ).outWire = gw g).card =
        if embW μ H.outWire = gw g then 1 else 0 := by
      have : (appendC A H μ).outWire = embW μ H.outWire := rfl
      rw [this]
      by_cases hc : embW μ H.outWire = gw g <;> simp [hc]
    rw [hf]
    refine Fin.addCases (fun g => ?_) (fun g => ?_) g
    · have h1 := fanout_append_left A H μ (gw g)
      have h2 := hT ht g
      rw [← castW_gw]
      by_cases hk : ∃ k, μ k = gw g
      · obtain ⟨k, hk⟩ := hk
        have hmem : k ∈ Finset.univ.filter fun k => μ k = gw g := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
        have hc : (Finset.univ.filter fun k => μ k = gw g) = {k} := by
          have hle : (Finset.univ.filter fun k => μ k = gw g).card ≤ 1 := by omega
          exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hmem, fun l hl => Finset.card_le_one.mp hle l hl k hmem⟩
        have h0 : fanout A (gw g) = 0 := by rw [hc, Finset.card_singleton] at h2; omega
        rw [hc, Finset.sum_singleton, h0, zero_add] at h1
        have h3 := hH ht (primW k)
        have h4 : (if embW μ H.outWire = castW GH (gw g) then 1 else 0) ≤ if H.outWire = primW k then 1 else 0 := by
          by_cases he : embW μ H.outWire = castW GH (gw g)
          · have : H.outWire = primW k := by
              rcases wire_cases H.outWire with ⟨l, hl⟩ | ⟨g', hl⟩
              · rw [hl, embW_prim] at he
                have hl' : l ∈ Finset.univ.filter fun k => μ k = gw g :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, castW_inj he⟩
                rw [hc, Finset.mem_singleton] at hl'
                rw [hl, hl']
              · rw [hl] at he; exact absurd he embW_ne_castW_gate
            rw [if_pos he, if_pos this]
          · rw [if_neg he]; exact Nat.zero_le _
        omega
      · have hc : (Finset.univ.filter fun k => μ k = gw g) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun k _ h => hk ⟨k, h⟩
        rw [hc, Finset.sum_empty, add_zero] at h1
        have he : embW μ H.outWire ≠ castW GH (gw g) := by
          intro he
          rcases wire_cases H.outWire with ⟨l, hl⟩ | ⟨g', hl⟩
          · rw [hl, embW_prim] at he; exact hk ⟨l, castW_inj he⟩
          · rw [hl] at he; exact absurd he embW_ne_castW_gate
        rw [if_neg he]; omega
    · rw [fanout_append_right]
      simp only [embW_eq_right_gate]
      exact hH ht (gw g)
  · have h1 : ∀ e : Fin (GA + GH) → Bool, evalWire (appendC A H μ) x e (appendC A H μ).outWire.1
        (appendC A H μ).outWire.2 = wv H (fun k => wv A x (fun g => e (Fin.castAdd GH g)) (μ k))
          (fun g => e (Fin.natAdd GA g)) H.outWire := fun e => wv_append_right A H μ x e H.outWire
    rw [circuitOutputProb_eq]
    simp only [h1]
    rw [sum_noise_append δ (fun e₁ e₂ => if wv H (fun k => wv A x e₁ (μ k)) e₂ H.outWire then 1 else 0)]
    have h2 : ∀ b : Fin m → Bool, ∑ e₂ : Fin GH → Bool, pwt (nwt δ) e₂ *
        (if wv H b e₂ H.outWire then (1 : ℝ) else 0) = circuitOutputProb H δ b := fun b =>
      (circuitOutputProb_eq H δ b).symm
    simp only [h2]
    rw [hlaw x (fun b => circuitOutputProb H δ b)]
    have h3 : ∑ b : Fin m → Bool, ∏ k, bpr (u k x) (b k) = 1 := by
      rw [← Fintype.prod_sum (fun k c => bpr (u k x) c)]
      exact Finset.prod_eq_one fun k _ => by rw [Fintype.sum_bool]; exact bpr_sum _
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [h3, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro b _; ring

end InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport
