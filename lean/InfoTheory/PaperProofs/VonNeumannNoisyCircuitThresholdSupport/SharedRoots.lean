import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.RootFormula

/-!
# Root Transcript Bound

`transcript_bound`: for `δ ∈ [1/6, 1/2)` the squared effect of flipping input `i` on the output probability is at
most the sum over the roots `v` of `b_{d(v,i)}²`, where `d(v,i)` is the depth of the shallowest leaf occurrence
of `i` in the formula component of `v`.
-/

open scoped BigOperators
open InfoTheory
open InfoTheory.Problems.VonNeumannNoisyCircuitThreshold

namespace InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

/-! ## Quadrilateral region -/

lemma inQuad_same {a p : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2) (h0 : 0 ≤ p) (h1 : p ≤ 1) : InQuad a p p :=
  ⟨h0, h1, h0, h1, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

lemma inQuad_zero {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : InQuad 0 p q :=
  ⟨hp0, hp1, hq0, hq1, by linarith, by linarith, by linarith, by linarith⟩

/-- Crossover parameter after `ℓ` gates. -/
noncomputable def qa (δ : ℝ) (ℓ : ℕ) : ℝ := (1 - contrastSeq δ ℓ) / 2

lemma qa_mem {δ : ℝ} (h0 : 1 / 6 ≤ δ) (h1 : δ < 1 / 2) (ℓ : ℕ) : 0 ≤ qa δ ℓ ∧ qa δ ℓ ≤ 1 / 2 := by
  have := contrastSeq_bounds h0 h1 ℓ
  unfold qa; constructor <;> linarith [this.1, this.2]

lemma quad_step {δ : ℝ} (h0 : 1 / 6 ≤ δ) (h1 : δ < 1 / 2) (φ : (Fin 3 → Bool) → Bool) {ℓ : ℕ} {p q : Fin 3 → ℝ}
    (h : ∀ j, InQuad (qa δ ℓ) (p j) (q j)) :
    InQuad (qa δ (ℓ + 1)) (noisyGateProb3 φ δ p) (noisyGateProb3 φ δ q) := by
  have hq := quadrilateral_garbling_step φ h0 h1 (qa_mem h0 h1 ℓ).1 (qa_mem h0 h1 ℓ).2 p q h
  have e : 1 - 2 * qa δ ℓ = contrastSeq δ ℓ := by unfold qa; ring
  simp only [e] at hq
  exact hq

/-- Bhattacharyya coefficient of a garbling of `BSC((1-b)/2)`. -/
lemma quad_affinity {a p q : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2) (h : InQuad a p q) :
    Real.sqrt (1 - (1 - 2 * a) ^ 2) ≤ Real.sqrt (p * q) + Real.sqrt ((1 - p) * (1 - q)) := by
  obtain ⟨q₀, q₁, h00, h01, h10, h11, rfl, rfl⟩ := (inQuad_iff_isGarblingOfBsc ha0 ha1).mp h
  have key : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      Real.sqrt (a * (1 - a)) * (u + v) ≤ Real.sqrt (((1 - a) * u + a * v) * (a * u + (1 - a) * v)) := by
    intro u v hu hv
    rw [← Real.sqrt_sq (add_nonneg hu hv), ← Real.sqrt_mul (by nlinarith)]
    apply Real.sqrt_le_sqrt
    nlinarith [mul_nonneg hu hv, sq_nonneg (1 - 2 * a)]
  have e1 : Real.sqrt (1 - (1 - 2 * a) ^ 2) = Real.sqrt (a * (1 - a)) * 2 := by
    rw [show 1 - (1 - 2 * a) ^ 2 = a * (1 - a) * 2 ^ 2 by ring, Real.sqrt_mul (by nlinarith),
      Real.sqrt_sq (by norm_num)]
  have k1 := key q₀ q₁ h00 h10
  have k2 := key (1 - q₀) (1 - q₁) (by linarith) (by linarith)
  have e2 : (1 - ((1 - a) * q₀ + a * q₁)) * (1 - (a * q₀ + (1 - a) * q₁)) =
      ((1 - a) * (1 - q₀) + a * (1 - q₁)) * (a * (1 - q₀) + (1 - a) * (1 - q₁)) := by ring
  rw [e1, e2]; linarith

/-! ## Chain rule for products of causal kernels -/

/-- Lower bound for a sum of products of nonnegative causal kernels. -/
lemma chain_lower : ∀ {G : ℕ} (H : Fin G → (Fin G → Bool) → ℝ) (c : Fin G → ℝ),
    (∀ v w w', (∀ u, u ≤ v → w u = w' u) → H v w = H v w') → (∀ v w, 0 ≤ H v w) → (∀ v, 0 ≤ c v) →
    (∀ v w, c v ≤ ∑ b, H v (Function.update w v b)) → ∏ v, c v ≤ ∑ w, ∏ v, H v w := by
  intro G
  induction G with
  | zero => intro H c _ _ _ _; simp
  | succ G ih =>
    intro H c hcaus hH hc hsum
    have e1 : ∑ w, ∏ v, H v w = ∑ w' : Fin G → Bool, (∏ v : Fin G, H v.castSucc (Fin.snoc w' false)) *
        ∑ b, H (Fin.last G) (Fin.snoc w' b) := by
      rw [← (Fin.snocEquiv fun _ : Fin (G + 1) => Bool).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro w' _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b _
      have h : (Fin.snocEquiv fun _ : Fin (G + 1) => Bool) (b, w') = Fin.snoc w' b := rfl
      rw [h, Fin.prod_univ_castSucc]
      congr 1
      apply Finset.prod_congr rfl; intro v _
      apply hcaus; intro u hu
      have hlt : u.1 < G := lt_of_le_of_lt (Fin.le_def.mp hu) v.2
      obtain ⟨u', rfl⟩ : ∃ u' : Fin G, u = u'.castSucc := ⟨⟨u.1, hlt⟩, rfl⟩
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
    rw [e1, Fin.prod_univ_castSucc]
    have h2 := ih (fun v w' => H v.castSucc (Fin.snoc w' false)) (fun v => c v.castSucc)
      (fun v w w' h => hcaus _ _ _ fun u hu => by
        have hlt : u.1 < G := lt_of_le_of_lt (Fin.le_def.mp hu) v.2
        obtain ⟨u', rfl⟩ : ∃ u' : Fin G, u = u'.castSucc := ⟨⟨u.1, hlt⟩, rfl⟩
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact h u' (Fin.le_def.mpr (Fin.le_def.mp hu)))
      (fun v w => hH _ _) (fun v => hc _) (fun v w => by
        refine (hsum v.castSucc (Fin.snoc w false)).trans (le_of_eq ?_)
        apply Finset.sum_congr rfl; intro b _
        congr 1
        exact (Fin.snoc_update (α := fun _ => Bool) (x := false) (p := w) (i := v) (y := b)).symm)
    calc (∏ v : Fin G, c v.castSucc) * c (Fin.last G)
        ≤ (∑ w' : Fin G → Bool, ∏ v : Fin G, H v.castSucc (Fin.snoc w' false)) * c (Fin.last G) :=
          mul_le_mul_of_nonneg_right h2 (hc _)
      _ = ∑ w' : Fin G → Bool, (∏ v : Fin G, H v.castSucc (Fin.snoc w' false)) * c (Fin.last G) :=
          Finset.sum_mul _ _ _
      _ ≤ _ := by
          apply Finset.sum_le_sum; intro w' _
          apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun v _ => hH _ _)
          refine (hsum (Fin.last G) (Fin.snoc w' false)).trans (le_of_eq ?_)
          apply Finset.sum_congr rfl; intro b _
          rw [Fin.update_snoc_last]

section
variable {n G : ℕ} (C : BoolCircuit n 3 G) (R : Finset (Fin G)) {δ : ℝ}

/-! ## Leaves -/

/-- Primary inputs that occur as leaves at depth at most `ℓ` below wire `u`. -/
def leaves : ℕ → Fin (n + G) → Finset (Fin n)
  | 0, u => Finset.univ.filter fun i => u = primW i
  | ℓ + 1, u => (Finset.univ.filter fun i => u = primW i) ∪
      (Finset.univ.filter fun g => u = gw g ∧ g ∉ R).biUnion fun g =>
        Finset.univ.biUnion fun j => leaves ℓ (pw C g j)

/-- Primary inputs that occur as leaves at depth at most `ℓ` in the component of gate `v`. -/
def rootLeaves : ℕ → Fin G → Finset (Fin n)
  | 0, _ => ∅
  | ℓ + 1, v => Finset.univ.biUnion fun j => leaves C R ℓ (pw C v j)

lemma prim_filter_card (u : Fin (n + G)) : (Finset.univ.filter fun i : Fin n => u = primW i).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  exact primW_inj ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)

lemma leaves_card (ℓ : ℕ) (u : Fin (n + G)) : (leaves C R ℓ u).card ≤ 3 ^ ℓ := by
  induction ℓ generalizing u with
  | zero => exact prim_filter_card u
  | succ ℓ ih =>
    rcases wire_cases u with ⟨k, rfl⟩ | ⟨g, rfl⟩
    · have h : (Finset.univ.filter fun g : Fin G => (primW k : Fin (n + G)) = gw g ∧ g ∉ R) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        rintro g - ⟨h, -⟩
        have := congrArg Fin.val h; simp only [primW, gw] at this; omega
      unfold leaves; rw [h, Finset.biUnion_empty, Finset.union_empty]
      exact (prim_filter_card _).trans (Nat.one_le_pow _ _ (by norm_num))
    · have h : (Finset.univ.filter fun i : Fin n => (gw g : Fin (n + G)) = primW i) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro i _ h
        have := congrArg Fin.val h; simp only [primW, gw] at this; omega
      unfold leaves; rw [h, Finset.empty_union]
      have h2 : (Finset.univ.filter fun g' : Fin G => (gw g : Fin (n + G)) = gw g' ∧ g' ∉ R) ⊆ {g} := by
        intro g' hg'
        rw [Finset.mem_singleton]; exact (gw_inj (Finset.mem_filter.mp hg').2.1).symm
      refine (Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left _ h2)).trans ?_
      rw [Finset.singleton_biUnion]
      refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun j _ => ih _).trans ?_)
      simp [pow_succ, mul_comm]

lemma rootLeaves_card (ℓ : ℕ) (v : Fin G) : (rootLeaves C R ℓ v).card ≤ 3 ^ ℓ := by
  cases ℓ with
  | zero => simp [rootLeaves]
  | succ ℓ =>
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun j _ => leaves_card C R ℓ _).trans ?_)
    simp [pow_succ, mul_comm]

lemma leaves_mono (ℓ : ℕ) (u : Fin (n + G)) : leaves C R ℓ u ⊆ leaves C R (ℓ + 1) u := by
  induction ℓ generalizing u with
  | zero => exact Finset.subset_union_left
  | succ ℓ ih =>
    apply Finset.union_subset_union_right
    apply Finset.biUnion_mono; intro g _
    apply Finset.biUnion_mono; intro j _
    exact ih _

lemma rootLeaves_mono (v : Fin G) : Monotone fun ℓ => rootLeaves C R ℓ v := by
  apply monotone_nat_of_le_succ
  intro ℓ
  cases ℓ with
  | zero => exact Finset.empty_subset _
  | succ ℓ => exact Finset.biUnion_mono fun j _ => leaves_mono C R ℓ _

/-- Depth of the shallowest leaf occurrence of `i` in the component of `v`, capped at `n`. -/
def rdepth (v : Fin G) (i : Fin n) : ℕ :=
  Nat.find (p := fun ℓ => i ∈ rootLeaves C R ℓ v ∨ n ≤ ℓ) ⟨n, Or.inr le_rfl⟩

lemma rdepth_spec (v : Fin G) (i : Fin n) : i ∈ rootLeaves C R (rdepth C R v i) v ∨ n ≤ rdepth C R v i :=
  Nat.find_spec (p := fun ℓ => i ∈ rootLeaves C R ℓ v ∨ n ≤ ℓ) ⟨n, Or.inr le_rfl⟩

lemma rdepth_min {v : Fin G} {i : Fin n} {ℓ : ℕ} (h : ℓ < rdepth C R v i) : i ∉ rootLeaves C R ℓ v := fun h2 =>
  Nat.find_min (p := fun ℓ => i ∈ rootLeaves C R ℓ v ∨ n ≤ ℓ) ⟨n, Or.inr le_rfl⟩ h (Or.inl h2)

lemma rdepth_pos (v : Fin G) (i : Fin n) : 1 ≤ rdepth C R v i := by
  by_contra h
  have h0 : rdepth C R v i = 0 := by omega
  rcases rdepth_spec C R v i with h1 | h1
  · rw [h0] at h1; simp [rootLeaves] at h1
  · have := i.pos; omega

lemma rdepth_tree (v : Fin G) (ℓ : ℕ) : (Finset.univ.filter fun i : Fin n => rdepth C R v i ≤ ℓ).card ≤ 3 ^ ℓ := by
  by_cases hℓ : n ≤ ℓ
  · refine (Finset.card_le_univ _).trans ?_
    rw [Fintype.card_fin]
    exact hℓ.trans (Nat.lt_pow_self (by norm_num)).le
  · refine le_trans (Finset.card_le_card ?_) (rootLeaves_card C R ℓ v)
    intro i hi
    have h1 := (Finset.mem_filter.mp hi).2
    rcases rdepth_spec C R v i with h2 | h2
    · exact rootLeaves_mono C R v h1 h2
    · omega

/-! ## Component channels -/

variable {C R}

lemma rPr_mem (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (w : Fin G → Bool) (x : Fin n → Bool) (u : Fin (n + G)) :
    0 ≤ rPr C R δ w x u ∧ rPr C R δ w x u ≤ 1 := by
  have hn : ∀ e : Fin G → Bool, 0 ≤ pwt (nwt δ) e :=
    pwt_nonneg fun i b => by unfold nwt; split_ifs <;> linarith
  constructor
  · exact Finset.sum_nonneg fun e _ => mul_nonneg (hn e) (by split_ifs <;> norm_num)
  · exact (Finset.sum_le_sum fun e _ => mul_le_of_le_one_right (hn e)
      (by split_ifs <;> norm_num)).trans_eq (sum_pwt (nwt_sum δ (G := G)))

lemma gPr_step (h0 : 1 / 6 ≤ δ) (h1 : δ < 1 / 2) (hR : sharedGates C ⊆ R) (w : Fin G → Bool) (x x' : Fin n → Bool)
    {g : Fin G} (hg : AncW C g C.outWire) {ℓ : ℕ}
    (h : ∀ j, InQuad (qa δ ℓ) (rPr C R δ w x (pw C g j)) (rPr C R δ w x' (pw C g j))) :
    InQuad (qa δ (ℓ + 1)) (gPr C R δ w x g) (gPr C R δ w x' g) := by
  rw [gPr_eq hR w x hg, gPr_eq hR w x' hg]
  apply quad_step h0 h1
  intro j
  split_ifs
  · exact h j
  · exact inQuad_same (qa_mem h0 h1 ℓ).1 (qa_mem h0 h1 ℓ).2 le_rfl zero_le_one

/-- A wire whose component has no occurrence of `i` above depth `k` has law in `Q((1-b_k)/2)`. -/
lemma rPr_quad (h0 : 1 / 6 ≤ δ) (h1 : δ < 1 / 2) (hR : sharedGates C ⊆ R) (w : Fin G → Bool) (x : Fin n → Bool)
    (i : Fin n) (u : Fin (n + G)) (hu : ∀ g, u = gw g → AncW C g C.outWire) (k : ℕ)
    (hk : ∀ ℓ < k, i ∉ leaves C R ℓ u) :
    InQuad (qa δ k) (rPr C R δ w x u) (rPr C R δ w (flipInput x i) u) := by
  have hz : ∀ u, InQuad (qa δ 0) (rPr C R δ w x u) (rPr C R δ w (flipInput x i) u) := by
    intro u
    have a := rPr_mem (C := C) (R := R) (by linarith : 0 ≤ δ) (by linarith) w x u
    have b := rPr_mem (C := C) (R := R) (by linarith : 0 ≤ δ) (by linarith) w (flipInput x i) u
    have : qa δ 0 = 0 := by simp [qa, contrastSeq]
    rw [this]; exact inQuad_zero a.1 a.2 b.1 b.2
  have hsame : ∀ u, rPr C R δ w x u = rPr C R δ w (flipInput x i) u →
      InQuad (qa δ k) (rPr C R δ w x u) (rPr C R δ w (flipInput x i) u) := by
    intro u h
    have a := rPr_mem (C := C) (R := R) (by linarith : 0 ≤ δ) (by linarith) w (flipInput x i) u
    rw [h]; exact inQuad_same (qa_mem h0 h1 k).1 (qa_mem h0 h1 k).2 a.1 a.2
  obtain ⟨m, hm⟩ : ∃ m, u.1 = m := ⟨_, rfl⟩
  induction m using Nat.strong_induction_on generalizing u k with
  | ind m ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact hz u
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rcases wire_cases u with ⟨l, rfl⟩ | ⟨g, rfl⟩
    · apply hsame
      have hl : l ≠ i := by
        rintro rfl
        exact hk 0 (by omega) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      unfold rPr
      simp only [rdW_prim]
      have : flipInput x i l = x l := by unfold flipInput; simp [hl]
      rw [this]
    · by_cases hg : g ∈ R
      · apply hsame; unfold rPr; simp only [rdW_root hg]
      · have hc := hu g rfl
        have e : ∀ y, rPr C R δ w y (gw g) = gPr C R δ w y g := by
          intro y; unfold rPr gPr; simp only [rdW_gate hg]
        rw [e, e]
        apply gPr_step h0 h1 hR w x _ hc
        intro j
        have hlt := pw_lt (C := C) g j
        simp only [gw] at hm
        refine ih _ (by omega) (pw C g j) (fun a ha => ancW_parent C hc ha) k' (fun ℓ hℓ hmem => ?_) (fun u h => ?_) rfl
        · apply hk (ℓ + 1) (by omega)
          refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hg⟩,
            Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hmem⟩⟩)
        · have a := rPr_mem (C := C) (R := R) (by linarith : 0 ≤ δ) (by linarith) w (flipInput x i) u
          rw [h]; exact inQuad_same (qa_mem h0 h1 k').1 (qa_mem h0 h1 k').2 a.1 a.2

lemma gPr_quad (h0 : 1 / 6 ≤ δ) (h1 : δ < 1 / 2) (hR : sharedGates C ⊆ R) (w : Fin G → Bool) (x : Fin n → Bool)
    (i : Fin n) {v : Fin G} (hv : AncW C v C.outWire) :
    InQuad (qa δ (rdepth C R v i)) (gPr C R δ w x v) (gPr C R δ w (flipInput x i) v) := by
  have hp := rdepth_pos C R v i
  obtain ⟨k, hk⟩ : ∃ k, rdepth C R v i = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hp).symm⟩
  rw [hk]
  apply gPr_step h0 h1 hR w x _ hv
  intro j
  refine rPr_quad h0 h1 hR w x i _ (fun a ha => ancW_parent C hv ha) k fun ℓ hℓ hmem => ?_
  exact rdepth_min C R (v := v) (i := i) (ℓ := ℓ + 1) (by omega)
    (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hmem⟩)

/-! ## Joint law of the roots -/

/-- Conditional law of the value at `v` (roots) and a point mass (other gates). -/
noncomputable def rK (C : BoolCircuit n 3 G) (R : Finset (Fin G)) (δ : ℝ) (x : Fin n → Bool) (v : Fin G)
    (w : Fin G → Bool) : ℝ :=
  if v ∈ R then ∑ e, pwt (nwt δ) e * (if gtV C R w x e v = w v then 1 else 0) else if w v = false then 1 else 0

/-- Root values, masked outside `R`. -/
def rootVec (C : BoolCircuit n 3 G) (R : Finset (Fin G)) (x : Fin n → Bool) (e : Fin G → Bool) : Fin G → Bool :=
  fun v => if v ∈ R then wv C x e (gw v) else false

/-- Chain rule for the root transcript. -/
lemma rootVec_law (hR : sharedGates C ⊆ R) (hcone : ∀ v ∈ R, AncW C v C.outWire) (x : Fin n → Bool)
    (w : Fin G → Bool) :
    ∑ e, pwt (nwt δ) e * (if rootVec C R x e = w then (1 : ℝ) else 0) = ∏ v, rK C R δ x v w := by
  classical
  have h1 := sum_pwt_prod (nwt_sum δ (G := G)) Finset.univ (fun v => if v ∈ R then gSupp C R v else ∅)
    (fun v e => if v ∈ R then (if gtV C R w x e v = w v then (1 : ℝ) else 0) else if w v = false then 1 else 0)
    (fun v _ a b h => by
      by_cases hv : v ∈ R
      · simp only [if_pos hv] at h ⊢
        rw [gtV_congr_noise w x (hcone v hv) h]
      · simp only [if_neg hv])
    (fun u _ v _ huv => by
      by_cases hu : u ∈ R
      · by_cases hv : v ∈ R
        · rw [if_pos hu, if_pos hv, Finset.disjoint_left]
          intro a ha hb
          exact huv (component_disjoint_roots C R hR hu hv (mem_gSupp (hcone u hu) ha) (mem_gSupp (hcone v hv) hb))
        · rw [if_neg hv]; exact Finset.disjoint_empty_right _
      · rw [if_neg hu]; exact Finset.disjoint_empty_left _)
  have h2 : ∀ v, ∑ e, pwt (nwt δ) e *
      (if v ∈ R then (if gtV C R w x e v = w v then (1 : ℝ) else 0) else if w v = false then 1 else 0) =
      rK C R δ x v w := by
    intro v; unfold rK
    by_cases hv : v ∈ R
    · simp only [if_pos hv]
    · simp only [if_neg hv]; rw [← Finset.sum_mul, sum_pwt (nwt_sum δ (G := G)), one_mul]
  simp only [h2] at h1
  rw [← h1]
  apply Finset.sum_congr rfl; intro e _
  congr 1
  by_cases h : rootVec C R x e = w
  · rw [if_pos h]
    symm
    apply Finset.prod_eq_one; intro v _
    by_cases hv : v ∈ R
    · rw [if_pos hv, if_pos]
      refine (frozen_iff w x e).mpr (fun u hu => ?_) v hv
      rw [← h]; simp [rootVec, hu]
    · rw [if_neg hv, if_pos]; rw [← h]; simp [rootVec, hv]
  · rw [if_neg h]
    symm
    by_contra hne
    apply h
    have h3 : ∀ v, (if v ∈ R then (if gtV C R w x e v = w v then (1 : ℝ) else 0) else if w v = false then 1 else 0) ≠ 0 :=
      fun v hz => hne (Finset.prod_eq_zero (Finset.mem_univ v) hz)
    have h4 : ∀ v ∈ R, gtV C R w x e v = w v := by
      intro v hv
      by_contra hcon
      exact h3 v (by rw [if_pos hv, if_neg hcon])
    funext v
    unfold rootVec
    by_cases hv : v ∈ R
    · rw [if_pos hv]; exact (frozen_iff w x e).mp h4 v hv
    · rw [if_neg hv]
      by_contra hcon
      exact h3 v (by rw [if_neg hv, if_neg (Ne.symm hcon)])

/-- Law of the masked root vector. -/
noncomputable def rootDist (C : BoolCircuit n 3 G) (R : Finset (Fin G)) (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (x : Fin n → Bool) : ProbDist (Fin G → Bool) where
  pmf := fun w => ∑ e, pwt (nwt δ) e * (if rootVec C R x e = w then (1 : ℝ) else 0)
  nonneg := fun w => Finset.sum_nonneg fun e _ => mul_nonneg
    (pwt_nonneg (fun i b => by unfold nwt; split_ifs <;> linarith) e) (by split_ifs <;> norm_num)
  sum_one := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    simp [sum_pwt (nwt_sum δ (G := G))]

/-- **Root transcript bound.** -/
theorem transcript_bound (h0 : 1 / 6 ≤ δ) (h1 : δ < 1 / 2) (hR : sharedGates C ⊆ R)
    (hcone : ∀ v ∈ R, AncW C v C.outWire) {o : Fin G} (ho : C.outWire = gw o) (hoR : o ∈ R)
    (x : Fin n → Bool) (i : Fin n) :
    (circuitOutputProb C δ x - circuitOutputProb C δ (flipInput x i)) ^ 2 ≤
      ∑ v ∈ R, contrastSeq δ (rdepth C R v i) ^ 2 := by
  classical
  have h00 : 0 ≤ δ := by linarith
  have h11 : δ ≤ 1 := by linarith
  set y := flipInput x i with hy
  set P := rootDist C R h00 h11 x with hP
  set Q := rootDist C R h00 h11 y with hQ
  -- output probabilities are read from the transcript
  have hout : ∀ z, circuitOutputProb C δ z =
      ∑ w, (rootDist C R h00 h11 z).pmf w * (if w o then 1 else 0) := by
    intro z
    rw [circuitOutputProb_eq]
    simp only [rootDist, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro e _
    rw [Finset.sum_eq_single (rootVec C R z e)]
    · rw [if_pos rfl, mul_one]
      congr 2
      have : rootVec C R z e o = wv C z e C.outWire := by unfold rootVec; rw [if_pos hoR, ho]
      rw [this]; rfl
    · intro w _ hw; rw [if_neg (Ne.symm hw)]; ring
    · intro h; exact absurd (Finset.mem_univ _) h
  have hTV := abs_sub_le_tvDistance_postproc P Q (fun w => if w o then 1 else 0)
    (fun w => by split_ifs <;> norm_num) (fun w => by split_ifs <;> norm_num)
  rw [← hout x, ← hout y] at hTV
  have hsq : (circuitOutputProb C δ x - circuitOutputProb C δ y) ^ 2 ≤ tvDistance P Q ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hTV 2
  have hBC := bhattacharyya_tv_sq_le P Q
  -- chain bound for the affinity
  set c : Fin G → ℝ := fun v => if v ∈ R then Real.sqrt (1 - contrastSeq δ (rdepth C R v i) ^ 2) else 1 with hc
  have hKnn : ∀ z v w, 0 ≤ rK C R δ z v w := by
    intro z v w; unfold rK
    split_ifs
    · exact Finset.sum_nonneg fun e _ => mul_nonneg
        (pwt_nonneg (fun i b => by unfold nwt; split_ifs <;> linarith) e) (by split_ifs <;> norm_num)
    · norm_num
    · norm_num
  have hKc : ∀ z v w w', (∀ u, u ≤ v → w u = w' u) → rK C R δ z v w = rK C R δ z v w' := by
    intro z v w w' h
    unfold rK
    rw [h v le_rfl]
    have : ∀ e, gtV C R w z e v = gtV C R w' z e v := fun e =>
      gtV_congr_roots z e v fun g hg => h g (Fin.le_def.mpr hg.le)
    simp only [this]
  have hchain := chain_lower (fun v w => Real.sqrt (rK C R δ x v w * rK C R δ y v w)) c
    (fun v w w' h => by rw [hKc x v w w' h, hKc y v w w' h])
    (fun v w => Real.sqrt_nonneg _)
    (fun v => by rw [hc]; dsimp only; split_ifs; exacts [Real.sqrt_nonneg _, zero_le_one])
    (fun v w => by
      rw [Fintype.sum_bool]
      by_cases hv : v ∈ R
      · have hval : ∀ z b, rK C R δ z v (Function.update w v b) = if b then gPr C R δ w z v else 1 - gPr C R δ w z v := by
          intro z b
          unfold rK
          rw [if_pos hv, Function.update_self]
          have : ∀ e, gtV C R (Function.update w v b) z e v = gtV C R w z e v := fun e =>
            gtV_congr_roots z e v fun g hg => Function.update_of_ne (by rintro rfl; exact lt_irrefl _ hg) _ _
          simp only [this]
          exact prob_bool b
        simp only [hval, if_true, Bool.false_eq_true, if_false]
        rw [hc]; dsimp only; rw [if_pos hv]
        have hq := gPr_quad h0 h1 hR w x i (hcone v hv)
        have := quad_affinity (qa_mem h0 h1 _).1 (qa_mem h0 h1 _).2 hq
        have e : 1 - 2 * qa δ (rdepth C R v i) = contrastSeq δ (rdepth C R v i) := by unfold qa; ring
        rwa [e] at this
      · have hval : ∀ z b, rK C R δ z v (Function.update w v b) = if b = false then 1 else 0 := by
          intro z b; unfold rK; rw [if_neg hv, Function.update_self]
        simp only [hval]
        rw [hc]; dsimp only; rw [if_neg hv]; norm_num)
  have hBCeq : ∑ w, Real.sqrt (P.pmf w * Q.pmf w) = ∑ w, ∏ v, Real.sqrt (rK C R δ x v w * rK C R δ y v w) := by
    apply Finset.sum_congr rfl; intro w _
    have e1 : P.pmf w = ∏ v, rK C R δ x v w := rootVec_law hR hcone x w
    have e2 : Q.pmf w = ∏ v, rK C R δ y v w := rootVec_law hR hcone y w
    rw [e1, e2, ← Finset.prod_mul_distrib]
    exact Real.sqrt_prod _ fun v _ => mul_nonneg (hKnn x v w) (hKnn y v w)
  rw [← hBCeq] at hchain
  have hcnn : 0 ≤ ∏ v, c v := Finset.prod_nonneg fun v _ => by
    rw [hc]; dsimp only; split_ifs; exacts [Real.sqrt_nonneg _, zero_le_one]
  have hsqc : (∏ v, c v) ^ 2 = ∏ v ∈ R, (1 - contrastSeq δ (rdepth C R v i) ^ 2) := by
    rw [← Finset.prod_pow]
    rw [← Finset.prod_subset (Finset.subset_univ R)]
    · apply Finset.prod_congr rfl; intro v hv
      rw [hc]; dsimp only; rw [if_pos hv, Real.sq_sqrt]
      have := contrastSeq_bounds h0 h1 (rdepth C R v i)
      nlinarith [this.1, this.2]
    · intro v _ hv; rw [hc]; dsimp only; rw [if_neg hv]; norm_num
  have h5 : (∏ v, c v) ^ 2 ≤ (∑ w, Real.sqrt (P.pmf w * Q.pmf w)) ^ 2 := pow_le_pow_left₀ hcnn hchain 2
  have h6 := one_sub_prod_le_sum R (fun v => contrastSeq δ (rdepth C R v i) ^ 2) (fun v _ => sq_nonneg _)
    (fun v _ => by
      have := contrastSeq_bounds h0 h1 (rdepth C R v i)
      nlinarith [this.1, this.2])
  rw [hsqc] at h5
  linarith

end

end InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport
