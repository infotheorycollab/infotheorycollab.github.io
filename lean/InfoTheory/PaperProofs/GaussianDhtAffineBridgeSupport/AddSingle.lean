import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.AddBlock

/-! # From blocks to single letters

Repeated letters are averaged by a time-sharing variable that is part of the auxiliary. -/

open Real Finset Function

noncomputable section

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.GaussianDhtAffineBridge

section Mix

variable {X Y : Type} [Fintype X] [Fintype Y] {ι : Type} [Fintype ι]

/-- The auxiliary that contains the time-sharing variable. -/
def mixAux {U : ι → Type} (w : ι → ℝ) (ρ : ∀ i, U i → X → ℝ) : (Σ i, U i) → X → ℝ :=
  fun s x => w s.1 * ρ s.1 s.2 x

theorem info_mix {O : Type} [Fintype O] {U : ι → Type} [∀ i, Fintype (U i)] (w : ι → ℝ)
    (q : O → ℝ) (ν : ∀ i, U i → O → ℝ) :
    info q (fun s : Σ i, U i => fun o => w s.1 * ν s.1 s.2 o) = ∑ i, w i * info q (ν i) := by
  simp only [info, Fintype.sum_sigma, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun u _ => sum_congr rfl fun o _ => ?_
  have h1 : mass (fun o => w i * ν i u o) = w i * mass (ν i u) := by simp [mass, mul_sum]
  rcases eq_or_ne (w i) 0 with h | h
  · simp [h]
  · rw [h1, mul_assoc, rl_smul h]

theorem out_mix {U : ι → Type} (w : ι → ℝ) (ρ : ∀ i, U i → X → ℝ) (W : X → Y → ℝ)
    (s : Σ i, U i) : out W (mixAux w ρ s) = fun y => w s.1 * out W (ρ s.1 s.2) y := by
  funext y; simp only [out, mixAux, mul_sum, mul_assoc]

theorem hanVal_mix {W K : X → Y → ℝ} (hW : IsChan W) (hK : IsChan K) {U : ι → Type}
    [∀ i, Fintype (U i)] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {ρ : ∀ i, U i → X → ℝ}
    (hρ : ∀ i u x, 0 ≤ ρ i u x) :
    hanVal W K (mixAux w ρ) = ∑ i, w i * hanVal W K (ρ i) := by
  simp only [hanVal, Fintype.sum_sigma, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun u _ => ?_
  rw [out_mix]
  exact otc_smul hK ⟨_, isCoupling_out (fun i o => (hW.pos i o).le) hW.sum (hρ i u)⟩ (hw i)

variable {p : X → ℝ} {W K : X → Y → ℝ}

theorem RegC.mix (hW : IsChan W) (hK : IsChan K) {w e r : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (h : ∀ i, RegC p W K (e i) (r i)) :
    RegC p W K (∑ i, w i * e i) (∑ i, w i * r i) := by
  choose h0 h1 U hU ρ h2 h3 h4 h5 using h
  refine ⟨sum_nonneg fun i _ => mul_nonneg (hw i) (h0 i),
    sum_nonneg fun i _ => mul_nonneg (hw i) (h1 i), (Σ i, U i), inferInstance, mixAux w ρ,
    fun s x => mul_nonneg (hw _) (h2 _ _ _), fun x => ?_, ?_, ?_⟩
  · simp only [mixAux, Fintype.sum_sigma, ← mul_sum, h3, ← sum_mul, hw1, one_mul]
  · rw [hanVal_mix hW hK hw h2]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h4 i) (hw i)
  · simp_rw [out_mix]
    rw [info_mix w (out W p) fun i u => out W (ρ i u)]
    have : info p (mixAux w ρ) = ∑ i, w i * info p (ρ i) := info_mix w p ρ
    rw [this, ← sum_sub_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (h5 i) (hw i)

theorem RegX.mix (hW : IsChan W) (hK : IsChan K) {w e r : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (h : ∀ i, RegX p W K (e i) (r i)) :
    RegX p W K (∑ i, w i * e i) (∑ i, w i * r i) := by
  choose h0 h1 U hU ρ h2 h3 h4 h5 using h
  refine ⟨sum_nonneg fun i _ => mul_nonneg (hw i) (h0 i),
    sum_nonneg fun i _ => mul_nonneg (hw i) (h1 i), (Σ i, U i), inferInstance, mixAux w ρ,
    fun s x => mul_nonneg (hw _) (h2 _ _ _), fun x => ?_, ?_, ?_⟩
  · simp only [mixAux, Fintype.sum_sigma, ← mul_sum, h3, ← sum_mul, hw1, one_mul]
  · rw [hanVal_mix hW hK hw h2]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h4 i) (hw i)
  · have : info p (mixAux w ρ) = ∑ i, w i * info p (ρ i) := info_mix w p ρ
    rw [this]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h5 i) (hw i)

theorem info_self {O : Type} [Fintype O] {q : O → ℝ} (hq : ∑ o, q o = 1) :
    info q (fun _ : Unit => q) = 0 := by
  simp [info, mass, hq, rl_self]

theorem RegC.zero (hp : ∀ x, 0 < p x) (hp1 : ∑ x, p x = 1) (hW : IsChan W) (hK : IsChan K) :
    RegC p W K 0 0 :=
  ⟨le_rfl, le_rfl, Unit, inferInstance, fun _ => p, fun _ x => (hp x).le, fun x => by simp,
    hanVal_nonneg hW hK fun _ x => (hp x).le, by
      rw [info_self hp1, info_self (by simpa [mass, hp1] using mass_out hW.sum p), sub_zero]⟩

theorem RegX.zero (hp : ∀ x, 0 < p x) (hp1 : ∑ x, p x = 1) (hW : IsChan W) (hK : IsChan K) :
    RegX p W K 0 0 :=
  ⟨le_rfl, le_rfl, Unit, inferInstance, fun _ => p, fun _ x => (hp x).le, fun x => by simp,
    hanVal_nonneg hW hK fun _ x => (hp x).le, (info_self hp1).le⟩

theorem RegC.scale (hp : ∀ x, 0 < p x) (hp1 : ∑ x, p x = 1) (hW : IsChan W) (hK : IsChan K)
    {e r c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (h : RegC p W K e r) : RegC p W K (c * e) (c * r) := by
  have := RegC.mix (ι := Bool) (w := fun b => if b then c else 1 - c)
    (e := fun b => if b then e else 0) (r := fun b => if b then r else 0) hW hK
    (by rintro (_ | _) <;> simp [hc, hc1]) (by simp)
    (by rintro (_ | _); exacts [RegC.zero hp hp1 hW hK, h])
  simpa using this

theorem RegX.scale (hp : ∀ x, 0 < p x) (hp1 : ∑ x, p x = 1) (hW : IsChan W) (hK : IsChan K)
    {e r c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (h : RegX p W K e r) : RegX p W K (c * e) (c * r) := by
  have := RegX.mix (ι := Bool) (w := fun b => if b then c else 1 - c)
    (e := fun b => if b then e else 0) (r := fun b => if b then r else 0) hW hK
    (by rintro (_ | _) <;> simp [hc, hc1]) (by simp)
    (by rintro (_ | _); exacts [RegX.zero hp hp1 hW hK, h])
  simpa using this

theorem RegC.mono {e e' r r' : ℝ} (h : RegC p W K e r) (h0 : 0 ≤ e') (he : e' ≤ e) (hr : r ≤ r') :
    RegC p W K e' r' := by
  obtain ⟨_, h2, U, hU, ρ, h3, h4, h5, h6⟩ := h
  exact ⟨h0, h2.trans hr, U, hU, ρ, h3, h4, he.trans h5, h6.trans hr⟩

end Mix

namespace Sys

variable {κ : Type} [Fintype κ] [DecidableEq κ] {X Y M : Type} [Fintype X] [DecidableEq X]
  [Fintype Y] [Fintype M] [DecidableEq M] {B : κ → Type} [∀ j, Fintype (B j)]
  (𝒮 : Sys κ X Y B)

/-- `n` independent copies of a system. -/
def block (n : ℕ) : Sys (Fin n × κ) X Y (fun j => B j.2) where
  p j := 𝒮.p j.2
  W j := 𝒮.W j.2
  K j := 𝒮.K j.2
  Ws := univ ×ˢ 𝒮.Ws
  Os := univ ×ˢ 𝒮.Os
  S j := 𝒮.S j.2
  pT j := 𝒮.pT j.2
  K₁ j := 𝒮.K₁ j.2
  K₂ j := 𝒮.K₂ j.2
  p_pos j := 𝒮.p_pos j.2
  p_sum j := 𝒮.p_sum j.2
  hW j := 𝒮.hW j.2
  hK j := 𝒮.hK j.2
  disj := disjoint_left.mpr fun j h h' =>
    disjoint_left.mp 𝒮.disj (mem_product.mp h).2 (mem_product.mp h').2
  hw j h := 𝒮.hw j.2 (mem_product.mp h).2
  ho j h := 𝒮.ho j.2 (mem_product.mp h).2

/-- **Single-letter converse.** -/
theorem single_bound {n : ℕ} (hn : 0 < n) {enc : (Fin n × κ → X) → M → ℝ} (he : IsEnc enc)
    {R : ℝ} (hM : log (Fintype.card M) ≤ n * R) : ∃ e r : κ → ℝ,
      (∀ k ∉ 𝒮.Os, RegC (𝒮.p k) (𝒮.W k) (𝒮.K k) (e k) (r k)) ∧
      (∀ k ∈ 𝒮.Os, RegX (𝒮.p k) (𝒮.W k) (𝒮.K k) (e k) (r k)) ∧
      (𝒮.block n).blockDiv enc ≤ n * ∑ k, e k ∧
      (𝒮.block n).blockDiv enc ≤ n * (∑ k, e k - ∑ k ∈ 𝒮.Ws, e k + (R - ∑ k, r k)) ∧
      ∑ k, r k ≤ R := by
  obtain ⟨_, _, _, _, _, _, ⟨e₁, r₁, a1, rfl, rfl⟩, ⟨e₂, r₂, a2, rfl, rfl⟩, ⟨e₃, r₃, a3, rfl, rfl⟩,
    h1, h2, h3⟩ := (𝒮.block n).block_bound he
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have mW (i : Fin n) (k : κ) : (i, k) ∈ (𝒮.block n).Ws ↔ k ∈ 𝒮.Ws := by simp [block]
  have mO (i : Fin n) (k : κ) : (i, k) ∈ (𝒮.block n).Os ↔ k ∈ 𝒮.Os := by simp [block]
  have hSs : (𝒮.block n).Ss = univ ×ˢ 𝒮.Ss := by
    ext ⟨i, k⟩; simp [Ss, mW, mO]
  let e (j : Fin n × κ) := if j.2 ∈ 𝒮.Ws then e₁ j else if j.2 ∈ 𝒮.Os then e₃ j else e₂ j
  let r (j : Fin n × κ) := if j.2 ∈ 𝒮.Ws then r₁ j else if j.2 ∈ 𝒮.Os then r₃ j else r₂ j
  have hd {k : κ} (h : k ∈ 𝒮.Os) : k ∉ 𝒮.Ws := fun h' => disjoint_left.mp 𝒮.disj h' h
  have hs {k : κ} (h : k ∈ 𝒮.Ss) : k ∉ 𝒮.Ws ∧ k ∉ 𝒮.Os := by simpa [Ss] using h
  have b1 (f g : Fin n × κ → ℝ) (A : Finset κ) (hfg : ∀ i, ∀ k ∈ A, f (i, k) = g (i, k)) :
      ∑ j ∈ univ ×ˢ A, f j = n * ∑ k ∈ A, ∑ i, (n : ℝ)⁻¹ * g (i, k) := by
    rw [sum_product_right, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [← mul_sum, ← mul_assoc, mul_inv_cancel₀ hn'.ne', one_mul]
    exact sum_congr rfl fun i _ => hfg i k hk
  have w1 : ∑ _i : Fin n, (n : ℝ)⁻¹ = 1 := by simp [hn'.ne']
  have w0 (_ : Fin n) : 0 ≤ (n : ℝ)⁻¹ := (inv_pos.mpr hn').le
  have ce1 := b1 e₁ e 𝒮.Ws fun i k hk => by simp [e, hk]
  have cr1 := b1 r₁ r 𝒮.Ws fun i k hk => by simp [r, hk]
  have ce2 := b1 e₂ e 𝒮.Ss fun i k hk => by simp [e, hs hk]
  have cr2 := b1 r₂ r 𝒮.Ss fun i k hk => by simp [r, hs hk]
  have ce3 := b1 e₃ e 𝒮.Os fun i k hk => by simp [e, hk, hd hk]
  have cr3 := b1 r₃ r 𝒮.Os fun i k hk => by simp [r, hk, hd hk]
  rw [hSs] at h1 h2 h3
  change _ ≤ ∑ j ∈ univ ×ˢ 𝒮.Ws, e₁ j + _ + ∑ j ∈ univ ×ˢ 𝒮.Os, e₃ j at h1
  change _ ≤ _ + ∑ j ∈ univ ×ˢ 𝒮.Os, e₃ j + (_ - ∑ j ∈ univ ×ˢ 𝒮.Ws, r₁ j - _ -
    ∑ j ∈ univ ×ˢ 𝒮.Os, r₃ j) at h2
  change ∑ j ∈ univ ×ˢ 𝒮.Ws, r₁ j + _ + ∑ j ∈ univ ×ˢ 𝒮.Os, r₃ j ≤ _ at h3
  rw [ce1, ce2, ce3] at h1
  rw [ce2, ce3, cr1, cr2, cr3] at h2
  rw [cr1, cr2, cr3] at h3
  refine ⟨fun k => ∑ i, (n : ℝ)⁻¹ * e (i, k), fun k => ∑ i, (n : ℝ)⁻¹ * r (i, k),
    fun k hk => RegC.mix (𝒮.hW k) (𝒮.hK k) w0 w1 fun i => ?_,
    fun k hk => RegX.mix (𝒮.hW k) (𝒮.hK k) w0 w1 fun i => ?_, ?_, ?_, ?_⟩
  · by_cases hw : k ∈ 𝒮.Ws
    · simp only [e, r, hw, if_true]; exact a1 (i, k) ((mW i k).mpr hw)
    · simp only [e, r, hw, hk, if_false]; exact a2 (i, k) (by rw [hSs]; simp [Ss, hw, hk])
  · simp only [e, r, hk, hd hk, if_true, if_false]; exact a3 (i, k) ((mO i k).mpr hk)
  · rw [sum_three (𝒮 := 𝒮)]; linarith
  · rw [sum_three (𝒮 := 𝒮), sum_three (𝒮 := 𝒮) fun k => ∑ i, (n : ℝ)⁻¹ * r (i, k)]
    linarith
  · rw [sum_three (𝒮 := 𝒮)]
    refine le_of_mul_le_mul_left ?_ hn'
    linarith

/-- The excess rate can be attached to the letters in `Ws` alone, and all rates can be made
positive at an arbitrarily small loss. -/
theorem split_bound {n : ℕ} (hn : 0 < n) [Nonempty κ] {enc : (Fin n × κ → X) → M → ℝ}
    (he : IsEnc enc) {R : ℝ} (hR : 0 < R) (hM : log (Fintype.card M) ≤ n * R) {η : ℝ}
    (hη : 0 < η) (hη1 : η < 1) : ∃ e r x : κ → ℝ,
      (∀ k ∉ 𝒮.Os, RegC (𝒮.p k) (𝒮.W k) (𝒮.K k) (e k) (r k)) ∧
      (∀ k ∈ 𝒮.Os, RegX (𝒮.p k) (𝒮.W k) (𝒮.K k) (e k) (r k)) ∧
      (∀ k, 0 < x k ∧ r k ≤ x k) ∧ (∀ k ∈ 𝒮.Ws, e k ≤ x k - r k) ∧ ∑ k, x k ≤ R ∧
      (1 - η) * (𝒮.block n).blockDiv enc ≤ n * ∑ k, e k := by
  obtain ⟨e, r, h1, h2, h3, h4, h5⟩ := 𝒮.single_bound hn he hM
  have hη' : 0 ≤ 1 - η := by linarith
  have e0 (k : κ) : 0 ≤ e k := by
    by_cases hk : k ∈ 𝒮.Os; exacts [(h2 k hk).1, (h1 k hk).1]
  have r0 (k : κ) : 0 ≤ r k := by
    by_cases hk : k ∈ 𝒮.Os; exacts [(h2 k hk).2.1, (h1 k hk).2.1]
  let A := ∑ k ∈ 𝒮.Ws, e k
  have hA : 0 ≤ A := sum_nonneg fun k _ => e0 k
  -- the share of the excess rate
  obtain ⟨θ, t0, t1, t2, t3⟩ : ∃ θ, 0 ≤ θ ∧ θ ≤ 1 ∧ θ * A ≤ R - ∑ k, r k ∧
      min A (R - ∑ k, r k) ≤ θ * A := by
    have hB : 0 ≤ R - ∑ k, r k := by linarith
    rcases hA.eq_or_lt with h | h
    · exact ⟨0, le_rfl, zero_le_one, by simpa using hB, by rw [← h]; simp [hB]⟩
    · refine ⟨min A (R - ∑ k, r k) / A, div_nonneg (le_min hA hB) hA,
        (div_le_one h).mpr (min_le_left _ _), ?_, ?_⟩ <;> rw [div_mul_cancel₀ _ h.ne']
      exact min_le_right _ _
  let c (k : κ) : ℝ := if k ∈ 𝒮.Ws then θ else 1
  have c0 (k) : 0 ≤ c k := by simp only [c]; split_ifs <;> [exact t0; exact zero_le_one]
  have c1 (k) : c k ≤ 1 := by simp only [c]; split_ifs <;> [exact t1; exact le_rfl]
  let a (k : κ) : ℝ := if k ∈ 𝒮.Ws then θ * e k else 0
  have a0 (k) : 0 ≤ a k := by
    simp only [a]; split_ifs <;> [exact mul_nonneg t0 (e0 k); exact le_rfl]
  have hsa : ∑ k, a k = θ * A := by simp [a, A, mul_sum, sum_ite_mem]
  have hκ : 0 < (Fintype.card κ : ℝ) := by exact_mod_cast Fintype.card_pos
  have hq : 0 < η * R / Fintype.card κ := by positivity
  refine ⟨fun k => (1 - η) * (c k * e k), fun k => (1 - η) * r k,
    fun k => (1 - η) * (r k + a k) + η * R / Fintype.card κ, fun k hk => ?_, fun k hk => ?_,
    fun k => ⟨?_, ?_⟩, fun k hk => ?_, ?_, ?_⟩
  · exact ((h1 k hk).mono (mul_nonneg (c0 k) (e0 k)) (mul_le_of_le_one_left (e0 k) (c1 k))
      le_rfl).scale (𝒮.p_pos k) (𝒮.p_sum k) (𝒮.hW k) (𝒮.hK k) hη' (by linarith)
  · have : c k = 1 := if_neg fun h => disjoint_left.mp 𝒮.disj h hk
    simp only [this, one_mul]
    exact (h2 k hk).scale (𝒮.p_pos k) (𝒮.p_sum k) (𝒮.hW k) (𝒮.hK k) hη' (by linarith)
  · have := mul_nonneg hη' (add_nonneg (r0 k) (a0 k)); linarith
  · have := mul_nonneg hη' (a0 k); linarith
  · simp only [c, a, hk, if_true]; linarith
  · rw [sum_add_distrib, ← mul_sum, sum_add_distrib, hsa, sum_const, card_univ, nsmul_eq_mul,
      mul_div_cancel₀ _ hκ.ne']
    have := mul_le_mul_of_nonneg_left (show ∑ k, r k + θ * A ≤ R by linarith) hη'
    linarith
  · have hs : ∑ k, c k * e k = ∑ k, e k - A + θ * A := by
      have (k : κ) : c k * e k = e k - (if k ∈ 𝒮.Ws then e k else 0) + a k := by
        simp only [c, a]; split_ifs <;> ring
      simp_rw [this, sum_add_distrib, sum_sub_distrib, hsa]
      simp [A, sum_ite_mem]
    rw [← mul_sum, hs, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hη'
    rcases min_cases A (R - ∑ k, r k) with ⟨h, _⟩ | ⟨h, _⟩
    · refine h3.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n))
    · refine h4.trans (mul_le_mul_of_nonneg_left (by simp only [A] at *; linarith) (Nat.cast_nonneg n))

end Sys

end InfoTheory.PaperProofs.GaussianDhtAffineBridge
