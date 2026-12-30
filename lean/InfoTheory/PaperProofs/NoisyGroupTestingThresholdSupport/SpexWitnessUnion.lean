import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexExposure

/-! A finite union estimate for all overlapping donor and receiver sets. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Finset

variable {Ω ι : Type*} [Fintype Ω]

theorem weight_cover (P : Ω → Prop) (s : Finset ι) (Q : ι → Ω → Prop)
    (h : ∀ x, P x → ∃ i ∈ s, Q i x)
    {B : ℝ} (hb : ∀ i ∈ s, weight (Q i) ≤ B) : weight P ≤ s.card * B := by
  classical
  calc
    weight P ≤ ∑ i ∈ s, weight (Q i) := by
      unfold weight
      rw [sum_comm (s := s)]
      apply sum_le_sum
      intro x _
      split
      · rename_i hp
        obtain ⟨i,hi,hq⟩ := h x hp
        have hh := single_le_sum (f := fun k => if Q k x then (1:ℝ) else 0)
          (fun k (_ : k ∈ s) => by split <;> norm_num) hi
        simpa [hq] using hh
      · exact sum_nonneg fun _ _ => by split <;> norm_num
    _ ≤ ∑ _i ∈ s, B := sum_le_sum hb
    _ = _ := by simp

private theorem witness_cost {n t r : ℕ} (h : t < 6*r) {q : ℝ} (hq : 0 ≤ q)
    (hsmall : (n+1:ℝ)^9*q ≤ 1) :
    ((n.choose t:ℝ)*(n.choose r:ℝ))*q^r ≤ 1/(n+1:ℝ)^3 := by
  let b := (n+1:ℝ)
  have hb : 1 ≤ b := by unfold b; simp
  have hp (k : ℕ) : (n.choose k:ℝ) ≤ b^k := by
    unfold b
    exact_mod_cast (Nat.choose_le_pow n k).trans
      (Nat.pow_le_pow_left (Nat.le_succ n) k)
  rw [le_div_iff₀ (by positivity)]
  have hcost : (n.choose t:ℝ)*(n.choose r:ℝ)*b^3 ≤ (b^9)^r := by
    calc
      _ ≤ b^t*b^r*b^3 := by gcongr <;> first | apply hp | unfold b; positivity
      _ = b^(t+r+3) := by rw [pow_add, pow_add]
      _ ≤ b^(9*r) := pow_le_pow_right₀ hb (by omega)
      _ = _ := pow_mul _ _ _
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right hcost (pow_nonneg hq _)).trans ?_
  rw [← mul_pow]
  exact pow_le_one₀ (by unfold b; positivity) hsmall

variable {n : ℕ}

theorem witness_union (P : Ω → Prop)
    (Q : Bool → Finset (Fin n) → Finset (Fin n) → Ω → Prop)
    (h : ∀ x, P x → ∃ f M R, Q f M R x ∧ M.card < 6*R.card)
    {q : ℝ} (hq : 0 ≤ q) (hsmall : (n+1:ℝ)^9*q ≤ 1)
    (hw : ∀ f M R, weight (Q f M R) ≤ (Fintype.card Ω:ℝ)*q^R.card) :
    weight P ≤ (Fintype.card Ω:ℝ)*(2/(n+1:ℝ)) := by
  let s := (univ : Finset Bool) ×ˢ (range (n+1) ×ˢ range (n+1))
  let W (j : Bool × ℕ × ℕ) (x : Ω) := j.2.1 < 6*j.2.2 ∧
    ∃ M R, M.card = j.2.1 ∧ R.card = j.2.2 ∧ Q j.1 M R x
  have hc (x) (hx : P x) : ∃ j ∈ s, W j x := by
    obtain ⟨f,M,R,he,hr⟩ := h x hx
    exact ⟨(f,M.card,R.card),by simp [s,Nat.lt_succ_iff,
      show M.card ≤ n by simpa using card_le_univ M,
      show R.card ≤ n by simpa using card_le_univ R],hr,M,R,rfl,rfl,he⟩
  let N := (Fintype.card Ω:ℝ)
  refine (weight_cover P s W hc (B := N*(1/(n+1:ℝ)^3)) ?_).trans ?_
  · rintro ⟨f,t,r⟩ _
    by_cases ht : t < 6*r
    · let U := (univ : Finset (Fin n)).powersetCard t ×ˢ (univ : Finset (Fin n)).powersetCard r
      let G (a : Finset (Fin n) × Finset (Fin n)) := Q f a.1 a.2
      have hh (x) (hx : W (f,t,r) x) : ∃ a ∈ U, G a x := by
        obtain ⟨_,M,R,hM,hR,hq'⟩ := hx
        exact ⟨(M,R),by simp [U,hM,hR],hq'⟩
      have hu (a) (ha : a ∈ U) : weight (G a) ≤ N*q^r := by
        have hr := (mem_powersetCard.mp (mem_product.mp ha).2).2
        simpa [G,N,hr] using hw f a.1 a.2
      refine (weight_cover _ _ _ hh hu).trans ?_
      simp only [U, card_product, card_powersetCard, card_univ, Fintype.card_fin, Nat.cast_mul]
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (witness_cost ht hq hsmall) (by unfold N; positivity)
    · have hz : weight (W (f,t,r)) = 0 := by simp [weight,W,ht]
      rw [hz]
      unfold N
      positivity
  · simp only [s, N, card_product, card_univ, Fintype.card_bool, card_range]
    push_cast
    apply le_of_eq
    field_simp
    <;> ring

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  let axs ← collectAxioms ``witness_union
  let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
  unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
