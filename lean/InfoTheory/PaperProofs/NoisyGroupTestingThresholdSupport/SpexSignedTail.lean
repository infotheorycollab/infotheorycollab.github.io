import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexSignedType
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexSignedUpdate

/-! Conditional sign tails for one group of items with common status. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Finset

variable {n T : ℕ}

/-- The score identity also holds when Y = 0, when every row is tainted. -/
theorem score_type (pool : Fin T → Finset (Fin n)) (b : Fin T → Bool)
    (S : Finset (Fin n)) (i : Fin n) {D : ℕ} (hD : 0 < D)
    {Y Z : ℕ} (hy : (clean pool S i).card = Y)
    (hz : ((clean pool S i).filter fun j => b j).card = Z) :
    (signedCount pool b S i : ℝ) / D = (Y:ℝ)/D*(2*((Z:ℝ)/Y)-1) := by
  rw [signedCount_eq, hz, hy]
  push_cast
  by_cases hY : Y = 0
  · have hh : Z ≤ Y := by rw [← hz, ← hy]; exact card_filter_le _ _
    have hZ : Z = 0 := by omega
    simp [hY, hZ]
  field_simp

theorem fraction_mem {a b : ℕ} (h : a ≤ b) : (a:ℝ)/b ∈ Set.Icc (0:ℝ) 1 := by
  by_cases hb : b = 0
  · simp [hb]
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast h)⟩

noncomputable def tailMass (pool : Fin T → Finset (Fin n)) (S : Finset (Fin n))
    (D : ℕ) (u : Fin T → ℝ) (bad : ℝ → Prop) (i : Fin n) : ℝ := by
  classical
  exact ∑ b : Fin T → Bool, if bad ((signedCount pool b S i : ℝ)/D) then
    bernoulliCubeMass u b else 0

/-- A single-item bound for fixed untainted degree Y. The assumed exponent
is needed only for sign types in the event. -/
theorem tailMass_le {pool : Fin T → Finset (Fin n)} {S : Finset (Fin n)}
    {D Y : ℕ} (hD : 0 < D) (i : Fin n) (hy : (clean pool S i).card = Y)
    {u : Fin T → ℝ} (hu : ∀ j, u j ∈ Set.Icc (0:ℝ) 1)
    {q : ℝ} (hq : q ∈ Set.Ioo (0:ℝ) 1) (hc : ∀ j ∈ clean pool S i, u j = q)
    {bad : ℝ → Prop} {w : ℝ}
    (hw : ∀ z ∈ Set.Icc (0:ℝ) 1, bad ((Y:ℝ)/D*(2*z-1)) → w ≤ Y * binaryKL z q) :
    tailMass pool S D u bad i ≤ (Y+1:ℝ)*Real.exp (-w) := by
  classical
  let C := clean pool S i
  let cnt (b : Fin T → Bool) := (C.filter fun j => b j).card
  have hm (b) (_ : b ∈ univ) : cnt b ∈ range (Y+1) :=
    mem_range.mpr (Nat.lt_succ_of_le ((card_filter_le _ _).trans hy.le))
  unfold tailMass
  rw [← sum_fiberwise_of_maps_to hm]
  have hr : (Y+1:ℝ)*Real.exp (-w) = ∑ _Z ∈ range (Y+1), Real.exp (-w) := by simp
  rw [hr]
  apply sum_le_sum
  intro Z hZ
  have hzy := Nat.le_of_lt_succ (mem_range.mp hZ)
  by_cases h : bad ((Y:ℝ)/D*(2*((Z:ℝ)/Y)-1))
  · have bound := sign_type_le C u hu hq hc Z (hzy.trans hy.ge)
    rw [← sum_filter, show C.card = Y from hy] at bound
    refine le_trans (le_trans (sum_le_sum ?_) bound) (Real.exp_le_exp.mpr
      (neg_le_neg (hw _ (fraction_mem hzy) h)))
    intro b _
    split
    · exact le_rfl
    · exact bernoulliCubeMass_nonneg u (fun j => (hu j).1) (fun j => (hu j).2) b
  · refine le_trans (le_of_eq (sum_eq_zero ?_)) (Real.exp_nonneg _)
    intro b hb
    rw [score_type pool b S i hD hy (show cnt b = Z from (mem_filter.mp hb).2)]
    simp [h]

/-- A deterministic envelope on the number of items of each untainted
degree. Its exponent uses D itself, so D need not equal β x log n exactly. -/
def TypeEnvelope (pool : Fin T → Finset (Fin n)) (S A : Finset (Fin n))
    (D : ℕ) (x a ε L : ℝ) : Prop :=
  (∀ i ∈ A, (clean pool S i).card ≤ D) ∧
    ∀ Y ≤ D, ((A.filter fun i => (clean pool S i).card = Y).card : ℝ) ≤
      Real.exp ((a+ε)*L-D*binaryKL ((Y:ℝ)/D) (Real.exp (-x)))

/-- Union bound summed over all item degrees and sign types. -/
theorem tailMass_sum {pool : Fin T → Finset (Fin n)} {S A : Finset (Fin n)}
    {D : ℕ} (hD : 0 < D) {x a ε L β γ : ℝ} (hβx : 0 < β*x)
    (hd : (a+2*ε)*L*(β*x) ≤ D*(a+γ))
    (he : TypeEnvelope pool S A D x a ε L)
    {u : Fin T → ℝ} (hu : ∀ j, u j ∈ Set.Icc (0:ℝ) 1)
    {q : ℝ} (hq : q ∈ Set.Ioo (0:ℝ) 1) (hc : ∀ i ∈ A, ∀ j ∈ clean pool S i, u j = q)
    {bad : ℝ → Prop}
    (hb : ∀ y ∈ Set.Icc (0:ℝ) 1, ∀ z ∈ Set.Icc (0:ℝ) 1, bad (y*(2*z-1)) →
      a+γ ≤ β*x*(binaryKL y (Real.exp (-x)) + y*binaryKL z q)) :
    (∑ i ∈ A, tailMass pool S D u bad i) ≤ (D+1:ℝ)^2 * Real.exp (-ε*L) := by
  have hm (i) (hi : i ∈ A) : (clean pool S i).card ∈ range (D+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (he.1 i hi))
  have hr : (D+1:ℝ)^2 * Real.exp (-ε*L) =
      ∑ _Y ∈ range (D+1), (D+1:ℝ)*Real.exp (-ε*L) := by simp; ring
  rw [← sum_fiberwise_of_maps_to hm, hr]
  apply sum_le_sum
  intro Y hY
  have hyd := Nat.le_of_lt_succ (mem_range.mp hY)
  let K := binaryKL ((Y:ℝ)/D) (Real.exp (-x))
  let w := (a+2*ε)*L-D*K
  have hw (z : ℝ) (hz : z ∈ Set.Icc (0:ℝ) 1) (h : bad ((Y:ℝ)/D*(2*z-1))) :
      w ≤ Y * binaryKL z q := by
    have hh := hd.trans (mul_le_mul_of_nonneg_left (hb _ (fraction_mem hyd) z hz h)
      (Nat.cast_nonneg D))
    rw [mul_left_comm (D:ℝ), mul_add (D:ℝ), ← mul_assoc (D:ℝ),
      mul_div_cancel₀ _ (by positivity : (D:ℝ) ≠ 0)] at hh
    rw [mul_comm (β*x)] at hh
    exact sub_le_iff_le_add'.mpr (le_of_mul_le_mul_right hh hβx)
  let B := A.filter fun i => (clean pool S i).card = Y
  calc
    _ ≤ ∑ _i ∈ B, (D+1:ℝ)*Real.exp (-w) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨ha,hy⟩ := mem_filter.mp hi
      exact (tailMass_le hD i hy hu hq (hc i ha) hw).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hyd 1)
          (Real.exp_nonneg _))
    _ ≤ Real.exp ((a+ε)*L-D*K) * ((D+1:ℝ)*Real.exp (-w)) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (he.2 _ hyd) (by positivity)
    _ = _ := by
      rw [mul_left_comm, ← Real.exp_add]
      unfold w
      ring_nf

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  for result in [``score_type, ``tailMass_le, ``tailMass_sum] do
    let axs ← collectAxioms result
    let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
    unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
