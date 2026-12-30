import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.PassOffset
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.PassCounting

/-! Finite quantile converse. All received words in the schedule are valid.
The only asymptotic quantities left are externally specified code parameters. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Pass
open Real Set

variable {m N d : ℕ} {p r ξ η γ : ℝ} {A C T : Type}
    [Fintype A] [Nonempty A] [Fintype C] [Nonempty C] [Fintype T]

def Eligible (R : ℝ) (Z : Rule (Fin N) A (Bits m)) :=
  0 < Z.size ∧ effective m Z ∈ Ioc (0:ℝ) 1 ∧ R*N ≤ effective m Z * Z.cut

def Radius (φ : Fin N → A → Bits m) (X : C → Fin N → A)
    (Z : T → Rule (Fin N) A (Bits m)) (p : ℝ) : Prop :=
  ∀ x y, (distance φ (X x) y:ℝ) ≤ p*m*N → ∃ t, Hits (Z t) (X x) y

lemma scheduled_sparse (hr : r ∈ Ioo (0:ℝ) 1) (h : Offset (u r) ξ η)
    (hm : 1 ≤ ξ*m) (hm' : 0 < m) (hg : 1 ≤ γ*N) (hd : (d:ℝ) ≤ γ*N)
    (φ : Fin N → A → Bits m) {Z : Rule (Fin N) A (Bits m)} (hz : Eligible (r+3*γ) Z) :
    Sparse (shell φ (plan hr h hm)) Z (delta m η) γ d := by
  let x := effective m Z
  obtain ⟨hz,hx,hcut⟩ := hz
  change x ∈ Ioc (0:ℝ) 1 at hx
  change _ ≤ x*Z.cut at hcut
  refine ⟨early N (r/x),?_,?_⟩
  · intro i hi
    have ht : r/x < point i := lt_of_not_ge fun he => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)
    have hy := (point_mem i).2
    exact shell_drop φ _ Z hz hm' i (((h.round hm (profile_mem hr hy)).2.2).trans
      (profile_late hr hy hx.1 ht).le)
  · rw [Fintype.card_fin]
    have hl := early_card (N:=N) (div_pos hr.1 hx.1).le
    have hi : x*(r/x*N) = r*N := by rw [← mul_assoc,mul_div_cancel₀ _ hx.1.ne']
    have hw := mul_le_of_le_one_left (show 0 ≤ γ*N from by linarith) hx.2
    apply le_of_mul_le_mul_left _ hx.1
    linarith only [mul_le_mul_of_nonneg_left hl hx.1.le,hi,hcut,hw,hg,
      mul_le_mul_of_nonneg_left hd hx.1.le,hx.2]

lemma schedule_bound (hr : r ∈ Ioo (0:ℝ) 1) (h : Offset (u r) ξ η)
    (hp : P r+2*ξ ≤ p) (hm : 1 ≤ ξ*m) (hm' : 0 < m)
    (hn : 0 < N) (hg : 1 ≤ γ*N) (hg' : 0 < γ) (hd : (d:ℝ) ≤ γ*N)
    {φ : Fin N → A → Bits m} {X : C → Fin N → A}
    {Z : T → Rule (Fin N) A (Bits m)} (hx : Uniform X d)
    (hz : ∀ t, Eligible (r+3*γ) (Z t)) (hc : Radius φ X Z p) :
    γ^d ≤ Fintype.card T * (2:ℝ)^N * delta m η ^ d := by
  have hs := fun t => scheduled_sparse hr h hm hm' hg hd φ (hz t)
  have hb : Covered (shell φ (plan hr h hm)) X Z := by
    intro x y hy
    apply hc
    rw [shell_distance φ _ hy]
    exact (plan_budget hr h hm hn).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  simpa using counting hb hx hg'.le (delta_pos m η).le hs

open Lean in
run_cmd do
  for n in #[``Eligible, ``Radius, ``scheduled_sparse, ``schedule_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Pass
end
