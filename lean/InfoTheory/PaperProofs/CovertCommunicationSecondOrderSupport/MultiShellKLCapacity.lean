import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiShellKLAchievable

/-! Theorem 1. Convert the eventual code bounds to the operational maximum,
with or without a shared key. -/
open InfoTheory InfoTheory.Bridge Real Finset Filter
open scoped Topology
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

variable {I Z Y : Type*} [Fintype I] [Fintype Z] [Fintype Y]

/-- The permitted key counts are selected by A. The natural numbers k and
m denote one less than the numbers of keys and messages. -/
def multiKLSizes (P : Option I → ProbDist Y) (Q : Option I → ProbDist Z)
    (ε s : ℝ) (A : Set ℕ) (n : ℕ) : Set ℕ :=
  {r | ∃ (k m : ℕ), k+1 ∈ A ∧ r = m+1 ∧
      ∃ (enc : Fin (k+1) → Fin (m+1) → Fin n → Option I)
        (dec : Fin (k+1) → (Fin n → Y) → Fin (m+1)),
        (∀ a j, (∑ y, if dec a y ≠ j then (trueWordLaw (P ∘ enc a j)).pmf y else 0) ≤ ε) ∧
        klNats (multiWardenMixture Q (Function.uncurry enc)) (iidDist (Q none) n) ≤ s^2/2}

theorem multiOperational_capacity {S : ℕ → Set ℕ} {D B : ℝ}
    (hpos : ∀ n r, r ∈ S n → 0 < (r:ℝ))
    (hlow : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∃ r ∈ S n,
      |(log r - D * √n) / (n:ℝ)^(1/4:ℝ) - B| < η)
    (hhigh : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ r ∈ S n,
      log r < D * √n + (B+η) * (n:ℝ)^(1/4:ℝ)) :
    (∀ᶠ n : ℕ in atTop, IsGreatest (S n) (sSup (S n))) ∧
    Tendsto (fun n : ℕ => (log ((sSup (S n) : ℕ) : ℝ) - D * √n) / (n:ℝ)^(1/4:ℝ)) atTop (𝓝 B) := by
  have hmax : ∀ᶠ n : ℕ in atTop, IsGreatest (S n) (sSup (S n)) := by
    filter_upwards [hlow 1 zero_lt_one, hhigh 1 zero_lt_one] with n hl hh
    obtain ⟨r,hr,_⟩ := hl
    apply (show (S n).Nonempty from ⟨r,hr⟩).isGreatest_csSup
    refine (Set.finite_Iic ⌈exp (D * √n + (B+1)*(n:ℝ)^(1/4:ℝ))⌉₊).subset ?_
    intro j hj
    change j ≤ ⌈exp (D * √n + (B+1)*(n:ℝ)^(1/4:ℝ))⌉₊
    exact_mod_cast (((Real.log_lt_iff_lt_exp (hpos n j hj)).mp (hh j hj)).le.trans
      (Nat.le_ceil _))
  refine ⟨hmax,Metric.tendsto_nhds.mpr ?_⟩
  intro η hη
  filter_upwards [hlow η hη, hhigh η hη, hmax, eventually_gt_atTop 0] with n hl hh hm hn
  obtain ⟨r,hr,hb⟩ := hl
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ)^(1/4:ℝ) := by positivity
  have hu := hh _ hm.1
  have hle := Real.log_le_log (hpos n r hr) (Nat.cast_le.mpr (hm.2 hr))
  rw [Real.dist_eq, abs_lt]
  constructor
  · exact (abs_lt.mp hb).1.trans_le (sub_le_sub
      (div_le_div_of_nonneg_right (sub_le_sub hle le_rfl) hp.le) le_rfl)
  · apply sub_lt_iff_lt_add.mpr
    apply (div_lt_iff₀ hp).mpr
    linarith only [hu]

theorem multiKL_capacity {P : Option I → ProbDist Y} {Q : Option I → ProbDist Z}
    {ε s D B : ℝ} {A : Set ℕ}
    (hlow : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∃ r ∈ multiKLSizes P Q ε s A n,
      |(log r - D * √n) / (n:ℝ)^(1/4:ℝ) - B| < η)
    (hhigh : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ r ∈ multiKLSizes P Q ε s A n,
      log r < D * √n + (B+η) * (n:ℝ)^(1/4:ℝ)) :
    let S := multiKLSizes P Q ε s A
    (∀ᶠ n : ℕ in atTop, IsGreatest (S n) (sSup (S n))) ∧
    Tendsto (fun n : ℕ => (log ((sSup (S n) : ℕ) : ℝ) - D * √n) / (n:ℝ)^(1/4:ℝ)) atTop (𝓝 B) := by
  intro S
  have hpos (n r) (hr : r ∈ S n) : 0 < (r:ℝ) := by
    obtain ⟨k,m,_,rfl,_⟩ := hr
    positivity
  exact multiOperational_capacity hpos hlow hhigh

open Lean in
run_cmd do
  let common := (← Lean.collectAxioms ``multiOperational_capacity).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless common.isEmpty do throwError "multiOperational_capacity depends on disallowed axioms: {common}"
  let extra := (← Lean.collectAxioms ``multiKL_capacity).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "multiKL_capacity depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
