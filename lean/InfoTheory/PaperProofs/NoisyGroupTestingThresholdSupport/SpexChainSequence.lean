import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexChainSelection
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexRiskLimit
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexTestBudget
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexRecovery

/-! A fixed finite set of rational weights works for all accuracies and lengths. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex.ChainConfig

open Filter Topology Finset
variable {θ p x β β' : ℝ} (K : ChainConfig θ p x β)

theorem eligible (hθ : θ ∈ Set.Ioo (0:ℝ) 1) (hp : p ∈ Set.Ioo (0:ℝ) (1/2))
    (hx : 0 < x) (hb : 0 < β) (hb' : β < β') :
    ∃ J : ℕ, 0 < J ∧ ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      let k := ⌊(n:ℝ)^θ⌋₊
      let R := repetitions (β*x) K.s n
      let B := buckets x J k
      (K.testCount J R B:ℝ) ≤ β'*k*Real.log n ∧
      ∃ (g : Fin n → Fin (J*K.s)) (a : Fin n → Fin (R*K.s) → Fin B),
        1-ε ≤ originalDecoderSuccess p (K.design g a) k
          (fun U b => if U = K.decoder g a b then 1 else 0) := by
  obtain ⟨J,hJ,hbnd⟩ := choose_bands hb hb' hx
  obtain ⟨ρ,hρ,he⟩ := logarithmic_expansion (β*x/2) K.η (by positivity) K.hη
  let r := (x+K.z)/x
  have hr : 1 < r := (one_lt_div hx).mpr (lt_add_of_pos_right _ K.hz.1)
  obtain ⟨t,ht,ht'⟩ := compartment_tilt hr
  let q := (t*r-(Real.exp t-1))/(J*K.s:ℕ)
  have hq : 0 < q := div_pos (sub_pos.mpr ht') (by exact_mod_cast Nat.mul_pos hJ K.hs)
  let D (n : ℕ) := repetitions (β*x) K.s n * K.s
  have hD : ∀ᶠ n : ℕ in atTop, β*x*Real.log n ≤ (D n:ℝ) :=
    Eventually.of_forall (repetitions_lower K.hs _)
  have hlim := (K.envelope_limit hθ (mul_pos hb hx) (x*J/ρ) hD).add
    (group_limit hθ.1 hq (J*K.s))
  rw [add_zero] at hlim
  refine ⟨J,hJ,?_⟩
  intro ε hε
  filter_upwards [hlim.eventually_lt_const hε, sparse_floor hθ.1,
    test_budget hθ.1 (mul_pos hb hx) hx hJ K.hs hbnd,
    repetitions_eventual K.hs (mul_pos hb hx) K.hη] with n hn hsk hT hd
  intro k R B
  have hk : 0 < k := by exact_mod_cast hsk.1
  let m := ⌊((x+K.z)/K.s)*(B-1:ℝ)⌋₊
  let b := ⌊(B:ℝ)*ρ⌋₊
  obtain ⟨hB,hm,hl,hb₁,hb₂⟩ := bucket_budget hx K.hz.1 hρ.1 hJ hk K.hs
  letI : NeZero B := ⟨(zero_lt_one.trans hB).ne'⟩
  have hex (g : Fin n → Fin (J*K.s)) :=
    he (chain_groups (B := B) (R := R) g).aligned univ b hb₁ hd.1 hd.2
  obtain ⟨g,a,ha⟩ := K.select hp hx (floorSparsity_le hθ n) hJ hB ht hm hl hex
  refine ⟨hT,g,a,le_trans ?_ ha⟩
  have hh := K.risk_le (D := D n) (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) θ))
    hsk.2 hb₂
  change K.envelope (x*J/ρ) (D n) n + ((J*K.s:ℕ):ℝ)*Real.exp (-(k:ℝ)*q) < ε at hn
  change 1-ε ≤ 1-K.risk (D n) n k b-((J*K.s:ℕ):ℝ)*Real.exp (-(k:ℝ)*q)
  change K.risk (D n) n k b ≤ K.envelope (x*J/ρ) (D n) n at hh
  linarith only [hn,hh]

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex.ChainConfig

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex.ChainConfig in
run_cmd do
  let axs ← collectAxioms ``eligible
  let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
  unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
