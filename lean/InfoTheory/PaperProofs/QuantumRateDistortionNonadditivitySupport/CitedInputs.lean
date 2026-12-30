import InfoTheory.PaperProofs.QuantumRateDistortionNonadditivitySupport.OneCopy

/-!
# Cited inputs

Two published facts about the operational rate–distortion function `RQ`, stated as named
propositions (never as axioms) and used as explicit hypotheses.  Each is checked on the pure
source (`α = Unit`), where `R_Q ≡ 0`.

* `DHWAchievability` — Datta, Hsieh and Wilde, "Quantum rate distortion, reverse Shannon
  theorems, and source-channel separation", IEEE Trans. Inf. Theory 59(1):615–630, 2013,
  Theorem 5 (for `0 ≤ D < 1`), achievability half: simulating any `k`-letter channel by
  Schumacher compression of its output and blocking gives
  `R_Q(ρ, D) ≤ (1/k) E_p^{(k)}(ρ^{⊗k}, D)` for every `k ≥ 1`.
* `RQConvexity` — Wilde, Datta, Hsieh and Winter, "Quantum rate-distortion coding with
  auxiliary resources", IEEE Trans. Inf. Theory 59(10):6755–6773, 2013, Remark 5:
  `R_q(D)` is convex in `D` (time-sharing).
-/

noncomputable section

namespace InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity

open Matrix Filter Topology
open scoped Matrix ComplexOrder BigOperators

/-- **Cited (DHW 2013, Thm. 5, achievability).** -/
def DHWAchievability : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (w : α → ℝ), (∀ a, 0 ≤ w a) → ∑ a, w a = 1 →
    ∀ k : ℕ, 1 ≤ k → ∀ D : ℝ, 0 ≤ D → D < 1 → RQ w D ≤ Ek w k D / k

/-- **Cited (WDHW 2013, Remark 5).** -/
def RQConvexity : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (w : α → ℝ), (∀ a, 0 ≤ w a) → ∑ a, w a = 1 →
    ConvexOn ℝ (Set.Ici 0) (RQ w)

/-! ### The pure source: `R_Q ≡ 0` -/

/-- Trivial encoder onto a one-dimensional message space. -/
def trivE (n : ℕ) : KChan (Fin n → Unit) (Fin 1) where
  n := 1
  K _ := Matrix.of fun _ _ => 1
  tp := by
    ext f g
    rw [Subsingleton.elim f g]
    simp [Matrix.mul_apply]

/-- Trivial decoder. -/
def trivD (n : ℕ) : KChan (Fin 1) (Fin n → Unit) where
  n := 1
  K _ := Matrix.of fun _ _ => 1
  tp := by
    ext a b
    rw [Subsingleton.elim a b]
    simp [Matrix.mul_apply]

theorem avgDist_triv (n : ℕ) :
    avgDist (fun _ : Unit => (1 : ℝ)) n ((trivE n).comp (trivD n)) = 0 := by
  simp [avgDist, copyFid, omega, psi, prodW, KChan.comp, trivE, trivD, Matrix.mul_apply,
    Finset.card_univ, Fintype.card_fin]
  right
  show (n : ℝ) - n * ((1 : ℕ) : ℝ) = 0
  simp

theorem achievable_pure {D : ℝ} (hD : 0 ≤ D) : Achievable (fun _ : Unit => (1 : ℝ)) 0 D := by
  refine ⟨fun _ => 1, trivE, trivD, fun n => by simp, 0, ?_, hD⟩
  simp only [avgDist_triv]
  exact tendsto_const_nhds

theorem RQ_pure {D : ℝ} (hD : 0 ≤ D) : RQ (fun _ : Unit => (1 : ℝ)) D = 0 :=
  le_antisymm (csInf_le ⟨0, fun _ hR => hR.1⟩ ⟨le_rfl, achievable_pure hD⟩)
    (Real.sInf_nonneg fun _ hR => hR.1)

/-- `DHWAchievability` holds for the pure source. -/
theorem DHWAchievability_pure (k : ℕ) (D : ℝ) (hD : 0 ≤ D) :
    RQ (fun _ : Unit => (1 : ℝ)) D ≤ Ek (fun _ : Unit => (1 : ℝ)) k D / k := by
  rw [RQ_pure hD]
  exact div_nonneg (Ek_nonneg' (fun _ => zero_le_one) (by simp)) (Nat.cast_nonneg _)

/-- `RQConvexity` holds for the pure source. -/
theorem RQConvexity_pure : ConvexOn ℝ (Set.Ici 0) (RQ fun _ : Unit => (1 : ℝ)) :=
  (convexOn_const 0 (convex_Ici 0)).congr fun _ hD => (RQ_pure hD).symm

end InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity
