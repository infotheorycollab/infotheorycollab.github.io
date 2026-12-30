import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Code
import InfoTheory.Known.Entropy

/-!
# Information quantities of random variables on a finite sample space

For a law `p` on a finite set `Ω` and maps `f, g, h` out of `Ω`, `Hf p f` is the entropy (nats) of
`f`, `MIf p f g` the mutual information and `CMIf p f g h` the conditional mutual information
`I(f; g | h)`.  We prove relabeling invariance, invariance under measure-preserving bijections,
nonnegativity, and the Shannon inequality used for equal rates in Proposition 1.
-/

namespace InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate

open Real Finset InfoTheory InfoTheory.Bridge

section
variable {Ω : Type} [Fintype Ω]

/-- Entropy in nats of `f` under `p`. -/
noncomputable def Hf {T : Type} [Fintype T] [DecidableEq T] (p : Ω → ℝ) (f : Ω → T) : ℝ :=
  Hn (push f p)

/-- Mutual information in nats. -/
noncomputable def MIf {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (p : Ω → ℝ) (f : Ω → A) (g : Ω → B) : ℝ :=
  Hf p f + Hf p g - Hf p (fun ω => (f ω, g ω))

/-- Conditional mutual information `I(f; g | h)` in nats. -/
noncomputable def CMIf {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] (p : Ω → ℝ) (f : Ω → A) (g : Ω → B) (h : Ω → C) : ℝ :=
  Hf p (fun ω => (f ω, h ω)) + Hf p (fun ω => (g ω, h ω)) - Hf p (fun ω => (f ω, g ω, h ω))
    - Hf p h

lemma Hf_relabel {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (p : Ω → ℝ) (f : Ω → A) (g : Ω → B) (e : A → B) (he : Function.Injective e)
    (hg : ∀ ω, g ω = e (f ω)) : Hf p g = Hf p f := by
  unfold Hf Hn
  symm
  refine Fintype.sum_of_injective e he _ _ ?_ ?_
  · intro b hb
    have : push g p b = 0 := by
      unfold push
      refine Finset.sum_eq_zero fun ω _ => ?_
      rw [if_neg]
      intro h; exact hb ⟨f ω, by rw [← hg, h]⟩
    rw [this, Real.negMulLog_zero]
  · intro a
    congr 1
    unfold push
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [hg, he.eq_iff]

lemma Hf_symm {T : Type} [Fintype T] [DecidableEq T] (p : Ω → ℝ) (σ : Ω ≃ Ω)
    (hσ : ∀ ω, p (σ ω) = p ω) (f : Ω → T) : Hf p (fun ω => f (σ ω)) = Hf p f := by
  unfold Hf
  congr 1
  funext t
  unfold push
  rw [← Equiv.sum_comp σ (fun ω => if f ω = t then p ω else 0)]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [hσ]

lemma Hf_congr {T : Type} [Fintype T] [DecidableEq T] (p : Ω → ℝ) (f g : Ω → T)
    (h : ∀ ω, f ω = g ω) : Hf p f = Hf p g := by
  have : f = g := funext h
  rw [this]

end

section Bridge
variable {S : Type} [Fintype S]

lemma Hn_eq_shannon (P : ProbDist S) : Hn P.pmf = Real.log 2 * shannonEntropy P := by
  unfold Hn shannonEntropy
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [InfoTheory.Known.negPLogP_eq_negMulLog (P.nonneg s)]
  have : Real.log 2 ≠ 0 := by positivity
  field_simp

end Bridge

section
variable {Ω : Type} [Fintype Ω]

lemma CMIf_nonneg {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] (p : Ω → ℝ) (hp : IsLaw p) (f : Ω → A) (g : Ω → B)
    (h : Ω → C) : 0 ≤ CMIf p f g h := by
  set F : Ω → A × B × C := fun ω => (f ω, g ω, h ω) with hF
  set P := toPD (push F p) (push_isLaw F p hp) with hP
  have h0 := condMutualInfo_nonneg P
  unfold condMutualInfo at h0
  simp only at h0
  have e : ∀ {T : Type} [Fintype T] [DecidableEq T] (G : A × B × C → T),
      shannonEntropy (P.map G) = Hn (push (G ∘ F) p) / Real.log 2 := by
    intro T _ _ G
    have h1 := Hn_eq_shannon (P.map G)
    rw [← push_eq_map] at h1
    simp only [hP, toPD] at h1 ⊢
    rw [push_push] at h1
    have : Real.log 2 ≠ 0 := by positivity
    rw [eq_div_iff this, h1]; ring
  have eP : shannonEntropy P = Hn (push F p) / Real.log 2 := by
    have h1 := Hn_eq_shannon P
    simp only [hP, toPD] at h1 ⊢
    have : Real.log 2 ≠ 0 := by positivity
    rw [eq_div_iff this, h1]; ring
  rw [e, e, e, eP] at h0
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2 : 0 ≤ Hn (push ((fun t => (t.1, t.2.2)) ∘ F) p) + Hn (push ((fun t => (t.2.1, t.2.2)) ∘ F) p)
      - Hn (push F p) - Hn (push ((fun t => t.2.2) ∘ F) p) := by
    have : (Hn (push ((fun t => (t.1, t.2.2)) ∘ F) p) + Hn (push ((fun t => (t.2.1, t.2.2)) ∘ F) p)
      - Hn (push F p) - Hn (push ((fun t => t.2.2) ∘ F) p)) / Real.log 2 ≥ 0 := by
      rw [sub_div, sub_div, add_div]; linarith
    exact (div_nonneg_iff.mp this).elim (fun h => h.1) (fun h => absurd h.2 (not_le.mpr hl))
  unfold CMIf Hf
  exact h2

lemma MIf_nonneg {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (p : Ω → ℝ) (hp : IsLaw p) (f : Ω → A) (g : Ω → B) : 0 ≤ MIf p f g := by
  have h := MI_nonneg (push (fun ω => (f ω, g ω)) p) (push_isLaw _ p hp)
  unfold MI at h
  rw [mA_eq_push, mB_eq_push, push_push, push_push] at h
  unfold MIf Hf
  exact h

/-- The Shannon inequality behind equal rates: `I(X; W Y₁) + I(X; W Y₂) ≤ 2 I(X; W) +
I(X; Y₀ Y₁ Y₂ | W) + I(Y₁; Y₂ | W)`. -/
theorem shannon_equal_rates {V : Type} [Fintype V] [DecidableEq V] (p : Ω → ℝ) (hp : IsLaw p)
    (X Y0 Y1 Y2 : Ω → Bool) (W : Ω → V) :
    MIf p X (fun ω => (W ω, Y1 ω)) + MIf p X (fun ω => (W ω, Y2 ω))
      ≤ 2 * MIf p X W + CMIf p X (fun ω => (Y0 ω, Y1 ω, Y2 ω)) W + CMIf p Y1 Y2 W := by
  have c1 := CMIf_nonneg p hp Y1 Y2 (fun ω => (X ω, W ω))
  have c2 := CMIf_nonneg p hp X Y0 (fun ω => (W ω, Y1 ω, Y2 ω))
  unfold CMIf at c1 c2 ⊢
  unfold MIf
  have r1 : Hf p (fun ω => (Y1 ω, (X ω, W ω))) = Hf p (fun ω => (X ω, (W ω, Y1 ω))) :=
    Hf_relabel p _ _ (fun t => (t.2.2, (t.1, t.2.1)))
      (Function.LeftInverse.injective (g := fun t => (t.2.1, (t.2.2, t.1))) fun _ => rfl)
      fun _ => rfl
  have r2 : Hf p (fun ω => (Y2 ω, (X ω, W ω))) = Hf p (fun ω => (X ω, (W ω, Y2 ω))) :=
    Hf_relabel p _ _ (fun t => (t.2.2, (t.1, t.2.1)))
      (Function.LeftInverse.injective (g := fun t => (t.2.1, (t.2.2, t.1))) fun _ => rfl)
      fun _ => rfl
  have r3 : Hf p (fun ω => (Y1 ω, Y2 ω, (X ω, W ω)))
      = Hf p (fun ω => (X ω, (W ω, Y1 ω, Y2 ω))) :=
    Hf_relabel p _ _ (fun t => (t.2.2.1, t.2.2.2, (t.1, t.2.1)))
      (Function.LeftInverse.injective (g := fun t => (t.2.2.1, (t.2.2.2, t.1, t.2.1)))
        fun _ => rfl) fun _ => rfl
  have r4 : Hf p (fun ω => (Y0 ω, (W ω, Y1 ω, Y2 ω)))
      = Hf p (fun ω => ((Y0 ω, Y1 ω, Y2 ω), W ω)) :=
    Hf_relabel p _ _ (fun t => (t.1.1, (t.2, t.1.2.1, t.1.2.2)))
      (Function.LeftInverse.injective (g := fun t => ((t.1, t.2.2.1, t.2.2.2), t.2.1))
        fun _ => rfl) fun _ => rfl
  have r5 : Hf p (fun ω => (X ω, Y0 ω, (W ω, Y1 ω, Y2 ω)))
      = Hf p (fun ω => (X ω, (Y0 ω, Y1 ω, Y2 ω), W ω)) :=
    Hf_relabel p _ _ (fun t => (t.1, t.2.1.1, (t.2.2, t.2.1.2.1, t.2.1.2.2)))
      (Function.LeftInverse.injective (g := fun t => (t.1, (t.2.1, t.2.2.2.1, t.2.2.2.2), t.2.2.1))
        fun _ => rfl) fun _ => rfl
  have r6 : Hf p (fun ω => (W ω, Y1 ω, Y2 ω)) = Hf p (fun ω => (Y1 ω, Y2 ω, W ω)) :=
    Hf_relabel p _ _ (fun t => (t.2.2, t.1, t.2.1))
      (Function.LeftInverse.injective (g := fun t => (t.2.1, t.2.2, t.1)) fun _ => rfl)
      fun _ => rfl
  have r7 : Hf p (fun ω => (Y1 ω, W ω)) = Hf p (fun ω => (W ω, Y1 ω)) :=
    Hf_relabel p _ _ (fun t => (t.2, t.1))
      (Function.LeftInverse.injective (g := fun t => (t.2, t.1)) fun _ => rfl) fun _ => rfl
  have r8 : Hf p (fun ω => (Y2 ω, W ω)) = Hf p (fun ω => (W ω, Y2 ω)) :=
    Hf_relabel p _ _ (fun t => (t.2, t.1))
      (Function.LeftInverse.injective (g := fun t => (t.2, t.1)) fun _ => rfl) fun _ => rfl
  rw [r1, r2, r3] at c1
  rw [r4, r5, r6] at c2
  rw [r7, r8]
  linarith

end

end InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate
