import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.KernelMixedDensityBounds

/-! Pure prefix fractions and the exact partition of a kernel tree level. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

def kernelPurePrefix {l s m : ℕ} (p : KernelWord l m → Prop) (h : s ≤ m) (w : KernelWord l s) : Prop :=
  ∀ v, kernelInitialWord h w v → p v

noncomputable def kernelPureFraction {l s m : ℕ} (p : KernelWord l m → Prop) (h : s ≤ m) : ℝ :=
  kernelWordFraction (kernelPurePrefix p h)

theorem kernelPurePrefix_iff_suffix {l s t : ℕ} (p : KernelWord l (s + t) → Prop) (w : KernelWord l s) :
    kernelPurePrefix p (Nat.le_add_right s t) w ↔ ∀ v, p (kernelJoinWords l s t (w, v)) := by
  constructor
  · intro h v
    apply h
    intro i
    change Fin.append w v (Fin.castAdd t i) = w i
    exact Fin.append_left _ _ _
  · intro h u hu
    obtain ⟨⟨w', v⟩, rfl⟩ := (kernelJoinWords l s t).surjective u
    have he : w' = w := by
      funext i
      have hi := hu i
      change Fin.append w' v (Fin.castAdd t i) = w i at hi
      rwa [Fin.append_left] at hi
    simpa only [he] using h v

private theorem kernelInitialWord_has_completion {l s m : ℕ} (hl : 0 < l) (h : s ≤ m) (w : KernelWord l s) :
    ∃ v, kernelInitialWord h w v := by
  have he : s + (m - s) = m := by omega
  have hAux {t : ℕ} (ht : s + t = m) : ∃ v, kernelInitialWord h w v := by
    subst m
    let v : KernelWord l t := fun _ => ⟨0, hl⟩
    refine ⟨kernelJoinWords l s t (w, v), fun i => ?_⟩
    change Fin.append w v (Fin.castAdd t i) = _
    exact Fin.append_left _ _ _
  exact hAux he

theorem kernelPureMixed_partition {l s m : ℕ} (hl : 0 < l) (p : KernelWord l m → Prop) (hs : s ≤ m) :
    kernelPureFraction p hs + kernelPureFraction (fun v => ¬p v) hs + kernelMixedDensity p s = 1 := by
  classical
  have hL : (0 : ℝ) < l := by exact_mod_cast hl
  let Good := kernelPurePrefix p hs
  let Bad := kernelPurePrefix (fun v => ¬p v) hs
  let Mixed := kernelMixedPrefix p hs
  have hPoint (w : KernelWord l s) :
      (if Good w then (1 : ℝ) else 0) + (if Bad w then 1 else 0) + (if Mixed w then 1 else 0) = 1 := by
    obtain ⟨v, hv⟩ := kernelInitialWord_has_completion hl hs w
    by_cases hG : Good w
    · have hB : ¬Bad w := fun h => h v hv (hG v hv)
      have hM : ¬Mixed w := fun h => by
        obtain ⟨u, hu, hp⟩ := h.2
        exact hp (hG u hu)
      simp [hG, hB, hM]
    · by_cases hB : Bad w
      · have hM : ¬Mixed w := fun h => by
          obtain ⟨u, hu, hp⟩ := h.1
          exact hB u hu hp
        simp [hG, hB, hM]
      · have hM : Mixed w := by
          dsimp [Good, Bad, kernelPurePrefix] at hG hB
          push Not at hG hB
          exact ⟨hB, hG⟩
        simp [hG, hB, hM]
  have hDensity : kernelMixedDensity p s = kernelWordFraction Mixed := by
    rw [kernelMixedDensity, kernelMixedCount_eq_filter p hs]
    rfl
  rw [hDensity]
  change kernelWordFraction Good + kernelWordFraction Bad + kernelWordFraction Mixed = _
  rw [kernelWordFraction_indicator, kernelWordFraction_indicator, kernelWordFraction_indicator,
    ← add_div, ← add_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  simp only [hPoint, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, mul_one]
  exact div_self (pow_ne_zero s hL.ne')

theorem kernelPureFraction_monotone {l s j m : ℕ} (hl : 0 < l) (p : KernelWord l m → Prop)
    (hsj : s ≤ j) (hjm : j ≤ m) :
    kernelPureFraction p (hsj.trans hjm) ≤ kernelPureFraction p hjm := by
  let t := j - s
  have h : s + t = j := by dsimp [t]; omega
  have hAux {j' : ℕ} (he : s + t = j') (h₁ : s ≤ j') (h₂ : j' ≤ m) :
      kernelPureFraction p (h₁.trans h₂) ≤ kernelPureFraction p h₂ := by
    subst j'
    unfold kernelPureFraction
    rw [← kernelWordFraction_cylinder (t := t) hl]
    apply kernelWordFraction_mono
    intro w hw
    obtain ⟨⟨u, v⟩, rfl⟩ := (kernelJoinWords l s t).surjective w
    simp only [Equiv.symm_apply_apply] at hw
    intro x hx
    exact hw x (kernelInitialWord_initial_segment h₂ u v x hx)
  exact hAux h hsj hjm

theorem kernelPureFraction_terminal {l m : ℕ} (p : KernelWord l m → Prop) :
    kernelPureFraction p (le_refl m) = kernelWordFraction p := by
  unfold kernelPureFraction
  congr 1
  funext w
  apply propext
  constructor
  · intro h
    exact h w fun i => rfl
  · intro h v hv
    have he : v = w := funext fun i => hv i
    exact he.symm ▸ h

theorem kernelMixedDensity_terminal {l m : ℕ} (hl : 0 < l) (p : KernelWord l m → Prop) :
    kernelMixedDensity p m = 0 := by
  have h := kernelPureMixed_partition hl p (le_refl m)
  rw [kernelPureFraction_terminal, kernelPureFraction_terminal, kernelWordFraction_complement hl] at h
  linarith only [h]

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
