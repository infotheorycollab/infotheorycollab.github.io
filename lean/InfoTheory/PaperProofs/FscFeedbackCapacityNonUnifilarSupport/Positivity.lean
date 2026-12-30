import InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilarSupport.Exog

/-!
# Strict positivity of the renewal channels and of the three-state family
-/

namespace InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilar

/-- Positive letter matrices, reset law and mark law give a strictly positive channel. -/
theorem RData.chan_pos {J Mk S : Type} [Fintype J] [Nonempty J] [Fintype Mk] [Fintype S]
    [DecidableEq S] (R : RData J Mk S) (hT : ∀ j s s', 0 < R.T j s s') (hρ : ∀ s, 0 < R.ρ s)
    (hκ : ∀ s μ, 0 < R.κ s μ) (s : S) (x : XA) (y : YA J Mk) (s' : S) : 0 < R.chan.W s x y s' := by
  change 0 < R.kern s x y s'
  unfold RData.kern
  rcases y with j | ⟨μ, d⟩
  · have h1 := hT j s s'
    have h2 := cardJ_pos (J := J)
    positivity
  · have h1 := hκ s μ
    have h2 := hρ s'
    have h3 : (0 : ℝ) < if R.win x.1 μ then N4 (d - x.2) else 1 / 4 := by
      split_ifs; exacts [N4_pos _, by norm_num]
    positivity

/-- Every kernel entry of `W_exog(t)`, `t ∈ (0, 2)`, is positive. -/
theorem Wexog_pos (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 2) (s : Fin 3) (x : XA) (y : YA Bool Bool)
    (s' : Fin 3) : 0 < (Wexog t ht).W s x y s' := by
  refine (exData t ht).chan_pos (fun j s s' => ?_) (fun s => ?_) (fun s μ => ?_) s x y s'
  · change 0 < Tex j s s'
    cases j <;> fin_cases s <;> fin_cases s' <;> norm_num [Tex, TT, vv, zz]
  · change 0 < rhoT t s
    obtain ⟨h0, h2⟩ := ht
    fin_cases s <;> simp [rhoT, vv, zz] <;> linarith
  · change 0 < kap s μ
    cases μ <;> fin_cases s <;> norm_num [kap]

end InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilar
