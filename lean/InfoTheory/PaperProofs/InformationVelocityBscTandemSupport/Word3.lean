import InfoTheory.PaperProofs.InformationVelocityBscTandemSupport.Defs

/-!
# `B = 3`: words of length three and the repetition contraction coefficients
-/

namespace InfoTheory.PaperProofs.InformationVelocityBscTandem

open Finset

theorem univ_word3 : (Finset.univ : Finset (Word 3)) =
    {![false,false,false], ![false,false,true], ![false,true,false], ![false,true,true], ![true,false,false], ![true,false,true], ![true,true,false], ![true,true,true]} := by
  decide

theorem sum_word3 (f : Word 3 → ℝ) :
    ∑ x, f x = f ![false,false,false] + f ![false,false,true] + f ![false,true,false] + f ![false,true,true] + f ![true,false,false] + f ![true,false,true] + f ![true,true,false] + f ![true,true,true] := by
  rw [univ_word3]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  ring

/-- The `χ²`-contraction coefficient `η_rep(p, r)` of the `r`-fold repetition code over
`BSC(p)`, eq. (eta-rep). -/
noncomputable def etaRep (p : ℝ) (r : ℕ) : ℝ :=
  (1 / 2) * ∑ w ∈ Finset.range (r + 1), (r.choose w : ℝ) *
    (p ^ w * (1 - p) ^ (r - w) - (1 - p) ^ w * p ^ (r - w)) ^ 2 /
      (p ^ w * (1 - p) ^ (r - w) + (1 - p) ^ w * p ^ (r - w))

/-- The weights `(β_1, β_2, β_3) = (η_rep(p,3), η_rep(p,2), η_rep(p,1))` of Theorem 3. -/
noncomputable def betaRep3 (p : ℝ) : Fin 3 → ℝ := ![etaRep p 3, etaRep p 2, etaRep p 1]

end InfoTheory.PaperProofs.InformationVelocityBscTandem
