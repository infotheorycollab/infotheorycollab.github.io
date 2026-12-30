import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.Levels

/-! Output charge of the converse: `H(F_j | d, L) ≤ [H(O | d, L) - H(O | b, L)]` whenever the
mask `b` reveals `(X_j, Y_j)` and contains `d` (`O = F^k`). -/

namespace InfoTheory.PaperProofs.CommunicationDirectProductDuality

open InfoTheory InfoTheory.Bridge

noncomputable section

variable {Ω : Type} [Fintype Ω] {𝒳 𝒴 : Type} [Fintype 𝒳] [Fintype 𝒴] {k : ℕ} {τ : Type}
  [Fintype τ]

lemma out_bound (P : ProbDist Ω) (Z : Fin k → Ω → 𝒳 × 𝒴) (f : 𝒳 → 𝒴 → Bool) (L : Ω → τ)
    (j : Fin k) (d b : Mask k) (hbd : b.inf d = d) (hbj1 : b.1 j = true) (hbj2 : b.2 j = true) :
    ent P (fun ω => (mtup Z d ω, (f (Z j ω).1 (Z j ω).2, L ω))) - ent P (fun ω => (mtup Z d ω, L ω))
      ≤ (ent P (fun ω => (mtup Z d ω, ((fun i => f (Z i ω).1 (Z i ω).2), L ω)))
          - ent P (fun ω => (mtup Z d ω, L ω)))
        - (ent P (fun ω => (mtup Z b ω, ((fun i => f (Z i ω).1 (Z i ω).2), L ω)))
          - ent P (fun ω => (mtup Z b ω, L ω))) := by
  set O : Ω → Fin k → Bool := fun ω i => f (Z i ω).1 (Z i ω).2 with hO
  have hsub := ent_submod P O (mtup Z b) (fun ω => (f (Z j ω).1 (Z j ω).2, mtup Z d ω, L ω))
  have hres : ∀ ω, restrictT d (mtup Z b ω) = mtup Z d ω := fun ω => by
    rw [restrict_mtup, hbd]
  have hFb : ∀ ω, f (Z j ω).1 (Z j ω).2 =
      (fun p : Fin k → Option 𝒳 × Option 𝒴 =>
        match p j with
        | (some x, some y) => f x y
        | _ => false) (mtup Z b ω) := fun ω => by
    simp [mtup, maskCoord, hbj1, hbj2]
  have e1 : ent P (fun ω => (O ω, mtup Z b ω, f (Z j ω).1 (Z j ω).2, mtup Z d ω, L ω)) =
      ent P (fun ω => (mtup Z b ω, (O ω, L ω))) :=
    ent_congr P _ _ (fun q => (q.2.1, q.1, q.2.1 j, restrictT d q.1, q.2.2))
      (fun q => (q.2.1, (q.1, q.2.2.2.2)))
      (fun ω => by simp only [hres, hO]) (fun _ => rfl)
  have e2 : ent P (fun ω => (f (Z j ω).1 (Z j ω).2, mtup Z d ω, L ω)) =
      ent P (fun ω => (mtup Z d ω, (f (Z j ω).1 (Z j ω).2, L ω))) :=
    ent_congr P _ _ (fun q => (q.2.1, q.1, q.2.2)) (fun q => (q.2.1, q.1, q.2.2))
      (fun _ => rfl) (fun _ => rfl)
  have e3 : ent P (fun ω => (O ω, f (Z j ω).1 (Z j ω).2, mtup Z d ω, L ω)) =
      ent P (fun ω => (mtup Z d ω, (O ω, L ω))) :=
    ent_congr P _ _ (fun q => (q.2.1, q.2.1 j, q.1, q.2.2)) (fun q => (q.2.2.1, (q.1, q.2.2.2)))
      (fun ω => by simp only [hO]) (fun _ => rfl)
  have e4 : ent P (fun ω => (mtup Z b ω, f (Z j ω).1 (Z j ω).2, mtup Z d ω, L ω)) =
      ent P (fun ω => (mtup Z b ω, L ω)) :=
    ent_congr P _ _
      (fun q => (q.1, (fun p : Fin k → Option 𝒳 × Option 𝒴 =>
        match p j with
        | (some x, some y) => f x y
        | _ => false) q.1, restrictT d q.1, q.2))
      (fun q => (q.1, q.2.2.2))
      (fun ω => by rw [← hFb ω, hres ω]) (fun _ => rfl)
  rw [e1, e2, e3, e4] at hsub
  linarith

end

end InfoTheory.PaperProofs.CommunicationDirectProductDuality
