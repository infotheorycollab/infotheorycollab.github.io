import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.Model

namespace InfoTheory.PaperProofs.Dmbc
noncomputable section
variable {I X Z Y : Type} {Xp Zp Yp M : I → Type} {n : ℕ}
  (φ : X → Z ≃ Y) (ψ : ∀ i, Xp i → Zp i ≃ Yp i)
  {e : Enc M (Bundle Z Zp) (Bundle X Xp) n} {fb : Bool}

/-- On paths of the model, the past outputs determine the entire past noise
when the joint message is known. No law or support restriction is needed. -/
theorem recover_past (he : Causal fb e) (m : Msg M) (z w : Fin n → Bundle Z Zp)
    (t : Fin n) (h : ∀ j < t, output φ ψ e m z j = output φ ψ e m w j) :
    ∀ j < t, z j = w j := by
  intro j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    intro hj
    have hx := he m z w j (fun i _ hi ↦ ih i hi (hi.trans hj))
    have hy := h j hj
    unfold output at hy
    rw [hx] at hy
    exact (symbol φ ψ (e m w j)).injective hy

/-- A causal path law gives a genuine encoder on strictly past outputs.
Unreachable histories may use any input. -/
theorem implement [Nonempty (Bundle X Xp)] (he : Causal true e) :
    ∃ g : Msg M → ∀ t : Fin n, (Fin t.val → Bundle Y Yp) → Bundle X Xp,
      ∀ m z t, g m t (fun i ↦ output φ ψ e m z ⟨i.val,i.isLt.trans t.isLt⟩) = e m z t := by
  classical
  let past (m : Msg M) (t : Fin n) (z : Fin n → Bundle Z Zp) :=
    fun i : Fin t.val ↦ output φ ψ e m z ⟨i.val,i.isLt.trans t.isLt⟩
  have fac (m : Msg M) (t : Fin n) :
      Function.FactorsThrough (fun z ↦ e m z t) (past m t) := by
    intro z w h
    apply he
    intro j _ hj
    exact recover_past φ ψ he m z w t (fun i hi ↦ congrFun h ⟨i.val,hi⟩) j hj
  exact ⟨fun m t ↦ Function.extend (past m t) (fun z ↦ e m z t) (fun _ ↦ Classical.arbitrary _),
    fun m z t ↦ (fac m t).extend_apply _ z⟩

/-- Conversely, any encoding using the past output history is causal
in the path model. This implication needs no distributional assumptions. -/
theorem history_causal
    (g : Msg M → ∀ t : Fin n, (Fin t.val → Bundle Y Yp) → Bundle X Xp)
    (hg : ∀ m z t, g m t (fun i ↦ output φ ψ e m z ⟨i.val,i.isLt.trans t.isLt⟩) = e m z t) :
    Causal true e := by
  intro m z w t
  induction t using WellFoundedLT.induction with
  | ind t ih =>
    intro h
    rw [← hg m z t,← hg m w t]
    apply congrArg
    funext i
    let j : Fin n := ⟨i.val,i.isLt.trans t.isLt⟩
    have hj : j < t := i.isLt
    change output φ ψ e m z j = output φ ψ e m w j
    unfold output
    rw [ih j hj (fun k _ hk ↦ h k rfl (hk.trans hj)),h j rfl hj]

theorem noFeedback [Nonempty (Bundle Z Zp)] (he : Causal false e) :
    ∃ g : Msg M → Fin n → Bundle X Xp, ∀ m z, e m z = g m := by
  classical
  exact ⟨fun m ↦ e m (fun _ ↦ Classical.arbitrary _),
    fun m z ↦ funext fun t ↦ he m z _ t (by simp)⟩

end
end InfoTheory.PaperProofs.Dmbc
