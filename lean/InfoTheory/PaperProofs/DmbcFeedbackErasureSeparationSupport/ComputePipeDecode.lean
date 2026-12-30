import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.ComputePipeIndex

/-! Reconstruct each noise block using the decoded common word, then use
the next common word to identify its private side information. -/
namespace InfoTheory.PaperProofs.Dmbc.Direct
open Finset Bridge Function
open scoped Classical
noncomputable section
variable {I X Y Z D : Type} {M S P Xp Yp Zp : I → Type} {n L N : ℕ}
    [Nonempty D] [∀ i, Nonempty (S i)] [∀ i, Nonempty (P i)] [∀ i, Nonempty (M i)]
    [Nonempty X] [∀ i, Nonempty (Xp i)]
    (φ : X → Z ≃ Y) (ψ : ∀ i, Xp i → Zp i ≃ Yp i)
    (hN : (L+1)*n ≤ N)
    (J : (Fin n → Bundle Z Zp) → D) (emb : ∀ i, M i ↪ (Fin L → S i × P i))
    (ec : Fin (L+1) → D × Msg S → Fin n → X)
    (dc : Fin (L+1) → Unit → (Fin n → Y) → D × Msg S)
    (ep : ∀ b : Fin (L+1), ∀ i, P i → Fin n → Xp i)
    (dp : ∀ b : Fin (L+1), ∀ i, (Fin n → Z) × D → (Fin n → Yp i) → P i)

def assembleDec : Dec M Y Yp N := fun i y v =>
  let u := fun b => dc b () (takeBlock hN y b)
  invFun (emb i) fun j =>
    let w := fun t => (φ (ec j.castSucc (u j.castSucc) t)).symm (takeBlock hN y j.castSucc t)
    ((u j.castSucc).2 i,dp j.castSucc i (w,(u j.succ).1) (takeBlock hN v j.castSucc))

abbrev Trial (M Zp : I → Type) (Z : Type) (N : ℕ) := Msg M × (Fin N → Bundle Z Zp)

def okC (b : Fin (L+1)) (a : Trial M Zp Z N) :=
  dc b () (fun t => φ (ec b (shared hN J emb a.1 a.2 b) t) (a.2 (slot hN b t)).1) =
    shared hN J emb a.1 a.2 b

def okP (b : Fin (L+1)) (i : I) (a : Trial M Zp Z N) :=
  dp b i ((fun t => (a.2 (slot hN b t)).1),J (takeBlock hN a.2 b))
    (fun t => ψ i (ep b i (localMsg emb a.1 b i) t) ((a.2 (slot hN b t)).2 i)) =
    localMsg emb a.1 b i

theorem decode_ok (a : Trial M Zp Z N)
    (hc : ∀ b, okC φ hN J emb ec dc b a)
    (hp : ∀ b i, okP ψ hN J emb ep dp b i a) :
    success φ ψ (assembleEnc hN J emb ec ep) (assembleDec φ hN emb ec dc dp) a.1 a.2 := by
  let y := fun t => (output φ ψ (assembleEnc hN J emb ec ep) a.1 a.2 t).1
  have hy (b : Fin (L+1)) (t : Fin n) : takeBlock hN y b t =
      φ (ec b (shared hN J emb a.1 a.2 b) t) (a.2 (slot hN b t)).1 := by
    unfold takeBlock y output
    rw [comp_apply,enc_slot]
    rfl
  have hu (b : Fin (L+1)) : dc b () (takeBlock hN y b) = shared hN J emb a.1 a.2 b := by
    rw [funext (hy b)]
    exact hc b
  intro i
  let v := fun t => (output φ ψ (assembleEnc hN J emb ec ep) a.1 a.2 t).2 i
  have hv (b : Fin (L+1)) : takeBlock hN v b =
      fun t => ψ i (ep b i (localMsg emb a.1 b i) t) ((a.2 (slot hN b t)).2 i) := by
    funext t
    unfold takeBlock v output
    rw [comp_apply,enc_slot]
    rfl
  change assembleDec φ hN emb ec dc dp i y v = a.1 i
  unfold assembleDec
  refine Eq.trans (congrArg (invFun (emb i)) ?_) (leftInverse_invFun (emb i).injective (a.1 i))
  funext j
  dsimp only
  rw [hu,hu,hv]
  have hw : (fun t => (φ (ec j.castSucc (shared hN J emb a.1 a.2 j.castSucc) t)).symm
      (takeBlock hN y j.castSucc t)) = fun t => (a.2 (slot hN j.castSucc t)).1 := by
    funext t; rw [hy,Equiv.symm_apply_apply]
  rw [hw]
  have hj : (shared hN J emb a.1 a.2 j.succ).1 = J (takeBlock hN a.2 j.castSucc) := by
    simp only [shared,desc,Fin.cases_succ]
  rw [hj,show _ = localMsg emb a.1 j.castSucc i from hp j.castSucc i]
  simp [shared,localMsg,part]

end

run_cmd do
  for result in #[``decode_ok] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.Dmbc.Direct

