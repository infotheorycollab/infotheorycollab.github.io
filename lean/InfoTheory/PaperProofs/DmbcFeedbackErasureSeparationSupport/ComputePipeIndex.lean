import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.ComputePipeLaw

/-! Consecutive data blocks followed by a flush block and arbitrary padding. -/
namespace InfoTheory.PaperProofs.Dmbc.Direct
open Finset Bridge Function
open scoped Classical
noncomputable section
variable {I X Y Z D : Type} {M S P Xp Yp Zp : I → Type} {n L N : ℕ}
    (hN : (L+1)*n ≤ N)

def slot (b : Fin (L+1)) (t : Fin n) : Fin N :=
  ⟨b.val*n + t.val, by
    have h := Nat.mul_le_mul_right n (show b.val+1 ≤ L+1 from b.isLt)
    rw [Nat.add_mul,one_mul] at h
    omega⟩

theorem slot_before {b c : Fin (L+1)} (h : b < c) (s t : Fin n) :
    slot hN b s < slot hN c t := by
  have hu := Nat.mul_le_mul_right n (show b.val+1 ≤ c.val from h)
  rw [Nat.add_mul,one_mul] at hu
  change b.val*n + s.val < c.val*n + t.val
  omega

theorem slots_inj : Injective (fun p : Fin (L+1) × Fin n => slot hN p.1 p.2) := by
  rintro ⟨b,s⟩ ⟨c,t⟩ (e : slot hN b s = slot hN c t)
  rcases lt_trichotomy b c with h|h|h
  · exact False.elim ((slot_before hN h s t).ne e)
  · subst c
    have hu := congrArg Fin.val e
    exact Prod.ext rfl (Fin.ext (Nat.add_left_cancel hu))
  exact False.elim ((slot_before hN h t s).ne e.symm)

def takeBlock {A : Type} (z : Fin N → A) (b : Fin (L+1)) : Fin n → A := z ∘ slot hN b

variable [Nonempty D] [∀ i, Nonempty (S i)] [∀ i, Nonempty (P i)]
  (J : (Fin n → Bundle Z Zp) → D) (emb : ∀ i, M i ↪ (Fin L → S i × P i))

def desc (z : Fin N → Bundle Z Zp) : Fin (L+1) → D :=
  Fin.cases (Classical.arbitrary D) fun b => J (takeBlock hN z b.castSucc)

def part (i : I) (m : M i) : Fin (L+1) → S i × P i :=
  Fin.lastCases (Classical.arbitrary _) (emb i m)

def shared (m : Msg M) (z : Fin N → Bundle Z Zp) (b : Fin (L+1)) : D × Msg S :=
  (desc hN J z b, fun i => (part emb i (m i) b).1)

def localMsg (m : Msg M) (b : Fin (L+1)) (i : I) := (part emb i (m i) b).2

variable [Nonempty X] [∀ i, Nonempty (Xp i)]
    (ec : Fin (L+1) → D × Msg S → Fin n → X)
    (ep : ∀ b : Fin (L+1), ∀ i, P i → Fin n → Xp i)

def assembleEnc : Enc M (Bundle Z Zp) (Bundle X Xp) N := fun m z =>
  extend (fun p : Fin (L+1) × Fin n => slot hN p.1 p.2)
    (fun p => (ec p.1 (shared hN J emb m z p.1) p.2,
      fun i => ep p.1 i (localMsg emb m p.1 i) p.2)) (fun _ => Classical.arbitrary _)

theorem enc_slot (m : Msg M) (z : Fin N → Bundle Z Zp) (b : Fin (L+1)) (t : Fin n) :
    assembleEnc hN J emb ec ep m z (slot hN b t) =
    (ec b (shared hN J emb m z b) t, fun i => ep b i (localMsg emb m b i) t) :=
  (slots_inj hN).extend_apply _ _ (b,t)

theorem enc_causal {fb : Bool} (hj : fb = false → ∀ x y, J x = J y) :
    Causal fb (assembleEnc hN J emb ec ep) := by
  intro m z w t h
  by_cases hs : ∃ p : Fin (L+1) × Fin n, slot hN p.1 p.2 = t
  · obtain ⟨⟨b,s⟩,rfl⟩ := hs
    have he : desc hN J z b = desc hN J w b := by
      cases b using Fin.cases with
      | zero => rfl
      | succ j =>
        simp only [desc, Fin.cases_succ]
        cases hf : fb with
        | false => exact hj hf _ _
        | true =>
          apply congrArg J
          funext u
          exact h _ hf (slot_before hN (show j.castSucc < j.succ by simp) u s)
    simp only [enc_slot,shared,he]
  unfold assembleEnc
  rw [extend_apply' _ _ _ hs,extend_apply' _ _ _ hs]

end

run_cmd do
  for result in #[``enc_slot, ``enc_causal] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.Dmbc.Direct

