import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.ComputePipeDecode

/-! Finite block assembly with arbitrary message embeddings. The dependence
of the common message on earlier noise is allowed by the channel-code interface. -/
namespace InfoTheory.PaperProofs.Dmbc.Direct
open Finset Bridge Function
open scoped Classical
noncomputable section

variable {I X Y Z D : Type} {M S P Xp Yp Zp : I → Type}
    [Fintype I] [Fintype Z] [∀ i, Fintype (Zp i)]
    [∀ i, Fintype (M i)] [∀ i, Nonempty (M i)] [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
    [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)] [Fintype D] [Nonempty D]
    [Nonempty X] [∀ i, Nonempty (Xp i)] {n L N : ℕ} {Rc δ : ℝ} {Rp : I → ℝ} {fb : Bool}

theorem assemble (μ : ProbDist (Bundle Z Zp)) (φ : X → Z ≃ Y)
    (ψ : ∀ i, Xp i → Zp i ≃ Yp i) (J : (Fin n → Bundle Z Zp) → D)
    (hj : fb = false → ∀ x y, J x = J y)
    (hc : Pipe μ φ Prod.fst (fun _ : Fin n → Bundle Z Zp => ()) Rc δ)
    (hp : ∀ i, Pipe μ (ψ i) (fun z => z.2 i)
      (fun z : Fin n → Bundle Z Zp => ((fun t => (z t).1), J z)) (Rp i) δ)
    (hN : (L+1)*n ≤ N) (emb : ∀ i, M i ↪ (Fin L → S i × P i))
    (hC : ((Fintype.card D * ∏ i, Fintype.card (S i) : ℕ) : ℝ) ≤ 2 ^ ((n:ℝ)*Rc))
    (hP : ∀ i, (Fintype.card (P i) : ℝ) ≤ 2 ^ ((n:ℝ)*Rp i)) (_hδ : 0 ≤ δ) :
    ∃ (e : Enc M (Bundle Z Zp) (Bundle X Xp) N) (d : Dec M Y Yp N),
      Causal fb e ∧ error φ ψ μ e d ≤ ((L:ℝ)+1)*(Fintype.card I+1)*δ := by
  let Q : ProbDist (Trial M Zp Z N) := experiment μ N
  have hq (b : Fin (L+1)) :
      HasLaw Q (fun a => takeBlock hN a.2 b) (iidDist μ n) := by
    apply experiment_law
    intro s t h
    exact congrArg Prod.snd (slots_inj hN (a₁ := (b,s)) (a₂ := (b,t)) h)
  have hC' : (Fintype.card (D × Msg S) : ℝ) ≤ (2:ℝ) ^ ((n:ℝ)*Rc) := by
    simpa [Msg,Fintype.card_pi] using hC
  choose ec dc hdc using fun b => hc Q _ (fun a => shared hN J emb a.1 a.2 b) (hq b) hC'
  choose ep dp hdp using fun b i => hp i Q _ (fun a => localMsg emb a.1 b i) (hq b) (hP i)
  let e := assembleEnc hN J emb ec ep
  let d := assembleDec φ hN emb ec dc dp
  refine ⟨e,d,enc_causal hN J emb ec ep hj,?_⟩
  let C := okC φ hN J emb ec dc
  let V := okP ψ hN J emb ep dp
  have u := avg_fail Q C δ (fun b => hdc b)
  have v := avg_fail Q (fun b a => ∀ i, V b i a) (Fintype.card I * δ)
    (fun b => avg_fail Q (V b) δ (fun i => hdp b i))
  rw [experiment_error]
  have hflag (a : Trial M Zp Z N) : flag (¬success φ ψ e d a.1 a.2) ≤
      flag (¬ ∀ b, C b a) + flag (¬ ∀ b i, V b i a) := by
    by_cases h1 : ∀ b, C b a
    · by_cases h2 : ∀ b i, V b i a
      · have he : success φ ψ e d a.1 a.2 := decode_ok φ ψ hN J emb ec dc ep dp a h1 h2
        simp [flag,he,h1,h2]
      simp only [flag,if_pos (show ¬ ∀ b i, V b i a from h2)]
      split_ifs <;> norm_num
    simp only [flag,if_pos (show ¬ ∀ b, C b a from h1)]
    split_ifs <;> norm_num
  refine (avg_le Q hflag).trans ?_
  rw [avg_add]
  simp only [Fintype.card_fin,Nat.cast_add,Nat.cast_one] at u v
  linarith

end

run_cmd do
  for result in #[``assemble] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.Dmbc.Direct

