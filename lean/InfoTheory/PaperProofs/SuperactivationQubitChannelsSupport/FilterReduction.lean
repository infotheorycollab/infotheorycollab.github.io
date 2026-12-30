import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.FilterStates
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.FilterBell
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.FilterInstrument

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels.Filter
open Matrix
open scoped Kronecker Matrix ComplexOrder ComplexConjugate Classical


/-- Myhr and Lütkenhaus, Phys. Rev. A 79, 062307 (2009), arXiv:0812.3667,
Lemma 5, with normalized Choi convention (67). -/
def ChoiAD : Prop :=
  ∀ {E : Type} [Fintype E] [DecidableEq E] (N : Chan Qb Qb E), N.AD ↔ K N.choi

variable {E : Type} [Fintype E] [DecidableEq E]

lemma not_K (d : ChoiAD) {N : Chan Qb Qb E} (hn : ¬ N.AD) : ¬ K N.choi :=
  mt (d N).mpr hn

/-- Every pair of local axes diagonalizing the balanced observable gives the
claimed four-branch instrument. The channel order under extension by an
arbitrary partner is a separate data processing step. -/
theorem explicit (c : Chen) (d : ChoiAD) (N : Chan Qb Qb E) (hn : ¬ N.AD)
    {U V : Single} (hu : Uᴴ*U=1) (hv : Vᴴ*V=1)
    (hd : Diagonal (loc U V (witness (mix N.choi (margin N.choi))))) :
    let X := mix N.choi (margin N.choi)
    let A := U * F X
    margin N.choi ∈ Set.Ioo (0:ℝ) 1 ∧ X.PosDef ∧ (F X).PosDef ∧
    (∑ j, (branch A j)ᴴ * branch A j) = 1 ∧
    (∀ j, (receiver V j)ᴴ * receiver V j = 1) ∧
    ∃ (p : Fin 4 → ℝ) (hp : Weights p),
      (Pauli p hp).choi = twist A V N.choi ∧
      (Pauli p hp).out = (fun ρ => ∑ j, receiver V j *
        N.out (branch A j * ρ * (branch A j)ᴴ) * (receiver V j)ᴴ) ∧
      ¬ (Pauli p hp).AD ∧ margin (Pauli p hp).choi = margin N.choi := by
  have hj := N.choi_state
  have hk := not_K d hn
  obtain ⟨ht,hx,_⟩ := at_margin c hj hk
  have hm : trR N.choi = (2:ℂ)⁻¹ • (1:Single) := by
    simpa only [Fintype.card_fin,Nat.cast_ofNat] using N.choi_trR
  obtain ⟨hy,hk',ht'⟩ := preserve c hj hk hm hu hv hd
  let A := U * F (mix N.choi (margin N.choi))
  obtain ⟨p,hp,he⟩ := is_pauli (loc_psd hj.1 A V) hy.2
  change (Pauli p hp).choi = twist A V N.choi at he
  refine ⟨ht,hx,(F_spec hx).1,branch_sum A (filter_norm hx hu),receiver_unitary hv,
    p,hp,he,instrument N _ _ _ he,?_,?_⟩
  · rw [d (Pauli p hp),he]
    exact hk'
  · rw [he]
    exact ht'

theorem reduce (c : Chen) (a : Axes) (d : ChoiAD) (N : Chan Qb Qb E) (hn : ¬ N.AD) :
    ∃ (p : Fin 4 → ℝ) (hp : Weights p) (L W : Fin 4 → Single),
      (∑ j, (L j)ᴴ * L j) = 1 ∧ (∀ j, (W j)ᴴ * W j = 1) ∧
      (Pauli p hp).out = (fun ρ => ∑ j, W j * N.out (L j * ρ * (L j)ᴴ) * (W j)ᴴ) ∧
      ¬ (Pauli p hp).AD ∧ margin (Pauli p hp).choi = margin N.choi := by
  have hx := (at_margin c N.choi_state (not_K d hn)).2.1
  obtain ⟨hh,hr,hl⟩ := balanced hx
  obtain ⟨U,V,hu,hv,hd⟩ := a _ hh _ hr hl
  obtain ⟨_,_,_,h₁,h₂,p,hp,_,he,hk,ht⟩ := explicit c d N hn hu hv hd
  exact ⟨p,hp,branch (U * F (mix N.choi (margin N.choi))),receiver V,h₁,h₂,he,hk,ht⟩


lemma branch_regular {X : Joint} (hx : X.PosDef) {U : Single} (hu : Uᴴ * U = 1) (j : Fin 4) :
    let L := branch (U * F X) j
    IsUnit L ∧ (L * Lᴴ).trace = (2:ℂ)⁻¹ ∧ (Lᴴ * L).trace = (2:ℂ)⁻¹ := by
  let B := σ j * (U * F X)
  have hb : IsUnit B :=
    (unit_of_left (unit_sigma j)).mul ((unit_of_left hu).mul (F_spec hx).1.isUnit)
  have ht : (Bᴴ * B).trace = 2 := by
    unfold B
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (σ j)ᴴ,
      unit_sigma,Matrix.one_mul,filter_norm hx hu]
  change IsUnit ((2:ℂ)⁻¹ • Bᵀ) ∧ _
  constructor
  · rw [isUnit_iff_isUnit_det,det_smul,det_transpose]
    exact ((isUnit_iff_ne_zero.mpr (show (2:ℂ)⁻¹ ≠ 0 by norm_num)).pow _).mul
      ((isUnit_iff_isUnit_det _).mp hb)
  have h : (((2:ℂ)⁻¹ • Bᵀ) * ((2:ℂ)⁻¹ • Bᵀ)ᴴ).trace = (2:ℂ)⁻¹ := by
    rw [conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,
      conjTranspose_transpose_eq_transpose_conjTranspose,← transpose_mul,
      trace_smul,trace_smul,trace_transpose,ht]
    norm_num
  exact ⟨h,(trace_mul_comm _ _).trans h⟩

theorem reduce_regular (c : Chen) (a : Axes) (d : ChoiAD) (N : Chan Qb Qb E) (hn : ¬ N.AD) :
    ∃ (p : Fin 4 → ℝ) (hp : Weights p) (L W : Fin 4 → Single),
      (∑ j, (L j)ᴴ * L j) = 1 ∧ (∀ j, (W j)ᴴ * W j = 1) ∧
      (∀ j, IsUnit (L j) ∧ (L j * (L j)ᴴ).trace = (2:ℂ)⁻¹ ∧
        ((L j)ᴴ * L j).trace = (2:ℂ)⁻¹) ∧
      (Pauli p hp).out = (fun ρ => ∑ j, W j * N.out (L j * ρ * (L j)ᴴ) * (W j)ᴴ) ∧
      ¬ (Pauli p hp).AD ∧ margin (Pauli p hp).choi = margin N.choi := by
  have hx := (at_margin c N.choi_state (not_K d hn)).2.1
  obtain ⟨hh,hr,hl⟩ := balanced hx
  obtain ⟨U,V,hu,hv,hd⟩ := a _ hh _ hr hl
  obtain ⟨_,_,_,h₁,h₂,p,hp,_,he,hk,ht⟩ := explicit c d N hn hu hv hd
  exact ⟨p,hp,branch (U * F (mix N.choi (margin N.choi))),receiver V,h₁,h₂,
    branch_regular hx hu,he,hk,ht⟩

open Lean in
run_cmd do
  for n in #[``not_K, ``explicit, ``reduce, ``branch_regular, ``reduce_regular] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels.Filter
end
