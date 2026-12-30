import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.BuildWidth

/-! Fixed construction constants and the coefficient budget. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Build
open Decode Real Set

variable {p z : ℝ} {x : ℚ} {L : List (Step p)}

structure Config (L : List (Step p)) where
  η : ℚ
  J : ℕ
  w : ℕ
  M : ℕ
  pos : 0 < (η:ℝ)
  rank : 2 ≤ J*(η:ℝ)
  window : 0 < w
  lists : (2:ℝ)^J/(w+1) < (η:ℝ)/3
  mult : 0 < M
  slack : ∀ D ∈ L, Slack D η
  fits : ∀ D ∈ L, Fits D η w M

lemma config (hp : p ∈ Ioo (0:ℝ) (1/2)) (L : List (Step p)) :
    Nonempty (Config L) := by
  obtain ⟨η,hη,h⟩ := common_slack hp L
  obtain ⟨J,hJ⟩ := exists_nat_gt (2/(η:ℝ))
  obtain ⟨w,hw⟩ := exists_nat_gt ((2:ℝ)^J/((η:ℝ)/3))
  obtain ⟨M,hM,hm⟩ := widths L hη w
  refine ⟨η,J,w,M,hη,((div_lt_iff₀ hη).mp hJ).le,Nat.cast_pos.mp
    ((by positivity : (0:ℝ) < (2:ℝ)^J/((η:ℝ)/3)).trans hw),?_,hM,h,hm⟩
  rw [div_lt_iff₀ (by positivity : (0:ℝ)<w+1)]
  linarith [(div_lt_iff₀ (by positivity : (0:ℝ)<(η:ℝ)/3)).mp hw]

def Step.K (D : Step p) (M N : ℕ) := ⌊(D.r:ℝ)*D.W M*N⌋₊

def coeffs (M N : ℕ) (L : List (Step p)) := (L.map (fun D => D.K M N)).sum

lemma coeff_lower {M N w : ℕ} {η : ℝ} (d : Chain p L x z)
    (hf : ∀ D ∈ L, Fits D η w M) :
    z*M*N-L.length ≤ (coeffs M N L:ℝ) := by
  induction d with
  | nil => simp [coeffs]
  | @cons L b z h D hb ih =>
    have ht := ih (fun T hT => hf T (List.mem_cons_of_mem _ hT))
    have he := (hf D (by simp)).exact_width
    have hu := Nat.lt_floor_add_one ((D.r:ℝ)*D.W M*N)
    change (D.r:ℝ)*D.W M*N < (D.K M N:ℝ)+1 at hu
    rw [he] at hu
    change _ ≤ ((D.K M N+coeffs M N L:ℕ):ℝ)
    rw [List.length_cons,Nat.cast_add,Nat.cast_add,Nat.cast_one]
    linarith

lemma chain_end (d : Chain p L x z) (hp : p ∈ Ioo (0:ℝ) (1/2)) :
    (x:ℝ) ∈ Ico (0:ℝ) 1 ∧ ∀ D ∈ L, D.e ≤ x := by
  induction d with
  | nil => simp
  | cons h D hb ih =>
    refine ⟨⟨D.nonneg.trans D.width.le,D.stop.trans (c_maps hp).2⟩,?_⟩
    intro T hT
    rcases List.mem_cons.mp hT with rfl|ht
    · exact le_rfl
    · exact (ih.2 _ ht).trans (by rw [← hb];exact_mod_cast D.width.le)

open Lean in
run_cmd do
  for n in #[``Config, ``config, ``Step.K, ``coeffs, ``coeff_lower,
      ``chain_end] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Build
end
