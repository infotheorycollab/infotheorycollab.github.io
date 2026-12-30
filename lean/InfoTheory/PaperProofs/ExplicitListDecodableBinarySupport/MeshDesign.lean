import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.MeshRational

/-! Rational successive designs below the multilevel envelope. Zero-rate
pieces may be omitted since lowering a left endpoint only helps. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Mesh
open Real Set

structure Piece (p : ℝ) where
  b : ℚ
  e : ℚ
  R : ℚ
  r : ℝ
  valid : Window R b e
  strict : (e:ℝ) < 1
  margin : r ∈ Ioo (R:ℝ) (e-b)
  scheme : Plan p b e r

inductive Design (p : ℝ) : List (Piece p) → ℚ → ℝ → Prop
  | nil : Design p [] 0 0
  | cons {L b z} (h : Design p L b z) (D : Piece p) (hb : D.b = b) :
      Design p (D::L) D.e (z+D.R)

variable {p b e z R : ℝ}

def Approx (p e z : ℝ) :=
  ∀ R < z, ∃ L x v, Design p L x v ∧ (x:ℝ) ∈ Icc (0:ℝ) e ∧ R < v

lemma approx_zero (p : ℝ) : Approx p 0 0 := by
  exact fun _ h => ⟨[],0,0,.nil,by simp,h⟩

lemma Approx.extend (h : Approx p b z) (hb : 0 ≤ b) (he : e ∈ Ioc b 1) :
    Approx p e (z + star p b e) := by
  intro R hR
  by_cases h0 : R < z
  · obtain ⟨L,x,v,hd,hx,hv⟩ := h R h0
    exact ⟨L,x,v,hd,⟨hx.1,hx.2.trans he.1.le⟩,hv⟩
  obtain ⟨r,hr,hq,hz⟩ : ∃ r ∈ Ioo (0:ℝ) (e-b), p < Q r b e ∧ R-z < r := by
    by_contra! hn
    have hs := star_le (p:=p) (b:=b) (e:=e) (sub_nonneg.mpr (le_of_not_gt h0)) hn
    linarith
  obtain ⟨x,y,hy,hx,hh⟩ := rational_piece ⟨hb,he.2,hr.1,hr.2⟩ hq hz
  obtain ⟨L,t,v,hd,ht,hv⟩ := h (R-y) (by linarith)
  obtain ⟨hw,hp⟩ := hh t ht
  obtain ⟨r',hr',⟨B⟩⟩ := plan hw hp
  let D : Piece p := ⟨t,x,y,r',hw,hx.trans_le he.2,hr',B⟩
  exact ⟨D::L,x,v+y,.cons hd D rfl,⟨hw.mem.1,hx.le⟩,by linarith⟩

lemma approximate (hp : p ∈ Ioo (0:ℝ) (1/2)) (h : Levels p e z) : Approx p e z := by
  induction h with
  | first he => simpa using (approx_zero p).extend le_rfl he
  | next h he ih => exact ih.extend (h.bounds hp).1.le he

theorem design (hp : p ∈ Ioo (0:ℝ) (1/2)) (hR : R < M p) :
    ∃ L x v, Design p L x v ∧ L ≠ [] ∧ R < v := by
  have hr := max_lt hR ((RP_mem hp).1.trans_le (barrier hp).1)
  obtain ⟨e,z,h,hz⟩ : ∃ e z, Levels p e z ∧ max R 0 < z := by
    by_contra! hh
    apply hr.not_ge
    apply csSup_le (show (sums p).Nonempty from ⟨_,1,.first ⟨zero_lt_one,le_rfl⟩⟩)
    rintro z ⟨e,he⟩
    exact hh e z he
  obtain ⟨L,x,v,hd,_,hv⟩ := approximate hp h _ hz
  refine ⟨L,x,v,hd,?_,(le_max_left _ _).trans_lt hv⟩
  intro hL
  subst L
  cases hd
  exact hv.not_ge (le_max_right _ _)

open Lean in
run_cmd do
  for n in #[``Piece, ``Design, ``Approx, ``approx_zero, ``Approx.extend,
      ``approximate, ``design] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Mesh
end
