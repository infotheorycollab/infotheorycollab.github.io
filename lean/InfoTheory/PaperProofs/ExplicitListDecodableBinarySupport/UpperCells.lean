import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.LocalError

/-! Equal increments of a regularized primitive. Cells far from zero pay at
most half the squared mass. The remaining error telescopes at the origin. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary
open Real Set Filter Topology

def reg (p ε x : ℝ) := mass p x+ε*x
def UpperTest (p b ε τ : ℝ) := ∀ l r, Cell p l r → reg p ε r-reg p ε l = τ →
  err p l r ≤ τ^2/2+τ/ε*(f p (min b l)-f p (min b r))

variable {p b ε δ l r τ : ℝ}

lemma upper_of_mesh (hp : p ∈ Ioo (0:ℝ) (1/2)) (m : Mesh p (b/2) ε δ)
    (hs : τ/ε ≤ δ) (ht : τ/ε ≤ b/2) : UpperTest p b ε τ := by
  intro l r h he
  have hw : r-l ≤ τ/ε := by
    rw [le_div_iff₀ m.tol]
    unfold reg at he
    linarith only [he,h.mass_nonneg hp]
  rcases le_total (b/2) l with hl|hl
  · have hi := h.local_upper hp m hl (hw.trans hs)
    have hx : mass p r-mass p l+ε*(r-l) = τ := by unfold reg at he;linarith only [he]
    rw [hx] at hi
    have hb : 0 ≤ b := by linarith [m.left]
    have hf := (f_strict hp).antitoneOn
      (show min b l ∈ Icc 0 (c p) from ⟨le_min hb h.pos,(min_le_right _ _).trans h.left.2⟩)
      (show min b r ∈ Icc 0 (c p) from ⟨le_min hb h.right.1,(min_le_right _ _).trans h.cap⟩)
      (min_le_min le_rfl h.ord)
    exact hi.trans (le_add_of_nonneg_right (mul_nonneg (h.width.trans hw) (sub_nonneg.mpr hf)))
  · have hr : r ≤ b := by linarith
    rw [min_eq_right hr,min_eq_right (h.ord.trans hr)]
    have hf := (f_strict hp).antitoneOn h.left h.right h.ord
    exact (h.err_upper hp).trans ((mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr hf)).trans
      (le_add_of_nonneg_left (by positivity)))

lemma upper_eventually (hp : p ∈ Ioo (0:ℝ) (1/2)) (hb : 0 < b) (he : 0 < ε) :
    ∀ᶠ τ in 𝓝 (0:ℝ), UpperTest p b ε τ := by
  obtain ⟨δ,m⟩ := mesh_exists hp (half_pos hb) he
  have hu := (show ContinuousAt (fun τ : ℝ => τ/ε) 0 by fun_prop).tendsto
  simp only [zero_div] at hu
  filter_upwards [hu.eventually (gt_mem_nhds m.step),hu.eventually (gt_mem_nhds (half_pos hb))]
    with τ hs ht
  exact upper_of_mesh hp m hs.le ht.le

open Lean in
run_cmd do
  for n in #[``reg, ``UpperTest, ``upper_of_mesh, ``upper_eventually] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary
end
