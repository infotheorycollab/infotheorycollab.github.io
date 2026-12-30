import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.LocalError

/-! A linear lower bound telescopes even for partitions with large cells.
The dual variable τ will be the total mass divided by the depth. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary
open Real Set MeasureTheory Filter Topology

def clipped (p b ε x : ℝ) := mass p (max b x)-mass p b-ε*(max b x-b)
def LowerTest (p b ε τ : ℝ) :=
  ∀ l r, Cell p l r → 2*τ*(clipped p b ε r-clipped p b ε l)-τ^2 ≤ 2*err p l r

variable {p b ε δ k l r τ : ℝ}

lemma Cell.coarse (hp : p ∈ Ioo (0:ℝ) (1/2)) (h : Cell p l r)
    (hb : b ≤ l) (hl : 0 < b) (hk : 0 < k)
    (hm : ∀ t ∈ Icc b (c p), k ≤ density p t) (he : 0 < ε)
    (hδ : 0 < δ) (hw : δ ≤ r-l) (ht : 0 ≤ τ)
    (hs : 2*τ*mass p (c p) ≤ (k*δ)^2) :
    2*τ*(mass p r-mass p l-ε*(r-l))-τ^2 ≤ 2*err p l r := by
  have hn := h.err_min hp (hl.trans_le hb) hk.le
    (fun x hx => hm x ⟨hb.trans hx.1,hx.2.trans h.cap⟩)
  have h₁ := Cell.mass_nonneg hp (show Cell p 0 l from ⟨le_rfl,h.pos,h.left.2⟩)
  have h₂ := Cell.mass_nonneg hp (show Cell p r (c p) from ⟨h.right.1,h.cap,le_rfl⟩)
  rw [show mass p 0 = 0 by simp [mass]] at h₁
  have hm' : mass p r-mass p l-ε*(r-l) ≤ mass p (c p) := by
    linarith only [h₁,h₂,mul_nonneg he.le h.width]
  have h₃ := pow_le_pow_left₀ (mul_pos hk hδ).le (mul_le_mul_of_nonneg_left hw hk.le) 2
  linarith only [hn,hs,h₃,sq_nonneg τ,mul_le_mul_of_nonneg_left hm' ht]

lemma lower_of_mesh (hp : p ∈ Ioo (0:ℝ) (1/2)) (m : Mesh p b ε δ)
    (hk : 0 < k) (hm : ∀ t ∈ Icc b (c p), k ≤ density p t) (ht : 0 ≤ τ)
    (hs : 2*τ*mass p (c p) ≤ (k*δ)^2) : LowerTest p b ε τ := by
  intro l r h
  rcases le_total r b with hr|hr
  · rw [clipped,clipped,max_eq_left hr,max_eq_left (h.ord.trans hr)]
    linarith only [h.err_nonneg hp,sq_nonneg τ]
  have he := max_le hr h.ord
  have hc : Cell p (max b l) r := ⟨h.pos.trans (le_max_right _ _),he,h.cap⟩
  have hi : 2*τ*(mass p r-mass p (max b l)-ε*(r-max b l))-τ^2 ≤ 2*err p (max b l) r := by
    rcases le_total (r-max b l) δ with hw|hw
    · exact hc.local_lower hp m (le_max_left _ _) hw ht
    · exact hc.coarse hp (le_max_left _ _) m.left hk hm m.tol m.step hw ht hs
  rw [clipped,clipped,max_eq_right hr]
  linarith only [hi,h.err_mono hp (show max b l ∈ Icc l r from ⟨le_max_right _ _,he⟩)]

lemma DepthSum.telescope {s : ℕ} {z : ℝ} (hd : DepthSum p s r z)
    (hb : 0 ≤ b) (hr : r ≤ c p) (ht : LowerTest p b ε τ) :
    2*τ*clipped p b ε r-s*τ^2 ≤ 2*(primitive p r-z) := by
  induction hd with
  | zero => simp [clipped,max_eq_left hb,primitive]
  | @next n x y z hs hxy ih =>
    have h := ht x y ⟨hs.nonneg,hxy,hr⟩
    rw [err] at h
    rw [Nat.cast_succ]
    linarith only [h,ih (hxy.trans hr)]

lemma lower_eventually (hp : p ∈ Ioo (0:ℝ) (1/2)) (hb : b ∈ Ioc 0 (c p)) (he : 0 < ε) :
    ∀ᶠ τ in 𝓝[≥] (0:ℝ), LowerTest p b ε τ := by
  obtain ⟨δ,m⟩ := mesh_exists hp hb.1 he
  obtain ⟨k,hk,hm⟩ := floor_exists hp hb
  have hc : ContinuousAt (fun τ : ℝ => 2*τ*mass p (c p)) 0 := by fun_prop
  have hh := hc.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ici 0))
  rw [mul_zero,zero_mul] at hh
  filter_upwards [self_mem_nhdsWithin,hh.eventually (gt_mem_nhds (sq_pos_of_pos
    (mul_pos hk m.step)))] with τ ht hs
  exact lower_of_mesh hp m hk hm ht hs.le

open Lean in
run_cmd do
  for n in #[``clipped, ``LowerTest, ``Cell.coarse, ``lower_of_mesh, ``DepthSum.telescope,
      ``lower_eventually] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary
end
