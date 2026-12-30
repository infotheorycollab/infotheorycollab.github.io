import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.Partition

/-! Right-endpoint sums at fixed decoding depth, with compactly attained maximum.
Steps of length zero are allowed. The last endpoint need not exhaust capacity. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary
open Real Set MeasureTheory

inductive DepthSum (p : ℝ) : ℕ → ℝ → ℝ → Prop
  | zero : DepthSum p 0 0 0
  | next {n b e z} (h : DepthSum p n b z) (he : b ≤ e) :
      DepthSum p (n+1) e (z+(e-b)*f p e)

def front (p : ℝ) (n : ℕ) : Set (ℝ × ℝ) :=
  {q | q.1 ∈ Icc 0 (c p) ∧ DepthSum p n q.1 q.2}

def depth (p : ℝ) (n : ℕ) := sSup (Prod.snd '' front p n)

variable {p b e z : ℝ} {n : ℕ}

lemma DepthSum.nonneg (h : DepthSum p n b z) : 0 ≤ b := by
  induction h with
  | zero => exact le_rfl
  | next _ he ih => exact ih.trans he

lemma DepthSum.nil (p : ℝ) (n : ℕ) : DepthSum p n 0 0 := by
  induction n with
  | zero => exact .zero
  | succ n ih => simpa using ih.next (le_refl (0:ℝ))

lemma front_compact (hp : p ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) : IsCompact (front p n) := by
  induction n with
  | zero =>
    have he : front p 0 = {(0,0)} := by
      ext ⟨x,y⟩
      constructor
      · rintro ⟨_,hs⟩
        cases hs
        rfl
      · simp only [mem_singleton_iff,Prod.mk.injEq];rintro ⟨rfl,rfl⟩
        exact ⟨left_mem_Icc.mpr (c_maps hp).1.le,.zero⟩
    rw [he]
    exact isCompact_singleton
  | succ n ih =>
    let S := (front p n ×ˢ Icc 0 (c p)) ∩ {v | v.1.1 ≤ v.2}
    let g : (ℝ × ℝ) × ℝ → ℝ × ℝ := fun v =>
      (v.2,v.1.2+(v.2-v.1.1)*f p v.2)
    have hs : IsCompact S := (ih.prod isCompact_Icc).inter_right
      (isClosed_le (continuous_fst.fst) continuous_snd)
    have hf : ContinuousOn (fun v : (ℝ × ℝ) × ℝ => f p v.2) S :=
      (f_cont hp).comp continuous_snd.continuousOn (fun _ hv => hv.1.2)
    have hg : ContinuousOn g S := continuous_snd.continuousOn.prodMk
      (continuous_fst.snd.continuousOn.add
        ((continuous_snd.sub continuous_fst.fst).continuousOn.mul hf))
    have hi : g '' S = front p (n+1) := by
      ext ⟨x,y⟩
      constructor
      · rintro ⟨⟨⟨b,z⟩,e⟩,⟨⟨⟨_,hd⟩,he⟩,hb⟩,h⟩
        simp only [g,Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl⟩
        exact ⟨he,hd.next hb⟩
      · rintro ⟨he,h⟩
        change DepthSum p (n+1) x y at h
        cases h with
        | @next _ b _ z h hb =>
          exact ⟨((b,z),x),⟨⟨⟨⟨h.nonneg,hb.trans he.2⟩,h⟩,he⟩,hb⟩,rfl⟩
    rw [← hi]
    exact hs.image_of_continuousOn hg

theorem depth_max (hp : p ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) :
    IsGreatest (Prod.snd '' front p n) (depth p n) := by
  have h := (front_compact hp n).image continuous_snd
  have hn : (Prod.snd '' front p n).Nonempty :=
    ⟨0,(0,0),⟨left_mem_Icc.mpr (c_maps hp).1.le,DepthSum.nil _ _⟩,rfl⟩
  exact ⟨h.sSup_mem hn,fun _ hz => le_csSup h.bddAbove hz⟩

theorem DepthSum.le (h : DepthSum p n e z) (hp : p ∈ Ioo (0:ℝ) (1/2)) (he : e ≤ c p) :
    z ≤ depth p n :=
  (depth_max hp n).2 (show z ∈ Prod.snd '' front p n from ⟨(e,z),⟨⟨h.nonneg,he⟩,h⟩,rfl⟩)

theorem depth_attained (hp : p ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) :
    ∃ e ∈ Icc 0 (c p), DepthSum p n e (depth p n) := by
  obtain ⟨⟨e,z⟩,⟨he,hs⟩,hz⟩ := (depth_max hp n).1
  rw [← hz]
  exact ⟨e,he,hs⟩

theorem depth_extend (hp : p ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) :
    DepthSum p (n+1) (c p) (depth p n) := by
  obtain ⟨e,he,hs⟩ := depth_attained hp n
  simpa only [f_end hp,mul_zero,add_zero] using hs.next he.2

open Lean in
run_cmd do
  for n in #[``DepthSum, ``front, ``depth, ``DepthSum.nonneg, ``DepthSum.nil,
      ``front_compact, ``depth_max, ``DepthSum.le, ``depth_attained, ``depth_extend] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary
end
