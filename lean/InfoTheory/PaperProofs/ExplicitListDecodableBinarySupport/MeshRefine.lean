import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.MeshAgreement

/-! The conditional reduction requires fixed computable thresholds.
Shrink the mesh spacing to a rational number inside the area margin. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Mesh
open Real Set

variable {p : ℝ}

lemma refine_piece (hp : 0 < p) (D : Piece p) :
    ∃ T : Piece p, T.b = D.b ∧ T.e = D.e ∧ T.R = D.R ∧ ∃ q : ℚ, T.scheme.w = q := by
  let B := D.scheme
  let S := ∑ i : Fin B.n, (1-B.a i)
  have ha : p < B.w*S := by unfold S;rw [Finset.mul_sum];exact B.area
  have hs := pos_of_mul_pos_right (hp.trans ha) B.width.le
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn ((div_lt_iff₀ hs).mpr ha)
  have hq0 := (div_pos hp hs).trans hq
  have hn (i : Fin B.n) : node q i.val ≤ node B.w i.val :=
    mul_le_mul_of_nonneg_left hq'.le (Nat.cast_nonneg _)
  have ht (i : Fin B.n) : node q i.val ∈ Ioc (0:ℝ) (1/2) :=
    ⟨mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hq0,(hn i).trans (B.ball i).2⟩
  let d (i : Fin B.n) := min (c (node q i.val)) D.e - D.b
  have hd (i : Fin B.n) : D.d i ≤ d i := sub_le_sub_right
    (min_le_min (c_strict.antitoneOn (Ioc_subset_Icc_self (ht i))
      (Ioc_subset_Icc_self (B.ball i)) (hn i)) le_rfl) _
  have hr := D.valid.pos.trans D.margin.1
  have hu (i : Fin B.n) := (D.bounds i).1.trans (hd i)
  have hv (i : Fin B.n) := hr.trans_le (hu i)
  have hf (i : Fin B.n) : D.r/d i ≤ B.a i := by
    rw [div_le_iff₀ (hv i)]
    exact (D.product i).ge.trans (mul_le_mul_of_nonneg_left (hd i) (B.frac i).1.le)
  have hx : p < ∑ i : Fin B.n, (q:ℝ)*(1-D.r/d i) := by
    have h := (div_lt_iff₀ hs).mp hq
    unfold S at h
    rw [Finset.mul_sum] at h
    exact h.trans_le (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (sub_le_sub_left (hf i) _) hq0.le)
  let Z : Plan p D.b D.e D.r :=
    ⟨B.n,q,fun i => D.r/d i,B.steps,hq0,fun i =>
      ⟨div_pos hr (hv i),(div_le_one (hv i)).mpr (hu i)⟩,ht,
      fun i => div_mul_cancel₀ _ (hv i).ne',hx⟩
  exact ⟨{D with scheme := Z},rfl,rfl,rfl,q,rfl⟩

theorem rationalize {L : List (Piece p)} {x : ℚ} {z : ℝ} (hp : 0 < p)
    (h : Design p L x z) :
    ∃ T, Design p T x z ∧ T.length = L.length ∧
      ∀ D ∈ T, ∃ q : ℚ, D.scheme.w = q := by
  induction h with
  | nil => exact ⟨[],.nil,rfl,by simp⟩
  | cons _ D hb ih =>
    obtain ⟨T,ht,hl,ha⟩ := ih
    obtain ⟨E,he,hx,hr,hq⟩ := refine_piece hp D
    refine ⟨E::T,?_,by simp [hl],?_⟩
    · rw [← hx,← hr]
      exact ht.cons E (he.trans hb)
    intro F hf
    rcases List.mem_cons.mp hf with rfl|h
    · exact hq
    · exact ha _ h

open Lean in
run_cmd do
  for n in #[``refine_piece, ``rationalize] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Mesh
end
