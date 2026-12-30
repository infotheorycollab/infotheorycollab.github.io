import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Witness

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {p : Law X} {q : Law Y} {r : Law Z} {A B v : X → ℝ} {f : ℝ → ℝ}


theorem Binary.row_zero (h : Binary f) (hx : Fintype.card X ≤ 4) (hg : Generator f)
    (hd : DifferentiableAt ℝ f 1) (ha : Column p A) (hv : p.E v = 0) :
    rowJump f p A v = 0 := by
  have he := ((path_pos (shift A)).filter_mono (nhdsWithin_le_nhds (s := Iio (0:ℝ))))
  obtain ⟨u,hu,hp⟩ := ((show ∀ᶠ u in 𝓝[<] (0:ℝ), u < 0 from self_mem_nhdsWithin).and he).exists
  have hc := rare_cols ha hu hp
  have ei := h.limit_nonpos hx hg hc (two_pos _ _) hv
  rw [jump_zero hd,mul_zero,sub_zero,Hjump,two_E] at ei
  change ((-u*rowJump f p A v+1*rowJump f p (path (shift A) u) v)/(-u+1))/2 ≤ 0 at ei
  rw [div_le_iff₀ zero_lt_two,zero_mul,div_le_iff₀ (add_pos (neg_pos.mpr hu) one_pos),
    zero_mul] at ei
  apply le_antisymm _ (rowJump_nonneg hg ha v)
  by_contra! hpos
  exact ei.not_gt (add_pos_of_pos_of_nonneg (mul_pos (neg_pos.mpr hu) hpos)
    (mul_nonneg one_pos.le (rowJump_nonneg hg (hc.col false) v)))

theorem Binary.smooth_of_one (h : Binary f) (hg : Generator f) (hd : DifferentiableAt ℝ f 1) :
    Smooth f := by
  intro a ha
  let prior := two (one_pos : (0:ℝ) < 1) (show 0 < 2*a by positivity)
  let A := pair a ((1+a)/(2*a))
  let v := pair (2*a) (-1)
  have he : Column prior A := by
    constructor
    · intro i
      cases i <;> simp [A,pair] <;> positivity
    · rw [two_E]
      simp [A,pair]
      field_simp
      ring
  have hv : prior.E v = 0 := by
    rw [two_E]
    simp [v,pair]
  have hm : cross prior A v = a-1 := by
    rw [cross,two_E]
    simp [v,A,pair]
    field_simp
    ring
  have hz := h.row_zero (by norm_num) hg hd he hv
  have hle := prior.term (f := fun i => |A i*(v i-cross prior A v)| *jump f (A i))
    (fun i => mul_nonneg (abs_nonneg _) (hg.jump_nonneg (he.1 i))) true
  rw [rowJump] at hz
  rw [hz,hm] at hle
  change prior.w true * (|a*(2*a-(a-1))| * jump f a) ≤ 0 at hle
  apply hg.smooth_at ha
  apply le_antisymm _ (hg.jump_nonneg ha)
  by_contra! hj
  have e : 0 < 2*a-(a-1) := by linarith
  exact hle.not_gt (mul_pos (two_pos _ _ _) (mul_pos (abs_pos.mpr (mul_pos ha e).ne') hj))

theorem Binary.smooth (h : Binary f) (hg : Generator f) : Smooth f :=
  h.smooth_of_one hg (Corner.diff_one hg h)

open Lean in
run_cmd do
  for n in #[``Binary.row_zero, ``Binary.smooth_of_one, ``Binary.smooth] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
