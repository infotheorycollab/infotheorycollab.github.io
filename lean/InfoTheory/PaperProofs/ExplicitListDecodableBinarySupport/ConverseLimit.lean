import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.ConverseNormalize

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
open Real Set Filter Topology
open scoped Classical BigOperators




variable {s : ℕ} (D : ℕ → Instance s)

/-- Alphabet logarithms are O(m), and pass menus and row ambiguity
are subexponential in mN. -/
structure Growth : Prop where
  m : Tendsto (fun n => (D n).m) atTop atTop
  N : Tendsto (fun n => (D n).N) atTop atTop
  alphabet : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, log (D n).q ≤ C*(D n).m
  menu : Tendsto (fun n => menuNat (D n)) atTop (𝓝 0)
  ambiguity : Tendsto (fun n => ambiguityNat (D n)) atTop (𝓝 0)

lemma grows (h : Growth D) : Tendsto (fun n => lengthNat (D n)) atTop atTop := by
  have hn : Tendsto (fun n => ((D n).N:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp h.N
  apply tendsto_atTop_mono' _ _ hn
  filter_upwards [h.m.eventually (eventually_ge_atTop 1)] with n hh
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast hh)

lemma remainder_zero (h : Growth D) (C τ k : ℝ) (d : ℕ) :
    Tendsto (fun n => remainderRate (D n) C τ k d) atTop (𝓝 0) := by
  have hm (r : ℝ) : Tendsto (fun n => r/(D n).m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp h.m)
  have hn (r : ℝ) : Tendsto (fun n => r/(D n).N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp h.N)
  have h₀ (r : ℝ) : Tendsto (fun n => r/lengthNat (D n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (grows D h)
  have h₁ := ((h₀ (log (Fintype.card (Orders s)))).add (hm (d*(2+s*2)))).add
    (((((hn ((d+1:ℝ)*C)).add h.menu).add (hm (log 2+2))).add h.ambiguity).const_mul (s:ℝ))
  have h₂ := ((((h.menu.const_mul (s:ℝ)).const_mul k).add (hm (s*d*2))).const_mul (C/τ))
  simpa [remainderRate] using h₁.add h₂

theorem eventual_converse {p : ℝ} (hp : p ∈ Ioo (0:ℝ) (1/2)) (h : Growth D)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ K : ℕ, 0 < K → represents (D n) p K →
      bitRate (D n) K ≤ depth p s + listRate (D n) + η := by
  obtain ⟨C,hc,hq⟩ := h.alphabet
  have he : 0 < η/8 := by positivity
  obtain ⟨d,⟨G⟩⟩ := grid_exists hp he
  obtain ⟨τ,k,ht,hk,hs⟩ := small_slack hη hc s d
  have hg := (remainder_zero D h C τ k d).eventually (gt_mem_nhds (sub_pos.mpr hs))
  filter_upwards [h.m.eventually (noise_volume G he),hq,hg,h.m.eventually
    (eventually_gt_atTop 0),h.N.eventually (eventually_gt_atTop 0)] with n hv hq' hh hm hn
  intro K hK hrep
  have hb := order_bound (D n) G hv he.le ht hc hq' hk hK hrep
  rw [Fintype.card_fin] at hb
  have := ln2
  have hd : 0 < lengthNat (D n)*log 2 := by unfold lengthNat; positivity
  apply le_trans (div_le_div_of_nonneg_right hb hd.le)
  rw [normalize _ _ _ _ _ _ _ hm hn ht hk]
  apply add_le_add_right
  rw [div_le_iff₀ ln2]
  linarith


open Lean in
run_cmd do
  for n in #[``grows, ``remainder_zero, ``eventual_converse] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
end
