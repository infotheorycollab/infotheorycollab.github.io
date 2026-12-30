import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.PassExponent

/-! Above the radius, every blockwise covering family must have exponentially
many members, even with a fixed positive amount of slack in rate. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Pass
open Real Set Filter Topology

variable {m N : ℕ} {p R r ξ η γ lam : ℝ}

lemma smaller_rate (hr : R ∈ Ioo (0:ℝ) 1) (hp : P R < p) :
    ∃ r ∈ Ioo (0:ℝ) R, P r < p := by
  have h := (P_cont.continuousAt (Ioo_mem_nhds hr.1 hr.2)).tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Iio R))
  exact ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hr.1)).and (h.eventually (gt_mem_nhds hp))).exists

lemma profile_offset (hr : r ∈ Ioo (0:ℝ) 1) (hp : P r < p) :
    ∃ ξ η, Offset (u r) ξ η ∧ P r+2*ξ ≤ p := by
  have hu := u_maps hr
  obtain ⟨ξ,hx,hξ⟩ := exists_between (half_pos (lt_min (sub_pos.mpr hu.2) (sub_pos.mpr hp)))
  have h₁ := hξ.trans_le (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  have h₂ := hξ.trans_le (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  obtain ⟨η,he⟩ := offset_exists hu.1.le hx (by linarith)
  exact ⟨ξ,η,he,by linarith⟩

structure Large (ξ η γ : ℝ) (m N : ℕ) : Prop where
  blocks : 0 < N
  width : 0 < m
  few : 2 ≤ γ*N
  shift : 1 ≤ ξ*m
  factor : log 2 < expo γ η*m
  scale : log (delta m η)-log γ ≤ -(m:ℝ)*log 2*η/2

lemma large_eventually (hx : 0 < ξ) (he : 0 < η) (hg : 0 < γ) :
    ∃ n : ℕ, ∀ m N : ℕ, n ≤ m → n ≤ N → Large ξ η γ m N := by
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have ha : ∀ᶠ m : ℕ in atTop, 0 < m ∧ 2 ≤ γ*m ∧ 1 ≤ ξ*m ∧
      log 2 < expo γ η*m ∧ log (delta m η)-log γ ≤ -(m:ℝ)*log 2*η/2 := by
    filter_upwards [eventually_gt_atTop 0,ht.eventually (eventually_ge_atTop (2/γ)),
      ht.eventually (eventually_ge_atTop (1/ξ)),
      ht.eventually (eventually_gt_atTop (log 2/expo γ η)),
      delta_eventually he γ] with m hm h₁ h₂ h₃ h₄
    exact ⟨hm,(div_le_iff₀' hg).mp h₁,(div_le_iff₀' hx).mp h₂,
      (div_lt_iff₀' (expo_pos hg he)).mp h₃,h₄⟩
  obtain ⟨n,hn⟩ := eventually_atTop.1 ha
  exact ⟨n,fun m N hm hN => ⟨(hn N hN).1,(hn m hm).1,(hn N hN).2.1,
    (hn m hm).2.2.1,(hn m hm).2.2.2.1,(hn m hm).2.2.2.2⟩⟩

def Expensive (lam p R κ : ℝ) (m N : ℕ) :=
  ∀ {A C T : Type} [Fintype A] [Nonempty A] [Fintype C] [Nonempty C] [Fintype T]
    (φ : Fin N → A → Bits m) (X : C → Fin N → A) (Z : T → Rule (Fin N) A (Bits m)),
    Uniform X ⌊lam*N⌋₊ → (∀ t, Eligible R (Z t)) → Radius φ X Z p →
      κ*m*N < log (Fintype.card T)

lemma expensive_of_large (hr : r ∈ Ioo (0:ℝ) 1) (h : Offset (u r) ξ η)
    (hp : P r+2*ξ ≤ p) (hg : 0 < γ) (hl : γ ≤ lam) (hL : Large ξ η γ m N) :
    Expensive lam p (r+3*γ) (expo γ η) m N := by
  intro A C T _ _ _ _ _ φ X Z hX hZ hc
  let d := ⌊γ*N⌋₊
  have hN : (0:ℝ) ≤ N := by positivity
  have hi : Uniform X d := fun J hj =>
    hX J (hj.trans (Nat.floor_mono (mul_le_mul_of_nonneg_right hl hN)))
  have he := schedule_bound hr h hp hL.shift hL.width hL.blocks (by linarith [hL.few]) hg
    (Nat.floor_le (mul_nonneg hg.le hN)) hi hZ hc
  by_contra! hn
  have hd : γ*N/2 ≤ (d:ℝ) := by
    unfold d
    linarith [Nat.lt_floor_add_one (γ*N),hL.few]
  exact (exp_contradiction hg h.gap hd hL.factor hL.scale hL.blocks hn).not_ge he

theorem converse (hr : R ∈ Ioo (0:ℝ) 1) (hp : P R < p) (hl : 0 < lam) :
    ∃ R₀ ∈ Ioo (0:ℝ) R, ∃ κ > (0:ℝ), ∃ n : ℕ,
      ∀ m N, n ≤ m → n ≤ N → Expensive lam p R₀ κ m N := by
  obtain ⟨r,hr',hp'⟩ := smaller_rate hr hp
  have hi : r ∈ Ioo (0:ℝ) 1 := ⟨hr'.1,hr'.2.trans hr.2⟩
  obtain ⟨ξ,η,h,ha⟩ := profile_offset hi hp'
  let γ := min lam ((R-r)/6)
  have hg : 0 < γ := lt_min hl (by linarith [hr'.2])
  have hu : γ ≤ (R-r)/6 := min_le_right _ _
  obtain ⟨n,hn⟩ := large_eventually h.pos h.gap hg
  exact ⟨r+3*γ,⟨by linarith [hr'.1],by linarith [hr'.2]⟩,_,expo_pos hg h.gap,n,
    fun _ _ hm hN => expensive_of_large hi h ha hg (min_le_left _ _) (hn _ _ hm hN)⟩

open Lean in
run_cmd do
  for n in #[``smaller_rate, ``profile_offset, ``Large, ``large_eventually, ``Expensive,
      ``expensive_of_large, ``converse] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Pass
end
