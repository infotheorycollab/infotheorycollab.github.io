import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.CitedInputs

/-!
# Local zero counts for perturbed holomorphic maps

`LocalZeroCount` (defined in `CitedInputs`) is the only additional published theorem assumed for
Theorem 3.  It is an explicit hypothesis of the final theorem, never an axiom.  This file proves one
instance and derives the counts used in the
proof: on compact subsets of `ℂ²`, and on compact subsets of `ℂ` for entire functions of one
variable.
-/

open Filter Topology Metric Set

namespace InfoTheory.PaperProofs.PolygonalGaussianSupport

/-- An instance of `LocalZeroCount`, proved directly: `F` the identity map, `a = 0`, `k = 1`. -/
theorem localZeroCount_id (Fn : ℕ → ℂ × ℂ → ℂ × ℂ) (hd : ∀ n, DifferentiableOn ℂ (Fn n) univ)
    (hc : TendstoLocallyUniformlyOn Fn id atTop univ) :
    ∀ᶠ n in atTop, {z ∈ ball (0 : ℂ × ℂ) (1 / 4) | Fn n z = 0}.encard ≤ (1 : ℕ) := by
  have h1 : TendstoUniformlyOn Fn id atTop (closedBall 0 1) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mp hc _ (subset_univ _)
      (isCompact_closedBall 0 1)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h1 (1 / 16) (by norm_num)] with n hn
  rw [Nat.cast_one, encard_le_one_iff]
  rintro z w ⟨hz, hz0⟩ ⟨hw, hw0⟩
  by_contra hne
  have hzw : 0 < ‖w - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
  rw [mem_ball_zero_iff] at hz hw
  set t₀ : ℝ := ‖w - z‖ with ht
  have ht2 : t₀ < 1 / 2 := (norm_sub_le w z).trans_lt (by linarith)
  set v : ℂ × ℂ := ((t₀ : ℂ)⁻¹) • (w - z) with hv
  have hvn : ‖v‖ = 1 := by
    rw [hv, norm_smul, norm_inv, Complex.norm_real, norm_norm, ← ht, inv_mul_cancel₀ hzw.ne']
  set h : ℂ → ℂ × ℂ := fun t => Fn n (z + t • v) - (z + t • v) with hh
  have hin : ∀ t ∈ ball (0 : ℂ) (1 / 2), ‖h t‖ < 1 / 16 := fun t ht' => by
    rw [mem_ball_zero_iff] at ht'
    have h2 : z + t • v ∈ closedBall (0 : ℂ × ℂ) 1 := by
      rw [mem_closedBall_zero_iff]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, hvn]; linarith
    have := hn _ h2
    rwa [dist_comm, dist_eq_norm] at this
  have hdiff : DifferentiableOn ℂ h (ball 0 (1 / 2)) := by
    have h3 : Differentiable ℂ (Fn n) := differentiableOn_univ.mp (hd n)
    have : Differentiable ℂ h := by unfold h; fun_prop
    exact this.differentiableOn
  have hmaps : MapsTo h (ball 0 (1 / 2)) (ball (h 0) (1 / 8)) := fun t ht' => by
    rw [mem_ball, dist_eq_norm]
    have a1 := hin t ht'
    have a2 := hin 0 (mem_ball_self (by norm_num))
    exact (norm_sub_le _ _).trans_lt (by linarith)
  have ht0 : (t₀ : ℂ) ∈ ball (0 : ℂ) (1 / 2) := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hzw.le]; exact ht2
  have hs := Complex.dist_le_div_mul_dist_of_mapsTo_ball hdiff (hmaps.mono_right ball_subset_closedBall) ht0
  have e1 : z + (t₀ : ℂ) • v = w := by
    rw [hv, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hzw.ne'), one_smul]; abel
  have e2 : h t₀ = -w := by
    show Fn n (z + (t₀ : ℂ) • v) - (z + (t₀ : ℂ) • v) = _
    rw [e1, hw0, zero_sub]
  have e3 : h 0 = -z := by simp [hh, hz0]
  rw [e2, e3, dist_neg_neg, dist_eq_norm, dist_zero_right, Complex.norm_real,
    Real.norm_of_nonneg hzw.le, ← ht] at hs
  linarith

section Count

variable {F : ℂ × ℂ → ℂ × ℂ} {Fn : ℕ → ℂ × ℂ → ℂ × ℂ}

/-- Continuous convergence is locally uniform convergence. -/
lemma locUnif_of_cont (hF : Continuous F)
    (hc : ∀ z, Tendsto (fun p : ℕ × (ℂ × ℂ) => Fn p.1 p.2) (atTop ×ˢ 𝓝 z) (𝓝 (F z))) :
    TendstoLocallyUniformlyOn Fn F atTop univ := by
  rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro x _
  rw [nhdsWithin_univ]
  exact (((hF.tendsto x).comp tendsto_snd).prodMk_nhds (hc x)).mono_right
    (nhds_le_uniformity (F x))

/-- Uniform zero counts on compact subsets of `ℂ²`. -/
theorem zeros_compact (hz : LocalZeroCount) (hF : Differentiable ℂ F)
    (hFn : ∀ n, Differentiable ℂ (Fn n))
    (hc : ∀ z, Tendsto (fun p : ℕ × (ℂ × ℂ) => Fn p.1 p.2) (atTop ×ˢ 𝓝 z) (𝓝 (F z)))
    (hiso : ∀ a, F a = 0 → ∀ᶠ z in 𝓝[≠] a, F z ≠ 0) {C : Set (ℂ × ℂ)} (hC : IsCompact C) :
    ∃ N : ℕ, ∀ᶠ n in atTop, {z ∈ C | Fn n z = 0}.encard ≤ N := by
  refine hC.induction_on (p := fun S => ∃ N : ℕ, ∀ᶠ n in atTop, {z ∈ S | Fn n z = 0}.encard ≤ N)
    ⟨0, by simp⟩ ?_ ?_ ?_
  · rintro S T hST ⟨N, hN⟩
    exact ⟨N, hN.mono fun n hn => (encard_le_encard (show {z ∈ S | Fn n z = 0} ⊆ {z ∈ T | Fn n z = 0} from
      fun z hz => ⟨hST hz.1, hz.2⟩)).trans hn⟩
  · rintro S T ⟨N, hN⟩ ⟨M, hM⟩
    refine ⟨N + M, ?_⟩
    filter_upwards [hN, hM] with n h1 h2
    have e : {z ∈ S ∪ T | Fn n z = 0} ⊆ {z ∈ S | Fn n z = 0} ∪ {z ∈ T | Fn n z = 0} := by
      rintro z ⟨h | h, h0⟩
      · exact Or.inl ⟨h, h0⟩
      · exact Or.inr ⟨h, h0⟩
    refine (encard_le_encard e).trans ((encard_union_le _ _).trans ?_)
    push_cast
    exact add_le_add h1 h2
  · intro a _
    by_cases ha : F a = 0
    · obtain ⟨k, W, hW, h⟩ := hz F univ a isOpen_univ (mem_univ a) hF.differentiableOn ha (hiso a ha)
      exact ⟨W, mem_nhdsWithin_of_mem_nhds hW, k, h Fn (fun n => (hFn n).differentiableOn)
        (locUnif_of_cont hF.continuous hc)⟩
    · have h1 := (hc a).eventually (isOpen_compl_singleton.mem_nhds ha)
      obtain ⟨pa, hpa, pb, hpb, h2⟩ := eventually_prod_iff.mp h1
      refine ⟨{z | pb z}, mem_nhdsWithin_of_mem_nhds hpb, 0, hpa.mono fun n hn => ?_⟩
      have : {z ∈ {z | pb z} | Fn n z = 0} = ∅ :=
        eq_empty_of_forall_notMem fun z hz' => h2 hn hz'.1 hz'.2
      rw [this]; simp

/-- Uniform zero counts for entire functions of one variable, a special case. -/
theorem zeros_compact_one (hz : LocalZeroCount) {f : ℂ → ℂ} {fn : ℕ → ℂ → ℂ}
    (hf : Differentiable ℂ f) (hfn : ∀ n, Differentiable ℂ (fn n))
    (hc : ∀ z, Tendsto (fun p : ℕ × ℂ => fn p.1 p.2) (atTop ×ˢ 𝓝 z) (𝓝 (f z)))
    (hne : ∃ z, f z ≠ 0) {C : Set ℂ} (hC : IsCompact C) :
    ∃ N : ℕ, ∀ᶠ n in atTop, {z ∈ C | fn n z = 0}.encard ≤ N := by
  obtain ⟨z₀, hz₀⟩ := hne
  have hiso : ∀ a, ∀ᶠ z in 𝓝[≠] a, f z ≠ 0 := fun a => by
    by_contra hcon
    have hfr : ∃ᶠ z in 𝓝[≠] a, f z = 0 := by
      rw [Filter.not_eventually] at hcon; exact hcon.mono fun z h => not_not.mp h
    exact hz₀ (((Complex.analyticOnNhd_univ_iff_differentiable).mpr hf).eqOn_zero_of_preconnected_of_frequently_eq_zero
      isPreconnected_univ (mem_univ a) hfr (mem_univ z₀))
  have hc' : ∀ z : ℂ × ℂ, Tendsto (fun p : ℕ × (ℂ × ℂ) => (fn p.1 p.2.1, p.2.2)) (atTop ×ˢ 𝓝 z)
      (𝓝 (f z.1, z.2)) := fun z => by
    have h1 : Tendsto (fun p : ℕ × (ℂ × ℂ) => (p.1, p.2.1)) (atTop ×ˢ 𝓝 z) (atTop ×ˢ 𝓝 z.1) :=
      tendsto_fst.prodMk ((continuous_fst.tendsto z).comp tendsto_snd)
    exact ((hc z.1).comp h1).prodMk_nhds ((continuous_snd.tendsto z).comp tendsto_snd)
  have hiso' : ∀ a : ℂ × ℂ, (f a.1, a.2) = (0 : ℂ × ℂ) →
      ∀ᶠ z : ℂ × ℂ in 𝓝[≠] a, (f z.1, z.2) ≠ (0 : ℂ × ℂ) := fun a ha => by
    have h1 := eventually_nhdsWithin_iff.mp (hiso a.1)
    refine eventually_nhdsWithin_iff.mpr ?_
    filter_upwards [(continuous_fst.tendsto a).eventually h1] with p hp hpa h0
    have h2 : f p.1 = 0 := congrArg Prod.fst h0
    have h3 : p.2 = 0 := congrArg Prod.snd h0
    have h5 : a.2 = 0 := congrArg Prod.snd ha
    by_cases h4 : p.1 = a.1
    · exact hpa (Prod.ext h4 (h3.trans h5.symm))
    · exact hp h4 h2
  obtain ⟨N, hN⟩ := zeros_compact hz (F := fun p => (f p.1, p.2)) (Fn := fun n p => (fn n p.1, p.2))
    (C := C ×ˢ {0}) (by fun_prop) (fun n => by have := hfn n; fun_prop) hc' hiso'
    (hC.prod isCompact_singleton)
  refine ⟨N, hN.mono fun n hn => le_trans ?_ hn⟩
  have hinj : Function.Injective fun z : ℂ => (z, (0 : ℂ)) := fun a b h => (Prod.mk.inj h).1
  rw [← hinj.encard_image]
  refine encard_le_encard ?_
  rintro _ ⟨z, ⟨hzC, h0⟩, rfl⟩
  exact ⟨⟨hzC, rfl⟩, Prod.ext h0 rfl⟩

end Count

end InfoTheory.PaperProofs.PolygonalGaussianSupport
