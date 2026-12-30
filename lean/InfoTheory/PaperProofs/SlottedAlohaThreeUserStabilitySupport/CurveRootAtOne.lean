import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveAnnulusSheet

/-! Selection at the one exceptional unit-circle point from the
stationary kernel's exact factorization and compactness. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3

noncomputable section

open Complex Filter Metric Set Topology

variable {P : Params3}

/-- At one, the two cleared kernel roots are exactly one and the
opposite-axis equilibrium value, including their possible coincidence. -/
theorem unitKernelFixedMap_one_iff (hB1 : P.Branch1) (law : ArrivalLaw) (y : ℂ) :
    P.unitKernelFixedMap law 1 y = y ↔ y = 1 ∨ y = (P.yEq law : ℂ) := by
  have hs3 : P.s3 < 1 := by linarith [P.s2_add_s3_lt_one, P.s2_pos]
  have hlam3 : (P.lam3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.hlam3_pos.ne'
  apply (sub_eq_zero : P.unitKernelFixedMap law 1 y - y = 0 ↔
    P.unitKernelFixedMap law 1 y = y).symm.trans
  cases law
  · have hs : (1 : ℂ) - P.s3 ≠ 0 := by exact_mod_cast (sub_pos.mpr hs3).ne'
    have hfac : P.unitKernelFixedMap .bernoulli 1 y - y =
        ((P.lam3 : ℂ) * (1 - (P.s3 : ℂ))) * (y - 1) * (y - (P.yEq .bernoulli : ℂ)) := by
      simp only [unitKernelFixedMap, arrivalPGF, yEq, div_one, Complex.ofReal_div,
        Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, mul_one, sub_add_cancel]
      field_simp [hlam3, hs] <;> ring
    rw [hfac, mul_eq_zero, mul_eq_zero,
      or_iff_right (mul_ne_zero hlam3 hs), sub_eq_zero, sub_eq_zero]
  · have hp : (1 : ℂ) + P.lam3 ≠ 0 := by
      exact_mod_cast (show 1 + P.lam3 ≠ 0 by linarith [P.hlam3_pos])
    have hfac : P.unitKernelFixedMap .geometric 1 y - y =
        ((P.lam3 : ℂ) / (1 + (P.lam3 : ℂ))) * (y - 1) * (y - (P.yEq .geometric : ℂ)) := by
      simp only [unitKernelFixedMap, arrivalPGF, yEq, div_one, Complex.ofReal_div,
        Complex.ofReal_add, Complex.ofReal_one, sub_self, mul_zero, add_zero, inv_one,
        mul_one, one_mul, sub_add_cancel]
      field_simp [hlam3, hp] <;> ring
    rw [hfac, mul_eq_zero, mul_eq_zero,
      or_iff_right (div_ne_zero hlam3 hp), sub_eq_zero, sub_eq_zero]

private theorem fixedMap_continuousAt_one (law : ArrivalLaw) (t : ℂ) :
    ContinuousAt (fun z : ℂ × ℂ => P.unitKernelFixedMap law z.1 z.2) ((1 : ℂ), t) := by
  have h1 : ((1 : ℂ), t).1 ≠ 0 := one_ne_zero
  have hden2 : (1 : ℂ) + (P.lam2 : ℂ) * (1 - ((1 : ℂ), t).1) ≠ 0 := by simp
  have hden3 : ((1 + P.lam3 : ℝ) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (by linarith [P.hlam3_pos])
  cases law <;> dsimp only [unitKernelFixedMap, arrivalPGF] <;>
    fun_prop (disch := first | assumption | norm_num)

private theorem fixedMap_one_coeffs (law : ArrivalLaw) :
    ∃ a b c : ℂ, a ≠ 0 ∧ c / a = (P.yEq law : ℂ) ∧
      ∀ y : ℂ, a * y ^ 2 + b * y + c = P.unitKernelFixedMap law 1 y := by
  have hs3 : P.s3 < 1 := by linarith [P.s2_add_s3_lt_one, P.s2_pos]
  have hlam3 : (P.lam3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.hlam3_pos.ne'
  cases law
  · let a : ℂ := (P.lam3 : ℂ) * (1 - (P.s3 : ℂ))
    let b : ℂ := (1 - (P.lam3 : ℂ)) * (1 - (P.s3 : ℂ)) + (P.lam3 : ℂ) * (P.s3 : ℂ)
    let c : ℂ := (1 - (P.lam3 : ℂ)) * (P.s3 : ℂ)
    have hs : (1 : ℂ) - P.s3 ≠ 0 := by exact_mod_cast (sub_pos.mpr hs3).ne'
    refine ⟨a, b, c, mul_ne_zero hlam3 hs, ?_, ?_⟩
    · simp only [a, c, yEq, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub,
        Complex.ofReal_one]
      ring
    · intro y
      simp only [a, b, c, unitKernelFixedMap, arrivalPGF, div_one, mul_one, sub_add_cancel]
      ring
  · let d : ℂ := ((1 + P.lam3 : ℝ) : ℂ)
    have hd : d ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [P.hlam3_pos])
    refine ⟨(P.lam3 : ℂ) / d, (1 - (P.s3 : ℂ)) / d, (P.s3 : ℂ) / d,
      div_ne_zero hlam3 hd, ?_, ?_⟩
    · simp only [yEq, Complex.ofReal_div]
      field_simp [hlam3, hd]
    · intro y
      simp only [unitKernelFixedMap, arrivalPGF, div_one, sub_self, mul_zero, add_zero,
        inv_one, mul_one, one_mul, sub_add_cancel, d, div_eq_mul_inv]
      ring

set_option maxHeartbeats 400000 in
/-- The exterior holomorphic root tends to the smaller nonnegative root
at one. The critical double root is included. -/
theorem lemma1_annulus_selected_root_tendsto_at_one (hB1 : P.Branch1) (law : ArrivalLaw) :
    Tendsto (unitKernelSelectedRoot hB1 law)
      (𝓝[{x : ℂ | 1 ≤ ‖x‖ ∧ x ≠ 1 ∧ ‖x‖ < P.xEq law}] 1)
      (𝓝 (if P.s3 < P.lam3 then (P.yEq law : ℂ) else 1)) := by
  classical
  let S : Set ℂ := {x : ℂ | 1 ≤ ‖x‖ ∧ x ≠ 1 ∧ ‖x‖ < P.xEq law}
  let f := unitKernelSelectedRoot hB1 law
  let q := P.unitKernelFixedMap law
  let c : ℂ → ℂ := fun z => q z 0
  let b : ℂ → ℂ := fun z => (q z 1 - q z (-1)) / 2
  let a : ℂ → ℂ := fun z => (q z 1 + q z (-1)) / 2 - q z 0
  have hf (x : ℂ) (hx : x ∈ S) : ‖f x‖ < 1 ∧ q x (f x) = f x :=
    (lemma1_annulus_selected_root_holomorphic hB1 law hx.1 hx.2.1 hx.2.2).2
  have hX : Tendsto (fun x : ℂ => x) (𝓝[S] (1 : ℂ)) (𝓝 1) := nhdsWithin_le_nhds
  have coeff_eq (x A B C : ℂ) (h : ∀ y : ℂ, A * y ^ 2 + B * y + C = q x y) :
      a x = A ∧ b x = B ∧ c x = C := by
    have h0 := h 0
    have h1 := h 1
    have hm := h (-1)
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [a]
      linear_combination (-1/2 : ℂ) * h1 + (-1/2 : ℂ) * hm + h0
    · dsimp only [b]
      linear_combination (-1/2 : ℂ) * h1 + (1/2 : ℂ) * hm
    · dsimp only [c]
      linear_combination -h0
  have hcoeff (x : ℂ) (hx : x ∈ S) :
      (∀ y : ℂ, a x * y ^ 2 + b x * y + c x = q x y) ∧ ‖a x‖ + ‖b x‖ + ‖c x‖ < 1 := by
    have hnorm :
        ‖arrivalPGF law P.lam2 x‖ *
          (‖1 - (P.s2 : ℂ) - (P.s3 : ℂ) + (P.s2 : ℂ) / x‖ + P.s3) < 1 := by
      rcases eq_or_lt_of_le hx.1 with h | h
      · exact unit_kernel_norm_bound_on_circle hB1 law h.symm hx.2.1
      · exact unit_kernel_norm_bound_on_annulus hB1 law h hx.2.2
    obtain ⟨A, B, C, hF, hn⟩ := unitKernel_quadratic_of_norm_bound hB1 law hnorm
    obtain ⟨ha, hb, hc⟩ := coeff_eq x A B C hF
    simpa only [ha, hb, hc] using And.intro hF hn
  change Tendsto f (𝓝[S] 1) _
  apply (isCompact_closedBall (0 : ℂ) 1).tendsto_nhds_of_unique_mapClusterPt
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact mem_closedBall_zero_iff.mpr (hf x hx).1.le
  intro t ht htclus
  let G : ℂ → ℂ × ℂ := fun x => (x, f x)
  have hpair : MapClusterPt ((1 : ℂ), t) (𝓝[S] (1 : ℂ)) G := by
    apply mapClusterPt_iff_frequently.mpr
    intro U hU
    rw [nhds_prod_eq] at hU
    obtain ⟨V, hV, W, hW, hVW⟩ := Filter.mem_prod_iff.mp hU
    have he := htclus.frequently (show ∀ᶠ w in 𝓝 t, w ∈ W from hW)
    exact (he.and_eventually (hX hV)).mono fun x hx => hVW ⟨hx.2, hx.1⟩
  let K : ℂ × ℂ → ℂ := fun z => q z.1 z.2 - z.2
  have hK : ContinuousAt K ((1 : ℂ), t) := (fixedMap_continuousAt_one law t).sub continuous_snd.continuousAt
  have hzero : ∀ᶠ x in 𝓝[S] (1 : ℂ), (K ∘ G) x ∈ ({0} : Set ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact mem_singleton_iff.mpr (sub_eq_zero.mpr (hf x hx).2)
  have hcl : MapClusterPt (K (1, t)) (𝓝[S] (1 : ℂ)) (K ∘ G) :=
    hpair.continuousAt_comp hK
  have hm : K (1, t) ∈ ({0} : Set ℂ) := isClosed_singleton.mem_of_mapClusterPt hcl hzero
  have hroot : q 1 t = t := sub_eq_zero.mp (mem_singleton_iff.mp hm)
  by_cases hload : P.s3 < P.lam3
  · rw [if_pos hload]
    rcases (unitKernelFixedMap_one_iff hB1 law t).mp hroot with ht1 | h
    · exfalso
      have hpair1 : MapClusterPt ((1 : ℂ), (1 : ℂ)) (𝓝[S] (1 : ℂ)) G := by
        simpa only [ht1] using hpair
      obtain ⟨A, B, C, hA, hratio, hABC⟩ := fixedMap_one_coeffs (P := P) law
      obtain ⟨ha, -, hc⟩ := coeff_eq 1 A B C hABC
      let g : ℂ × ℂ → ℂ := fun z => c z.1 / (a z.1 * z.2)
      have hQ (y : ℂ) : ContinuousAt (fun z => q z y) 1 := by
        have harg : ContinuousAt (fun z : ℂ => (z, y)) (1 : ℂ) :=
          (Continuous.prodMk_left y).continuousAt
        exact (fixedMap_continuousAt_one (P := P) law y).comp
          (f := fun z : ℂ => (z, y)) (x := 1) harg
      have haC : ContinuousAt a 1 := by dsimp only [a]; fun_prop
      have hcC : ContinuousAt c 1 := hQ 0
      have hfst : ContinuousAt (Prod.fst : ℂ × ℂ → ℂ) ((1 : ℂ), (1 : ℂ)) :=
        continuous_fst.continuousAt
      have hsnd : ContinuousAt (Prod.snd : ℂ × ℂ → ℂ) ((1 : ℂ), (1 : ℂ)) :=
        continuous_snd.continuousAt
      have haP : ContinuousAt (fun z : ℂ × ℂ => a z.1) ((1 : ℂ), (1 : ℂ)) :=
        haC.comp (f := Prod.fst) (x := (1, 1)) hfst
      have hcP : ContinuousAt (fun z : ℂ × ℂ => c z.1) ((1 : ℂ), (1 : ℂ)) :=
        hcC.comp (f := Prod.fst) (x := (1, 1)) hfst
      have haNe : a 1 ≠ 0 := by rwa [ha]
      have hg : ContinuousAt g ((1 : ℂ), (1 : ℂ)) :=
        hcP.div (haP.mul hsnd) (mul_ne_zero haNe one_ne_zero)
      have hg1 : g (1, 1) = (P.yEq law : ℂ) := by simpa [g, ha, hc] using hratio
      have hyEq0 := yEq_pos hB1 law
      have hyEq1 := (yEq_lt_one_iff hB1 law).2 hload
      have hgn : ‖g (1, 1)‖ < 1 := by
        rw [hg1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hyEq0]
        exact hyEq1
      have hgne : g (1, 1) ≠ (1 : ℂ) := by
        intro hz
        rw [hz, norm_one] at hgn
        exact (lt_irrefl _) hgn
      have hxA : ∀ᶠ z in 𝓝 ((1 : ℂ), (1 : ℂ)), a z.1 ≠ 0 := by
        exact haP.eventually_ne haNe
      have hxY : ∀ᶠ z in 𝓝 ((1 : ℂ), (1 : ℂ)), z.2 ≠ 0 :=
        continuous_snd.continuousAt.eventually_ne one_ne_zero
      have hltG := hg.norm.eventually_lt continuousAt_const hgn
      have hneG := (hg.sub continuous_snd.continuousAt).eventually_ne (sub_ne_zero.mpr hgne)
      have hnear : ∀ᶠ z in 𝓝 ((1 : ℂ), (1 : ℂ)),
          a z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ ‖g z‖ < 1 ∧ g z - z.2 ≠ 0 := by
        filter_upwards [hxA, hxY, hltG, hneG] with z h1 h2 h3 h4
        exact ⟨h1, h2, h3, h4⟩
      obtain ⟨x, ⟨ha0, hy0, hwN, hwne⟩, hx⟩ :=
        ((hpair1.frequently hnear).and_eventually self_mem_nhdsWithin).exists
      let y := f x
      let w := g (G x)
      have hProd : a x * y * w = c x := by
        change a x * y * (c x / (a x * y)) = c x
        exact mul_div_cancel₀ _ (mul_ne_zero ha0 hy0)
      have hyF := ((hcoeff x hx).1 y).trans (hf x hx).2
      have hSum : a x * y + a x * w + b x - 1 = 0 := by
        apply (mul_eq_zero.mp ?_).resolve_left hy0
        linear_combination hyF + hProd
      have hwF : a x * w ^ 2 + b x * w + c x = w := by
        linear_combination w * hSum - hProd
      obtain ⟨v, _, hu⟩ := quadratic_unique_unit_fixed_point (a x) (b x) (c x) (hcoeff x hx).2
      have heq : w = y := (hu _ ⟨hwN, hwF⟩).trans (hu _ ⟨(hf x hx).1, hyF⟩).symm
      exact hwne (sub_eq_zero.mpr heq)
    · exact h
  · rw [if_neg hload]
    have hye : 1 ≤ P.yEq law := le_of_not_gt fun ht => hload ((yEq_lt_one_iff hB1 law).1 ht)
    rcases (unitKernelFixedMap_one_iff hB1 law t).mp hroot with h | h
    · exact h
    · have htN := mem_closedBall_zero_iff.mp ht
      rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hye)] at htN
      rw [h, le_antisymm htN hye, Complex.ofReal_one]

open Lean Elab Command in
run_cmd do
  for n in [``unitKernelFixedMap_one_iff, ``lemma1_annulus_selected_root_tendsto_at_one] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3
