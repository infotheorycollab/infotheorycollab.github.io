import InfoTheory.PaperProofs.KneserGraphSplittingDeficitSupport.Defs
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Appendix A: the Füredi–Kahn–Seymour star-relaxation bound

For a finite `k`-uniform hypergraph (edges indexed by `ι`, edge sets `edge i ⊆ α` of size
`k ≥ 1`) and nonnegative weights `w`, every fractional matching `y` satisfies

`∑_{e ∈ E} y_e w_e ≤ (k - 1 + 1/k) · ∑_{e ∈ M} w_e`

for some matching `M ⊆ E`.  The proof is the local-ratio induction of Chan and Lau, with an
extreme-point maximizer supplied by the Krein–Milman lemma and the tight-constraint count
supplied by rank–nullity.
-/

open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.KneserGraphSplittingDeficit

section FKS

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
variable (edge : ι → Finset α)

/-- The fractional load `∑_{e ∈ E, v ∈ e} z_e` of the vertex `v`. -/
def load (E : Finset ι) (z : ι → ℝ) (v : α) : ℝ := ∑ e ∈ E.filter (fun e => v ∈ edge e), z e

/-- `M` is a matching: distinct edges of `M` are disjoint. -/
def IsMatching (M : Finset ι) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint (edge e) (edge f)

/-- The star polytope of the sub-hypergraph `E`, with vectors supported on `E`. -/
def starPoly (E : Finset ι) : Set (ι → ℝ) :=
  {z | (∀ e, e ∉ E → z e = 0) ∧ (∀ e, 0 ≤ z e) ∧ ∀ v, load edge E z v ≤ 1}

variable {edge}

theorem load_add_smul (E : Finset ι) (z d : ι → ℝ) (ε : ℝ) (v : α) :
    load edge E (fun e => z e + ε * d e) v = load edge E z v + ε * load edge E d v := by
  unfold load; rw [Finset.sum_add_distrib, Finset.mul_sum]

theorem load_mono {E E' : Finset ι} (h : E' ⊆ E) {z : ι → ℝ} (hz : ∀ e, 0 ≤ z e) (v : α) :
    load edge E' z v ≤ load edge E z v :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ h)
    (fun e _ _ => hz e)

theorem le_load {E : Finset ι} {z : ι → ℝ} (hz : ∀ e, 0 ≤ z e) {e : ι} (he : e ∈ E) {v : α}
    (hv : v ∈ edge e) : z e ≤ load edge E z v :=
  Finset.single_le_sum (f := z) (fun e _ => hz e) (Finset.mem_filter.2 ⟨he, hv⟩)

theorem isClosed_starPoly (E : Finset ι) : IsClosed (starPoly edge E) := by
  have h1 : {z : ι → ℝ | ∀ e, e ∉ E → z e = 0} = ⋂ e ∈ (↑E : Set ι)ᶜ, {z | z e = 0} := by
    ext z; simp
  have h2 : {z : ι → ℝ | ∀ e, 0 ≤ z e} = ⋂ e, {z | 0 ≤ z e} := by ext z; simp
  have h3 : {z : ι → ℝ | ∀ v, load edge E z v ≤ 1} = ⋂ v, {z | load edge E z v ≤ 1} := by
    ext z; simp
  have : starPoly edge E = {z : ι → ℝ | ∀ e, e ∉ E → z e = 0} ∩
      ({z : ι → ℝ | ∀ e, 0 ≤ z e} ∩ {z : ι → ℝ | ∀ v, load edge E z v ≤ 1}) := by
    ext z; simp [starPoly]
  rw [this, h1, h2, h3]
  refine IsClosed.inter (isClosed_biInter fun e _ => isClosed_eq (continuous_apply e)
    continuous_const) (IsClosed.inter (isClosed_iInter fun e => isClosed_le continuous_const
    (continuous_apply e)) (isClosed_iInter fun v => isClosed_le ?_ continuous_const))
  unfold load
  exact continuous_finsetSum _ fun e _ => continuous_apply e

theorem isCompact_starPoly {k : ℕ} (hk : 1 ≤ k) (hcard : ∀ i, (edge i).card = k)
    (E : Finset ι) : IsCompact (starPoly edge E) := by
  refine (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)).of_isClosed_subset
    (isClosed_starPoly E) ?_
  intro z hz
  refine ⟨fun e => hz.2.1 e, fun e => ?_⟩
  by_cases he : e ∈ E
  · obtain ⟨v, hv⟩ : (edge e).Nonempty := Finset.card_pos.1 (by rw [hcard]; omega)
    exact (le_load hz.2.1 he hv).trans (hz.2.2 v)
  · simp [hz.1 e he]

/-- A maximizer of `∑_{e ∈ E} z_e w_e` over a compact set can be taken extreme. -/
theorem exists_extreme_maximizer {P : Set (ι → ℝ)} (hc : IsCompact P) (hne : P.Nonempty)
    (E : Finset ι) (w : ι → ℝ) :
    ∃ z ∈ P.extremePoints ℝ, ∀ z' ∈ P, ∑ e ∈ E, z' e * w e ≤ ∑ e ∈ E, z e * w e := by
  set f : (ι → ℝ) → ℝ := fun z => ∑ e ∈ E, z e * w e with hf
  have hfc : Continuous f := continuous_finsetSum _ fun e _ =>
    (continuous_apply e).mul continuous_const
  obtain ⟨z0, hz0, hmax⟩ := hc.exists_isMaxOn hne hfc.continuousOn
  set F := P ∩ {z | f z = f z0}
  have hFc : IsCompact F := hc.inter_right (isClosed_eq hfc continuous_const)
  have hFne : F.Nonempty := ⟨z0, hz0, rfl⟩
  have hext : IsExtreme ℝ P F := by
    refine ⟨Set.inter_subset_left, fun x1 hx1 x2 hx2 x hx hseg => ?_⟩
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hseg
    have hlin : f (a • x1 + b • x2) = a * f x1 + b * f x2 := by
      simp only [hf, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ => by ring
    have h1 : f x1 ≤ f z0 := hmax hx1
    have h2 : f x2 ≤ f z0 := hmax hx2
    have hx' : f (a • x1 + b • x2) = f z0 := hx.2
    rw [hlin] at hx'
    have hsum : a * (f z0 - f x1) + b * (f z0 - f x2) = 0 := by
      have : a * f z0 + b * f z0 = f z0 := by rw [← add_mul, hab, one_mul]
      linarith
    have t1 : 0 ≤ a * (f z0 - f x1) := mul_nonneg ha.le (by linarith)
    have t2 : 0 ≤ b * (f z0 - f x2) := mul_nonneg hb.le (by linarith)
    have u1 : a * (f z0 - f x1) = 0 := by linarith
    have u2 : b * (f z0 - f x2) = 0 := by linarith
    have e1 : f x1 = f z0 := by
      rcases mul_eq_zero.1 u1 with h | h
      · exact absurd h ha.ne'
      · linarith
    have e2 : f x2 = f z0 := by
      rcases mul_eq_zero.1 u2 with h | h
      · exact absurd h hb.ne'
      · linarith
    exact ⟨hx1, e1⟩
  obtain ⟨z, hz⟩ := hFc.extremePoints_nonempty hFne
  refine ⟨z, hext.extremePoints_subset_extremePoints hz, fun z' hz' => ?_⟩
  have hzF : z ∈ F := hz.1
  change f z' ≤ f z
  rw [hzF.2]; exact hmax hz'

/-- At an extreme point of the star polytope with full support on `E`, at least `|E|`
vertex constraints are tight. -/
theorem card_le_tight {E : Finset ι} {z : ι → ℝ} (hz : z ∈ (starPoly edge E).extremePoints ℝ)
    (hpos : ∀ e ∈ E, 0 < z e) :
    E.card ≤ (Finset.univ.filter fun v => load edge E z v = 1).card := by
  classical
  set T := Finset.univ.filter fun v => load edge E z v = 1
  by_contra hlt
  push Not at hlt
  -- a nonzero kernel vector of the tight incidence map
  let L : ({e // e ∈ E} → ℝ) →ₗ[ℝ] ({v // v ∈ T} → ℝ) :=
    { toFun := fun c v => ∑ e : {e // e ∈ E}, if v.1 ∈ edge e.1 then c e else 0
      map_add' := fun c c' => by
        ext v; simp only [Pi.add_apply]; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
      map_smul' := fun r c => by
        ext v; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun e _ => by split_ifs <;> simp }
  have hrank : Module.finrank ℝ ({v // v ∈ T} → ℝ) < Module.finrank ℝ ({e // e ∈ E} → ℝ) := by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]; exact hlt
  obtain ⟨c, hcker, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := L) hrank)
  let d : ι → ℝ := fun i => if h : i ∈ E then c ⟨i, h⟩ else 0
  have hd0 : d ≠ 0 := by
    intro h
    apply hc0
    ext ⟨i, hi⟩
    have := congrFun h i
    simpa [d, hi] using this
  have hloadd : ∀ v, load edge E d v = ∑ e : {e // e ∈ E}, if v ∈ edge e.1 then c e else 0 := by
    intro v
    unfold load
    rw [Finset.sum_filter, ← Finset.sum_coe_sort E]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp [d, e.2]
  have htight : ∀ v ∈ T, load edge E d v = 0 := by
    intro v hv
    rw [hloadd]
    have := congrFun (LinearMap.mem_ker.1 hcker) ⟨v, hv⟩
    simpa [L] using this
  -- a small step keeps both perturbations feasible
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), (∀ e ∈ E, ε * |d e| < z e) ∧
      ∀ v ∈ Finset.univ.filter (fun v => v ∉ T), ε * |load edge E d v| < 1 - load edge E z v := by
    refine Filter.Eventually.and ((Filter.eventually_all_finset E).2 fun e he => ?_)
      ((Filter.eventually_all_finset _).2 fun v hv => ?_)
    · have ht : Filter.Tendsto (fun ε : ℝ => ε * |d e|) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_id.mul continuous_const).tendsto (0 : ℝ) (f := fun ε : ℝ => ε * |d e|)
      exact ht.eventually (gt_mem_nhds (hpos e he))
    · have hvT : v ∉ T := (Finset.mem_filter.1 hv).2
      have hlt1 : load edge E z v < 1 := lt_of_le_of_ne (hz.1.2.2 v)
        (fun h => hvT (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
      have ht : Filter.Tendsto (fun ε : ℝ => ε * |load edge E d v|) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_id.mul continuous_const).tendsto (0 : ℝ)
          (f := fun ε : ℝ => ε * |load edge E d v|)
      exact ht.eventually (gt_mem_nhds (by linarith))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set ε := δ / 2 with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨hεz, hεl⟩ := hball (y := ε) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε]; linarith)
  have hmem : ∀ s : ℝ, |s| = 1 → (fun e => z e + (s * ε) * d e) ∈ starPoly edge E := by
    intro s hs
    have hsε : |s * ε| = ε := by rw [abs_mul, hs, one_mul, abs_of_pos hε]
    refine ⟨fun e he => ?_, fun e => ?_, fun v => ?_⟩
    · simp [hz.1.1 e he, d, he]
    · by_cases he : e ∈ E
      · have h1 := hεz e he
        have h2 : |(s * ε) * d e| = ε * |d e| := by rw [abs_mul, hsε]
        have h3 := neg_abs_le ((s * ε) * d e)
        linarith
      · simp [hz.1.1 e he, d, he]
    · rw [load_add_smul]
      by_cases hv : v ∈ T
      · rw [htight v hv, mul_zero, add_zero]; exact hz.1.2.2 v
      · have h1 := hεl v (Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩)
        have h2 : |(s * ε) * load edge E d v| = ε * |load edge E d v| := by rw [abs_mul, hsε]
        have h3 := le_abs_self ((s * ε) * load edge E d v)
        linarith
  have hp := hmem 1 (by simp)
  have hm := hmem (-1) (by simp)
  have hseg : z ∈ openSegment ℝ (fun e => z e + (1 * ε) * d e) (fun e => z e + (-1 * ε) * d e) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
      ext e; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring⟩
  have heq := ((mem_extremePoints.1 hz).2 _ hp _ hm hseg).1
  apply hd0
  ext e
  have := congrFun heq e
  have : ε * d e = 0 := by linarith
  simpa [hε.ne'] using this

theorem sum_inter_card_eq {E : Finset ι} (z : ι → ℝ) (S : Finset α) :
    ∑ v ∈ S, load edge E z v = ∑ e ∈ E, z e * ((edge e ∩ S).card : ℝ) := by
  unfold load
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_comm, Finset.inter_comm]

/-- **Füredi–Kahn–Seymour, via the local-ratio proof (Appendix A).** -/
theorem fks_local_ratio {k : ℕ} (hk : 1 ≤ k) (hcard : ∀ i, (edge i).card = k) :
    ∀ (E : Finset ι) (w y : ι → ℝ), (∀ e, 0 ≤ w e) → (∀ e, 0 ≤ y e) →
      (∀ v, load edge E y v ≤ 1) →
      ∃ M ⊆ E, IsMatching edge M ∧
        ∑ e ∈ E, y e * w e ≤ ((k : ℝ) - 1 + 1 / k) * ∑ e ∈ M, w e := by
  classical
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set αk : ℝ := (k : ℝ) - 1 + 1 / k with hαk
  have hαpos : 0 ≤ αk := by
    have : (0 : ℝ) ≤ 1 / k := by positivity
    linarith
  intro E
  induction hE : E.card using Nat.strong_induction_on generalizing E with
  | _ m ih =>
  intro w y hw hy hload
  rcases E.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, Finset.empty_subset _, fun e he => by simp at he, by simp⟩
  -- extreme maximizer
  set y' : ι → ℝ := fun e => if e ∈ E then y e else 0
  have hy' : y' ∈ starPoly edge E := by
    refine ⟨fun e he => by simp [y', he], fun e => by by_cases he : e ∈ E <;> simp [y', he, hy e],
      fun v => ?_⟩
    have : load edge E y' v = load edge E y v := by
      unfold load; exact Finset.sum_congr rfl fun e he => by
        simp [y', (Finset.mem_filter.1 he).1]
    rw [this]; exact hload v
  obtain ⟨z, hzext, hzmax⟩ := exists_extreme_maximizer (isCompact_starPoly hk hcard E)
    ⟨y', hy'⟩ E w
  have hzP : z ∈ starPoly edge E := hzext.1
  have hyz : ∑ e ∈ E, y e * w e ≤ ∑ e ∈ E, z e * w e := by
    have h := hzmax y' hy'
    have : ∑ e ∈ E, y' e * w e = ∑ e ∈ E, y e * w e :=
      Finset.sum_congr rfl fun e he => by simp [y', he]
    linarith
  suffices hsuff : ∃ M ⊆ E, IsMatching edge M ∧ ∑ e ∈ E, z e * w e ≤ αk * ∑ e ∈ M, w e by
    obtain ⟨M, hM, hmat, hb⟩ := hsuff
    exact ⟨M, hM, hmat, hyz.trans hb⟩
  by_cases hdeg : ∃ e0 ∈ E, z e0 = 0 ∨ w e0 = 0
  · -- delete a useless edge
    obtain ⟨e0, he0, h0⟩ := hdeg
    have hlt : (E.erase e0).card < m := by
      have := Finset.card_pos.2 ⟨e0, he0⟩
      rw [Finset.card_erase_of_mem he0]; omega
    obtain ⟨M, hM, hmat, hb⟩ := ih _ hlt (E.erase e0) rfl w z hw hzP.2.1
      (fun v => (load_mono (Finset.erase_subset e0 E) hzP.2.1 v).trans (hzP.2.2 v))
    refine ⟨M, hM.trans (Finset.erase_subset e0 E), hmat, ?_⟩
    rw [← Finset.add_sum_erase E _ he0]
    rcases h0 with h0 | h0 <;> simp [h0, hb]
  push Not at hdeg
  have hzpos : ∀ e ∈ E, 0 < z e := fun e he =>
    lt_of_le_of_ne (hzP.2.1 e) (fun h => (hdeg e he).1 h.symm)
  have hwpos : ∀ e ∈ E, 0 < w e := fun e he =>
    lt_of_le_of_ne (hw e) (fun h => (hdeg e he).2 h.symm)
  -- an edge of large value
  have hbig : ∃ e0 ∈ E, 1 / (k : ℝ) ≤ z e0 := by
    by_contra hcon
    push Not at hcon
    set T := Finset.univ.filter fun v => load edge E z v = 1
    have hcardT := card_le_tight hzext hzpos
    have hsumT : (T.card : ℝ) = ∑ v ∈ T, load edge E z v := by
      rw [Finset.sum_congr rfl fun v hv => (Finset.mem_filter.1 hv).2, Finset.sum_const,
        nsmul_eq_mul, mul_one]
    have hle : ∑ v ∈ T, load edge E z v ≤ ∑ e ∈ E, z e * k := by
      rw [sum_inter_card_eq]
      refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (hzP.2.1 e)
      have := Finset.card_le_card (Finset.inter_subset_left (s₁ := edge e) (s₂ := T))
      rw [hcard] at this; exact_mod_cast this
    have hlt : ∑ e ∈ E, z e * k < ∑ _e ∈ E, (1 : ℝ) := by
      refine Finset.sum_lt_sum_of_nonempty hne fun e he => ?_
      have := hcon e he
      have hk0 : (0 : ℝ) < k := by linarith
      rw [lt_div_iff₀ hk0] at this; linarith
    have hcardR : (E.card : ℝ) ≤ T.card := by exact_mod_cast hcardT
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hlt
    linarith
  obtain ⟨e0, he0, hz0⟩ := hbig
  set N := E.filter fun e => ¬ Disjoint (edge e) (edge e0)
  have he0N : e0 ∈ N := by
    refine Finset.mem_filter.2 ⟨he0, fun h => ?_⟩
    rw [disjoint_self, Finset.bot_eq_empty] at h
    have h2 := hcard e0
    rw [h, Finset.card_empty] at h2
    omega
  have hNE : N ⊆ E := Finset.filter_subset _ _
  -- the neighbourhood carries fractional mass at most `αk`
  have hNmass : ∑ e ∈ N, z e ≤ αk := by
    have hstar : ∑ v ∈ edge e0, load edge E z v ≤ k := by
      calc ∑ v ∈ edge e0, load edge E z v ≤ ∑ _v ∈ edge e0, (1 : ℝ) :=
            Finset.sum_le_sum fun v _ => hzP.2.2 v
        _ = k := by simp [hcard]
    rw [sum_inter_card_eq] at hstar
    set c : ι → ℝ := fun e => ((edge e ∩ edge e0).card : ℝ)
    have hc0 : c e0 = k := by simp [c, hcard]
    have hc1 : ∀ e ∈ N, 1 ≤ c e := by
      intro e he
      have hne' := (Finset.mem_filter.1 he).2
      rw [Finset.not_disjoint_iff_nonempty_inter] at hne'
      show (1 : ℝ) ≤ ((edge e ∩ edge e0).card : ℝ)
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Finset.card_pos.2 hne').ne'
    have hA : ∑ e ∈ N, z e * c e = z e0 * c e0 + ∑ e ∈ N.erase e0, z e * c e :=
      (Finset.add_sum_erase N _ he0N).symm
    have hB : ∑ e ∈ N, z e = z e0 + ∑ e ∈ N.erase e0, z e :=
      (Finset.add_sum_erase N _ he0N).symm
    have hC : ∑ e ∈ N.erase e0, z e ≤ ∑ e ∈ N.erase e0, z e * c e :=
      Finset.sum_le_sum fun e he => by
        have := hc1 e (Finset.mem_of_mem_erase he)
        nlinarith [hzP.2.1 e]
    have hD : ∑ e ∈ N, z e * c e ≤ ∑ e ∈ E, z e * c e :=
      Finset.sum_le_sum_of_subset_of_nonneg hNE fun e _ _ =>
        mul_nonneg (hzP.2.1 e) (by positivity)
    have hsplit : ∑ e ∈ N, z e + (k - 1) * z e0 ≤ ∑ e ∈ E, z e * c e := by
      rw [hc0] at hA; nlinarith
    have hk0 : (0 : ℝ) < k := by linarith
    have h1 : (k - 1) * (1 / k) ≤ (k - 1) * z e0 :=
      mul_le_mul_of_nonneg_left hz0 (by linarith)
    have h2 : (k - 1) * (1 / (k : ℝ)) = 1 - 1 / k := by field_simp
    rw [hαk]; linarith
  -- local-ratio step
  set δ := w e0
  have hδ : 0 < δ := hwpos e0 he0
  set w2 : ι → ℝ := fun e => w e - (if e ∈ N then δ else 0)
  set E' := E.filter fun e => 0 < w2 e
  have he0E' : e0 ∉ E' := by
    simp [E', w2, he0N, δ]
  have hE'E : E' ⊆ E := Finset.filter_subset _ _
  have hE'lt : E'.card < m := by
    rw [← hE]
    exact Finset.card_lt_card ⟨hE'E, fun h => he0E' (h he0)⟩
  set w2p : ι → ℝ := fun e => max (w2 e) 0
  obtain ⟨M', hM', hmat', hb'⟩ := ih _ hE'lt E' rfl w2p z (fun e => le_max_right _ _)
    hzP.2.1 (fun v => (load_mono hE'E hzP.2.1 v).trans (hzP.2.2 v))
  have hw2p_eq : ∀ e ∈ E', w2p e = w2 e := fun e he =>
    max_eq_left (Finset.mem_filter.1 he).2.le
  have hsplitw : ∑ e ∈ E, z e * w2 e ≤ ∑ e ∈ E', z e * w2p e := by
    rw [← Finset.sum_filter_add_sum_filter_not E (fun e => 0 < w2 e)]
    have hneg : ∑ e ∈ E.filter (fun e => ¬ 0 < w2 e), z e * w2 e ≤ 0 :=
      Finset.sum_nonpos fun e he => mul_nonpos_of_nonneg_of_nonpos (hzP.2.1 e)
        (not_lt.1 (Finset.mem_filter.1 he).2)
    have hpos' : ∑ e ∈ E.filter (fun e => 0 < w2 e), z e * w2 e =
        ∑ e ∈ E', z e * w2p e := Finset.sum_congr rfl fun e he => by rw [hw2p_eq e he]
    linarith
  have hdecomp : ∑ e ∈ E, z e * w e = ∑ e ∈ E, z e * w2 e + δ * ∑ e ∈ N, z e := by
    have : ∀ e, z e * w e = z e * w2 e + δ * (if e ∈ N then z e else 0) := by
      intro e; simp only [w2]; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun e _ => this e, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hNE]
  have hmain : ∑ e ∈ E, z e * w e ≤ αk * (∑ e ∈ M', w2p e + δ) := by
    rw [hdecomp, mul_add]
    have := mul_le_mul_of_nonneg_left hNmass hδ.le
    nlinarith
  by_cases hhit : ∃ e ∈ M', e ∈ N
  · obtain ⟨e1, he1M, he1N⟩ := hhit
    refine ⟨M', hM'.trans hE'E, hmat', hmain.trans ?_⟩
    apply mul_le_mul_of_nonneg_left _ hαpos
    have hw_eq : ∀ e ∈ M', w e = w2p e + (if e ∈ N then δ else 0) := by
      intro e he; rw [hw2p_eq e (hM' he)]; simp only [w2]; ring
    rw [Finset.sum_congr rfl hw_eq, Finset.sum_add_distrib]
    have : δ ≤ ∑ e ∈ M', (if e ∈ N then δ else 0) := by
      have := Finset.single_le_sum (f := fun e => if e ∈ N then δ else 0)
        (fun e _ => by split_ifs <;> linarith) he1M
      simpa [he1N] using this
    linarith
  · push Not at hhit
    have he0M' : e0 ∉ M' := fun h => he0E' (hM' h)
    refine ⟨insert e0 M', Finset.insert_subset he0 (hM'.trans hE'E), ?_, hmain.trans ?_⟩
    · have hdis0 : ∀ f ∈ M', Disjoint (edge f) (edge e0) := by
        intro f hf
        have := hhit f hf
        simp only [N, Finset.mem_filter, not_and, not_not] at this
        exact this (hE'E (hM' hf))
      intro e he f hf hef
      by_cases he0 : e = e0
      · subst he0
        have hf' : f ∈ M' := (Finset.mem_insert.1 hf).resolve_left (Ne.symm hef)
        exact (hdis0 f hf').symm
      · have he' : e ∈ M' := (Finset.mem_insert.1 he).resolve_left he0
        by_cases hf0 : f = e0
        · subst hf0; exact hdis0 e he'
        · exact hmat' e he' f ((Finset.mem_insert.1 hf).resolve_left hf0) hef
    · apply mul_le_mul_of_nonneg_left _ hαpos
      rw [Finset.sum_insert he0M']
      have : ∑ e ∈ M', w2p e ≤ ∑ e ∈ M', w e := Finset.sum_le_sum fun e he => by
        rw [hw2p_eq e (hM' he)]; simp only [w2]; split_ifs <;> linarith
      linarith

end FKS

end InfoTheory.PaperProofs.KneserGraphSplittingDeficit
