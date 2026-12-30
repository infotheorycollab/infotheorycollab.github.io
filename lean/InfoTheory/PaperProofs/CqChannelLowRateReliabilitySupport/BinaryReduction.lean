import InfoTheory.PaperProofs.CqChannelLowRateReliabilitySupport.EnergyAch

/-!
# Theorem 1(b): the binary low-rate reduction `F_± ≤ E_± ≤ max{F_±, κ_bin (F_± + R)}`

Valid for every rate `R > 0`.  Proof as in the manuscript: if `E_±(R)` exceeded the bound, an
equal-weight subcode of size `⌈e^{nr}⌉` (`r < R` close to `R`) would, by Theorem 1(a) for the
short pairs and the trivial bound `z^{d_H} ≤ e^{-nV}` for the long pairs, have pair energy
`≤ e^{-n min(E, V - r) + o(n)}`, contradicting the regularity inequality (F-cont) of Lemma 2(a).
-/

open scoped BigOperators Topology
open Filter

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.CqChannelLowRateReliability

variable {d : ℕ} (W : CQChannel Bool d)

/-- `a = -ln((1+z)/2)` for binary-input channels. -/
noncomputable def aB : ℝ := -Real.log ((1 + zB W) / 2)

/-- `κ_bin = inf_{u ∈ (0, 1/2]} κ_u`. -/
noncomputable def kbin : ℝ := ⨅ u : Set.Ioc (0 : ℝ) (1 / 2), kappaU W u

/-- The limit `min(E - η_n, V - r) - ln 2/n → min(E, V - r)`. -/
lemma tendsto_core (E V r : ℝ) :
    Tendsto (fun n : ℕ => min (E - etaB d n) (V - r) - Real.log 2 / n) atTop
      (𝓝 (min E (V - r))) := by
  have h1 : Tendsto (fun n : ℕ => E - etaB d n) atTop (𝓝 E) := by
    simpa using (etaB_tendsto d).const_sub E
  have h2 := (h1.min (tendsto_const_nhds (x := V - r) (f := (atTop : Filter ℕ)))).sub
    (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2))
  simpa using h2

/-- Choice of `r < R` making the regularity bound beat the margin. -/
lemma exists_r {R F D G0 : ℝ} (hR : 0 < R) (hG : F < G0) :
    ∃ r, 0 < r ∧ r < R ∧ (r / R) * F + (1 - r / R) * D < G0 := by
  set t := min (1 / 2) ((G0 - F) / (2 * (|D - F| + 1)))
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have ht1 : t ≤ 1 / 2 := min_le_left _ _
  have ht2 : t ≤ (G0 - F) / (2 * (|D - F| + 1)) := min_le_right _ _
  refine ⟨R * (1 - t), by nlinarith, by nlinarith, ?_⟩
  have hrR : R * (1 - t) / R = 1 - t := by field_simp
  rw [hrR]
  have h1 : t * (D - F) ≤ t * |D - F| := mul_le_mul_of_nonneg_left (le_abs_self _) ht0.le
  have h2 : t * |D - F| < G0 - F := by
    have hpos : 0 < 2 * (|D - F| + 1) := by positivity
    rw [le_div_iff₀ hpos] at ht2
    nlinarith [abs_nonneg (D - F)]
  nlinarith

section Bin

variable (hz0 : 0 < zB W) (hz1 : zB W < 1)
include hz0 hz1

lemma affinity_pos_bool : ∀ x y, 0 < affinity W x y := by
  intro x y; rw [affinity_bool]; split_ifs
  · exact hz0
  · exact one_pos

lemma d0B_pos : 0 < d0B W := by
  unfold d0B; have := Real.log_neg hz0 hz1; linarith

lemma aB_pos : 0 < aB W := by
  unfold aB
  have : (1 + zB W) / 2 < 1 := by linarith
  have := Real.log_neg (by linarith) this
  linarith

lemma Q_uniform_bool :
    ∑ x : Bool, ∑ x' : Bool, (fun _ => (1 / 2 : ℝ)) x * (fun _ => (1 / 2 : ℝ)) x' *
      affinity W x x' = (1 + zB W) / 2 := by
  simp only [Fintype.sum_bool, affinity_self, zB, affinity_symm W true false]
  ring

/-- `F_-(R) ≥ a - R` for binary channels (`a = -ln((1+z)/2)`). -/
lemma Fminus_ge_aB {R : ℝ} (hR : 0 < R) : ((aB W - R : ℝ) : EReal) ≤ Fminus W R := by
  have h := Fminus_ge_random W (affinity_pos_bool W hz0 hz1) hR (fun _ => (1 / 2 : ℝ))
    (fun _ => by norm_num) (by simp)
  rwa [Q_uniform_bool W hz0 hz1] at h

/-- Long pairs: `z^h ≤ e^{-nV}` when `h > n v`, `V = d₀ v`. -/
lemma pow_le_long {n h : ℕ} {v : ℝ} (hh : ¬ ((h : ℝ) ≤ n * v)) :
    zB W ^ h ≤ Real.exp (-(n * (d0B W * v))) := by
  have hd := d0B_pos W hz0 hz1
  have hexp : zB W ^ h = Real.exp (-(d0B W * h)) := by
    rw [show -(d0B W * h) = (h : ℝ) * Real.log (zB W) by unfold d0B; ring, Real.exp_nat_mul,
      Real.exp_log hz0]
  rw [hexp, Real.exp_le_exp]
  push Not at hh
  nlinarith

/-- Splitting the pair energy at Hamming threshold `n v`. -/
lemma energy_split {n K : ℕ} (hK : 0 < K) (L : Fin K → Fin n → Bool) (v : ℝ) :
    pairEnergy W L ≤ (1 / (K : ℝ)) * (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
      (if (hamD (L i) (L j) : ℝ) ≤ n * v then zB W ^ hamD (L i) (L j) else 0)) +
      (K : ℝ) / 2 * Real.exp (-(n * (d0B W * v))) := by
  set ex := Real.exp (-(n * (d0B W * v)))
  set sh : Fin K → Fin K → ℝ := fun i j =>
    if (hamD (L i) (L j) : ℝ) ≤ n * v then zB W ^ hamD (L i) (L j) else 0
  have hpt : ∀ i j, zB W ^ hamD (L i) (L j) ≤ sh i j + ex := by
    intro i j
    simp only [sh]
    split_ifs with h
    · linarith [Real.exp_pos (-(n * (d0B W * v)))]
    · rw [zero_add]; exact pow_le_long W hz0 hz1 h
  have hsum : (∑ i, ∑ j, if i < j then affProd W (L i) (L j) else 0) ≤
      (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), sh i j) +
        ex * (K * ((K : ℝ) - 1) / 2) := by
    rw [← sum_pairs_one K, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs
    · rw [affProd_eq_pow, mul_one]; exact hpt i j
    · simp
  have hK' : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hex : 0 ≤ ex := (Real.exp_pos _).le
  unfold pairEnergy
  calc (1 / (K : ℝ)) * ∑ i, ∑ j, (if i < j then affProd W (L i) (L j) else 0)
      ≤ (1 / (K : ℝ)) * ((∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), sh i j) +
        ex * (K * ((K : ℝ) - 1) / 2)) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (1 / (K : ℝ)) * (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), sh i j) +
        ((K : ℝ) - 1) / 2 * ex := by field_simp
    _ ≤ _ := by nlinarith

/-- Core estimate: for `E > κ_u V` and `r < R`, eventually every length `n` at which
`P_e^*(n, ⌈e^{nR}⌉) < e^{-nE}` has `ys_r(n) ≥ min(E - η_n, V - r) - ln 2 / n`. -/
lemma core_bound (hH : HolevoSRMBound) {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2)
    {R r E V : ℝ} (hr : 0 < r) (hrR : r < R) (hE : kappaU W u * V < E) :
    ∃ N1 : ℕ, ∀ n ≥ N1, (E : EReal) < expo (PeStar W n (msgSize R n)) n →
      min (E - etaB d n) (V - r) - Real.log 2 / n ≤ ys W r n := by
  have hd := d0B_pos W hz0 hz1
  set v := V / d0B W
  have hκv : kappaU W u * d0B W * v < E := by
    simp only [v]; rw [mul_assoc, mul_div_cancel₀ _ hd.ne']; exact hE
  obtain ⟨-, N0, hN0⟩ := binary_short_pair_asymp W hz0 hz1 hu0 hu hκv
  have hδ : 0 < R - r := by linarith
  obtain ⟨N2, hN2⟩ := eventually_atTop.mp ((poly_exp_tendsto 1 hδ).eventually
    (gt_mem_nhds one_pos))
  refine ⟨max (max N0 N2) 1, fun n hn hlt => ?_⟩
  have hn0 : N0 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn1 : 0 < n := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hn)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  set M := msgSize R n
  set K := msgSize r n
  have hK : 0 < K := msgSize_pos r n
  -- a code with maximal error `< e^{-nE}`
  have hPe := lt_exp_of_lt_expo hn1 hlt
  obtain ⟨C, hC⟩ := exists_code_lt (msgSize_pos R n) hPe
  -- `K (n+1) ≤ M`
  have hKM : (n + 1) * K ≤ M := by
    have h1 := hN2 n hn2
    have hKr := msgSize_lt r n
    have hMr := le_msgSize R n
    have hexr : (1 : ℝ) ≤ Real.exp (n * r) := Real.one_le_exp (by positivity)
    have hsplit : Real.exp (n * R) = Real.exp (n * r) * Real.exp ((R - r) * n) := by
      rw [← Real.exp_add]; ring_nf
    have hkey : 32 * ((n : ℝ) + 1) ^ 1 * Real.exp (-((R - r) * n)) < 1 := h1
    have hinv : Real.exp (-((R - r) * n)) * Real.exp ((R - r) * n) = 1 := by
      rw [← Real.exp_add]; simp
    have hpos := Real.exp_pos ((R - r) * n)
    have h3 : 2 * ((n : ℝ) + 1) ≤ Real.exp ((R - r) * n) := by
      rw [pow_one] at hkey
      nlinarith
    have : ((n : ℝ) + 1) * K ≤ M := by
      calc ((n : ℝ) + 1) * K ≤ ((n : ℝ) + 1) * (2 * Real.exp (n * r)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity); linarith
        _ = 2 * ((n : ℝ) + 1) * Real.exp (n * r) := by ring
        _ ≤ Real.exp ((R - r) * n) * Real.exp (n * r) :=
            mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
        _ = Real.exp (n * R) := by rw [hsplit]; ring
        _ ≤ M := hMr
    exact_mod_cast this
  -- equal-weight class of size `≥ K`
  set f : Fin M → Fin (n + 1) := fun i =>
    ⟨hwt (C.word i), Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩
  obtain ⟨y, hy⟩ := Fintype.exists_le_card_fiber_of_mul_le_card f
    (by simpa [Fintype.card_fin] using hKM)
  obtain ⟨T, hTsub, hTc⟩ := Finset.exists_subset_card_eq hy
  set e : Fin K ↪ Fin M := (T.orderEmbOfFin hTc).toEmbedding
  have hmem : ∀ k, e k ∈ T := fun k => by simpa [e] using Finset.orderEmbOfFin_mem T hTc k
  set C' := C.restrict e hK
  have hw : ∀ i j, hwt (C'.word i) = hwt (C'.word j) := by
    intro i j
    have hi := (Finset.mem_filter.mp (hTsub (hmem i))).2
    have hj := (Finset.mem_filter.mp (hTsub (hmem j))).2
    have : f (e i) = f (e j) := hi.trans hj.symm
    simpa [f, C', Code.restrict_word] using congrArg Fin.val this
  have hC' : C'.maxErr ≤ Real.exp (-(n * E)) :=
    (C.restrict_maxErr_le e hK).trans hC.le
  have hshort := hN0 n hn0 K C' hw hC' Finset.univ
  have hsplitE := energy_split W hz0 hz1 hK C'.word v
  have hexη := etaB_exp hn1 d
  -- pair energy bound
  have hK' : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hKle : (K : ℝ) ≤ 2 * Real.exp (n * r) := by
    have := msgSize_lt r n
    have : (1 : ℝ) ≤ Real.exp (n * r) := Real.one_le_exp (by positivity)
    linarith
  set G := min (E - etaB d n) (V - r)
  have hS : SStar W n K ≤ 2 * Real.exp (-(n * G)) := by
    refine (SStar_le_pairEnergy W C'.word).trans (hsplitE.trans ?_)
    have h1 : (1 / (K : ℝ)) * (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (if (hamD (C'.word i) (C'.word j) : ℝ) ≤ n * v then
          zB W ^ hamD (C'.word i) (C'.word j) else 0)) ≤ Real.exp (-(n * G)) := by
      rw [Finset.card_univ, Fintype.card_fin] at hshort
      calc _ ≤ (1 / (K : ℝ)) * (K * C'.maxErr * Real.exp (n * etaB d n)) :=
            mul_le_mul_of_nonneg_left hshort (by positivity)
        _ = C'.maxErr * Real.exp (n * etaB d n) := by field_simp
        _ ≤ Real.exp (-(n * E)) * Real.exp (n * etaB d n) :=
            mul_le_mul_of_nonneg_right hC' (Real.exp_pos _).le
        _ = Real.exp (-(n * (E - etaB d n))) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (-(n * G)) := by
            rw [Real.exp_le_exp]; have : G ≤ E - etaB d n := min_le_left _ _; nlinarith
    have h2 : (K : ℝ) / 2 * Real.exp (-(n * (d0B W * v))) ≤ Real.exp (-(n * G)) := by
      have hV : d0B W * v = V := by simp only [v]; field_simp
      rw [hV]
      calc (K : ℝ) / 2 * Real.exp (-(n * V)) ≤ Real.exp (n * r) * Real.exp (-(n * V)) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
        _ = Real.exp (-(n * (V - r))) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (-(n * G)) := by
            rw [Real.exp_le_exp]; have : G ≤ V - r := min_le_right _ _; nlinarith
    linarith
  have hSpos := SStar_pos W (affinity_pos_bool W hz0 hz1) hr hn1
  have hlog := Real.log_le_log hSpos hS
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog
  unfold ys
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn']
  linarith [mul_comm G (n : ℝ)]

/-- **Theorem 1(b)** for a fixed weight `u ∈ [0, 1/2]` (given Holevo (2000), eq. (7)):
`F_-(R) ≤ E_-(R) ≤ max{F_-(R), κ_u (F_-(R) + R)}` for every `R > 0`. -/
theorem binary_reduction_minus_u (hH : HolevoSRMBound) {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2)
    {R : ℝ} (hR : 0 < R) :
    Fminus W R ≤ Eminus W R ∧
      Eminus W R ≤ ((max (Fminus W R).toReal
        (kappaU W u * ((Fminus W R).toReal + R)) : ℝ) : EReal) := by
  have hzpos := affinity_pos_bool W hz0 hz1
  refine ⟨Fminus_le_Eminus W hzpos hH hR, ?_⟩
  set F := (Fminus W R).toReal
  have hFc : Fminus W R = (F : EReal) := Fminus_coe W hzpos hR
  have hκ : 0 < kappaU W u := lt_of_lt_of_le (by norm_num) (kappaU_ge_half W u hz0 hz1)
  by_contra hcon
  push Not at hcon
  obtain ⟨E, hBE, hE⟩ := EReal.lt_iff_exists_real_btwn.mp hcon
  have hBE' := EReal.coe_lt_coe_iff.mp hBE
  have hEF : F < E := lt_of_le_of_lt (le_max_left _ _) hBE'
  have hEκ : kappaU W u * (F + R) < E := lt_of_le_of_lt (le_max_right _ _) hBE'
  set V := (F + R + E / kappaU W u) / 2
  have hV1 : F + R < V := by
    have : F + R < E / kappaU W u := by rw [lt_div_iff₀ hκ]; linarith
    simp only [V]; linarith
  have hV2 : kappaU W u * V < E := by
    have : V < E / kappaU W u := by
      have : F + R < E / kappaU W u := by rw [lt_div_iff₀ hκ]; linarith
      simp only [V]; linarith
    rwa [lt_div_iff₀ hκ, mul_comm] at this
  have hG0 : F < min E (V - R) := lt_min hEF (by linarith)
  obtain ⟨r, hr, hrR, hrb⟩ := exists_r (D := dmax W) hR hG0
  obtain ⟨N1, hN1⟩ := core_bound W hz0 hz1 hH hu0 hu hr hrR hV2
  have hev : ∀ᶠ n in atTop, (E : EReal) < expo (PeStar W n (msgSize R n)) n :=
    eventually_lt_of_lt_liminf hE
  -- `F_-(r) ≥ min(E, V - r)`
  have hFr : ((min E (V - r) : ℝ) : EReal) ≤ Fminus W r := by
    rw [Fminus_eq W hzpos hr, ← (EReal.tendsto_coe.mpr (tendsto_core (d := d) E V r)).liminf_eq]
    refine liminf_le_liminf ?_
    filter_upwards [hev, eventually_ge_atTop N1] with n hn hn1
    exact EReal.coe_le_coe_iff.mpr (hN1 n hn1 hn)
  -- regularity: `F_-(r) ≤ (r/R) F + (1 - r/R) d_max`
  have hcont := Fminus_cont_lower W hzpos hr hrR
  rw [hFc, EReal.coe_le_coe_iff] at hcont
  rw [Fminus_coe W hzpos hr, EReal.coe_le_coe_iff] at hFr
  have hRr : 0 < R / r := div_pos hR hr
  have hup : (Fminus W r).toReal ≤ (r / R) * F + (1 - r / R) * dmax W := by
    have h1 : (r / R) * (R / r) = 1 := by field_simp
    have h2 : (r / R) * (R / r * (Fminus W r).toReal - (R / r - 1) * dmax W) =
        ((r / R) * (R / r)) * (Fminus W r).toReal - ((r / R) * (R / r) - r / R) * dmax W := by ring
    rw [h1] at h2
    have h3 := mul_le_mul_of_nonneg_left hcont (div_pos hr hR).le
    rw [h2] at h3
    linarith
  have hmono : min E (V - R) ≤ min E (V - r) := min_le_min le_rfl (by linarith)
  linarith

/-- **Theorem 1(b)**, upper branch, fixed `u` (given Holevo (2000), eq. (7)). -/
theorem binary_reduction_plus_u (hH : HolevoSRMBound) {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2)
    {R : ℝ} (hR : 0 < R) :
    Fplus W R ≤ Eplus W R ∧
      Eplus W R ≤ ((max (Fplus W R).toReal
        (kappaU W u * ((Fplus W R).toReal + R)) : ℝ) : EReal) := by
  have hzpos := affinity_pos_bool W hz0 hz1
  refine ⟨Fplus_le_Eplus W hzpos hH hR, ?_⟩
  set F := (Fplus W R).toReal
  have hFc : Fplus W R = (F : EReal) := Fplus_coe W hzpos hR
  have hκ : 0 < kappaU W u := lt_of_lt_of_le (by norm_num) (kappaU_ge_half W u hz0 hz1)
  by_contra hcon
  push Not at hcon
  obtain ⟨E, hBE, hE⟩ := EReal.lt_iff_exists_real_btwn.mp hcon
  have hBE' := EReal.coe_lt_coe_iff.mp hBE
  have hEF : F < E := lt_of_le_of_lt (le_max_left _ _) hBE'
  have hEκ : kappaU W u * (F + R) < E := lt_of_le_of_lt (le_max_right _ _) hBE'
  set V := (F + R + E / kappaU W u) / 2
  have hV1 : F + R < V := by
    have : F + R < E / kappaU W u := by rw [lt_div_iff₀ hκ]; linarith
    simp only [V]; linarith
  have hV2 : kappaU W u * V < E := by
    have : V < E / kappaU W u := by
      have : F + R < E / kappaU W u := by rw [lt_div_iff₀ hκ]; linarith
      simp only [V]; linarith
    rwa [lt_div_iff₀ hκ, mul_comm] at this
  have hG0 : F < min E (V - R) := lt_min hEF (by linarith)
  obtain ⟨r, hr, hrR, hrb⟩ := exists_r (D := dmax W) hR hG0
  obtain ⟨N1, hN1⟩ := core_bound W hz0 hz1 hH hu0 hu hr hrR hV2
  have hfr : ∃ᶠ n in atTop, (E : EReal) < expo (PeStar W n (msgSize R n)) n :=
    frequently_lt_of_lt_limsup (by isBoundedDefault) hE
  -- `F_+(r) ≥ min(E, V - r)`
  have hFr : ((min E (V - r) : ℝ) : EReal) ≤ Fplus W r := by
    rw [Fplus_eq W hzpos hr, ← EReal.ge_of_forall_gt_iff_ge]
    intro z hz
    have hz' := EReal.coe_lt_coe_iff.mp hz
    have hev := (tendsto_core (d := d) E V r).eventually (lt_mem_nhds hz')
    refine le_limsup_of_frequently_le ?_
    refine ((hfr.and_eventually (hev.and (eventually_ge_atTop N1))).mono fun n h => ?_)
    exact EReal.coe_le_coe_iff.mpr (h.2.1.le.trans (hN1 n h.2.2 h.1))
  have hcont := Fplus_cont_lower W hzpos hr hrR
  rw [hFc, EReal.coe_le_coe_iff] at hcont
  rw [Fplus_coe W hzpos hr, EReal.coe_le_coe_iff] at hFr
  have hRr : 0 < R / r := div_pos hR hr
  have hup : (Fplus W r).toReal ≤ (r / R) * F + (1 - r / R) * dmax W := by
    have h1 : (r / R) * (R / r) = 1 := by field_simp
    have h2 : (r / R) * (R / r * (Fplus W r).toReal - (R / r - 1) * dmax W) =
        ((r / R) * (R / r)) * (Fplus W r).toReal - ((r / R) * (R / r) - r / R) * dmax W := by ring
    rw [h1] at h2
    have h3 := mul_le_mul_of_nonneg_left hcont (div_pos hr hR).le
    rw [h2] at h3
    linarith
  have hmono : min E (V - R) ≤ min E (V - r) := min_le_min le_rfl (by linarith)
  linarith

/-! ### Passing to `κ_bin` -/

lemma kbin_bdd : BddBelow (Set.range fun u : Set.Ioc (0 : ℝ) (1 / 2) => kappaU W u) :=
  ⟨1 / 2, by rintro _ ⟨u, rfl⟩; exact kappaU_ge_half W u hz0 hz1⟩

lemma kbin_ge_half : 1 / 2 ≤ kbin W := by
  haveI : Nonempty (Set.Ioc (0 : ℝ) (1 / 2)) := ⟨⟨1 / 2, by norm_num, le_rfl⟩⟩
  exact le_ciInf fun u => kappaU_ge_half W u hz0 hz1

lemma kbin_le (u : ℝ) (hu0 : 0 < u) (hu : u ≤ 1 / 2) : kbin W ≤ kappaU W u :=
  ciInf_le (kbin_bdd W hz0 hz1) ⟨u, hu0, hu⟩

/-- From the fixed-`u` bounds to `κ_bin`. -/
lemma kbin_step {Y : EReal} {F R : ℝ} (hFR : 0 < F + R)
    (h : ∀ u : ℝ, 0 < u → u ≤ 1 / 2 → Y ≤ ((max F (kappaU W u * (F + R)) : ℝ) : EReal)) :
    Y ≤ ((max F (kbin W * (F + R)) : ℝ) : EReal) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨E, hBE, hE⟩ := EReal.lt_iff_exists_real_btwn.mp hcon
  have hBE' := EReal.coe_lt_coe_iff.mp hBE
  have hk : kbin W < E / (F + R) := by
    rw [lt_div_iff₀ hFR]; exact lt_of_le_of_lt (le_max_right _ _) hBE'
  have : Nonempty (Set.Ioc (0 : ℝ) (1 / 2)) := ⟨⟨1 / 2, by norm_num, le_rfl⟩⟩
  obtain ⟨⟨u, hu0, hu⟩, hu'⟩ := exists_lt_of_ciInf_lt hk
  have hku : kappaU W u * (F + R) < E := by
    have := hu'; rw [lt_div_iff₀ hFR] at this; exact this
  have hmax : max F (kappaU W u * (F + R)) < E :=
    max_lt (lt_of_le_of_lt (le_max_left _ _) hBE') hku
  have h1 := hE.trans_le (h u hu0 hu)
  exact absurd (lt_trans h1 (EReal.coe_lt_coe_iff.mpr hmax)) (lt_irrefl _)

/-- **Theorem 1(b)** (given Holevo (2000), eq. (7)): for every `R > 0`,
`F_±(R) ≤ E_±(R) ≤ max{F_±(R), κ_bin (F_±(R) + R)}`. -/
theorem binary_reduction (hH : HolevoSRMBound) {R : ℝ} (hR : 0 < R) :
    (Fminus W R ≤ Eminus W R ∧
      Eminus W R ≤ ((max (Fminus W R).toReal (kbin W * ((Fminus W R).toReal + R)) : ℝ) : EReal))
    ∧ (Fplus W R ≤ Eplus W R ∧
      Eplus W R ≤ ((max (Fplus W R).toReal (kbin W * ((Fplus W R).toReal + R)) : ℝ) : EReal)) := by
  have hzpos := affinity_pos_bool W hz0 hz1
  have ha := aB_pos W hz0 hz1
  have hlo := Fminus_ge_aB W hz0 hz1 hR
  have hFm : aB W - R ≤ (Fminus W R).toReal := by
    rw [Fminus_coe W hzpos hR, EReal.coe_le_coe_iff] at hlo; exact hlo
  have hFp : aB W - R ≤ (Fplus W R).toReal := by
    have := hlo.trans (Fminus_le_Fplus W R)
    rw [Fplus_coe W hzpos hR, EReal.coe_le_coe_iff] at this; exact this
  refine ⟨⟨Fminus_le_Eminus W hzpos hH hR, kbin_step W hz0 hz1 (by linarith) fun u hu0 hu =>
      (binary_reduction_minus_u W hz0 hz1 hH hu0.le hu hR).2⟩,
    ⟨Fplus_le_Eplus W hzpos hH hR, kbin_step W hz0 hz1 (by linarith) fun u hu0 hu =>
      (binary_reduction_plus_u W hz0 hz1 hH hu0.le hu hR).2⟩⟩

/-- **Theorem 1(b)**, exact low-rate region (given Holevo (2000), eq. (7)):
`E_±(R) = F_±(R)` for all `0 < R ≤ (1 - κ_bin) a`. -/
theorem binary_E_eq_F (hH : HolevoSRMBound) {R : ℝ} (hR : 0 < R)
    (hRa : R ≤ (1 - kbin W) * aB W) : Eminus W R = Fminus W R ∧ Eplus W R = Fplus W R := by
  have hzpos := affinity_pos_bool W hz0 hz1
  have ha := aB_pos W hz0 hz1
  obtain ⟨⟨hm1, hm2⟩, ⟨hp1, hp2⟩⟩ := binary_reduction W hz0 hz1 hH hR
  have hk : 0 < 1 - kbin W := by
    by_contra h; push Not at h
    have : (1 - kbin W) * aB W ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h ha.le
    linarith
  have hlo := Fminus_ge_aB W hz0 hz1 hR
  have key : ∀ F : ℝ, aB W - R ≤ F → max F (kbin W * (F + R)) = F := by
    intro F hF
    refine max_eq_left ?_
    have : (1 - kbin W) * (aB W - R) ≤ (1 - kbin W) * F := mul_le_mul_of_nonneg_left hF hk.le
    nlinarith
  have hFm : aB W - R ≤ (Fminus W R).toReal := by
    rw [Fminus_coe W hzpos hR, EReal.coe_le_coe_iff] at hlo; exact hlo
  have hFp : aB W - R ≤ (Fplus W R).toReal := by
    have := hlo.trans (Fminus_le_Fplus W R)
    rw [Fplus_coe W hzpos hR, EReal.coe_le_coe_iff] at this; exact this
  rw [key _ hFm, ← Fminus_coe W hzpos hR] at hm2
  rw [key _ hFp, ← Fplus_coe W hzpos hR] at hp2
  exact ⟨le_antisymm hm2 hm1, le_antisymm hp2 hp1⟩

end Bin

end InfoTheory.PaperProofs.CqChannelLowRateReliability
