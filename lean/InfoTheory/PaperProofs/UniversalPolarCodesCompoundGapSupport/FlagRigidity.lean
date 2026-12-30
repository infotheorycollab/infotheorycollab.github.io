import InfoTheory.PaperProofs.UniversalPolarCodesCompoundGapSupport.ParityCount
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# Flag rigidity (Theorem 1, part 1)

For every full flag `𝔽₂^ℓ = C_0 ⊃ C_1 ⊃ ⋯ ⊃ C_ℓ = {0}` (`dim C_r = ℓ - r`)
that is not made of coordinate subspaces only,

`max_r (I(X_{C_r}; Y_E) - I(X_{C_r}; Y_S)) ≥ κ ε / (6 M)`,

with the constants of the paper, for any `0 < t < u < 1` (the paper takes
`u = (1 + t)/2`). Mutual informations are in nats here, and so is `κ`
(`kappa = (ln 2) κ_C`), so the threshold is the paper's in bits times `ln 2`
on both sides.

The proof: if every gap is below the threshold, Lemma 3 (`lemma6`) puts every
second moment `a_i^{(r)}` within `ε` of `0` or `1`; Lemma 4(2)
(`parity_step`) lets the number of known coordinates grow by at most one per
step, so it equals `r` at step `r`; at the first step that is not a
coordinate subspace no new coordinate becomes known (`secMom_unit`,
`secMom_pair`, `secMom_fixed`, `coord_trichotomy`), a contradiction.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap
namespace FlagRigidity

open CodeModel Interp LocalPair PairSlice Charge Concentration ParityTable ParityCount Classical

variable {ℓ : ℕ} {K : Type} [Fintype K]

set_option linter.unusedSectionVars false

variable {r ν : K → ℝ}

/-- The unit word `e_i`. -/
def unit (i : Fin ℓ) : Word ℓ := fun k => if i = k then 1 else 0

theorem unit_self (i : Fin ℓ) : unit i i = 1 := by simp [unit]

theorem unit_ne {i k : Fin ℓ} (h : i ≠ k) : unit i k = 0 := by simp [unit, h]

/-- A coordinate subspace: the words vanishing on a set `S`. -/
def IsCoord (C : Submodule (ZMod 2) (Word ℓ)) : Prop :=
  ∃ S : Finset (Fin ℓ), ∀ x, x ∈ C ↔ ∀ k ∈ S, x k = 0

/-! ### Second moments of three kinds of coordinates -/

theorem shift_unit (i : Fin ℓ) (ω : Obs ℓ K) :
    shift (unit i) ω = Function.update ω i ((ω i).1, (ω i).2 + 1) := by
  funext k
  by_cases h : k = i
  · subst h; simp [shift, unit_self]
  · simp [shift, Function.update_of_ne h, unit_ne (Ne.symm h)]

/-- A free coordinate (`e_i ∈ C`) has `a_i = 0`. -/
theorem secMom_unit (C : Submodule (ZMod 2) (Word ℓ)) {i : Fin ℓ} (hi : unit i ∈ C) :
    secMom ν r C i = 0 := by
  have hz : ∀ ω : Obs ℓ K, ext r C i ω = 0 := by
    intro ω
    have h1 := ext_shift r C hi i ω
    rw [shift_unit, ext_update, unit_self, sgn_one] at h1
    linarith
  unfold secMom expect
  simp [hz]

theorem likRest_nonneg (hr : RelOK r) (E : Finset (Fin ℓ)) (i : Fin ℓ) (ω : Obs ℓ K)
    (x : Word ℓ) : 0 ≤ likRest r E i ω x :=
  Finset.prod_nonneg fun k _ => bsw_nonneg (rel_nonneg hr E ω k) (rel_le_one hr E ω k) _

theorem mass_le_two_mass (hr : RelOK r) (C : Submodule (ZMod 2) (Word ℓ)) (i : Fin ℓ)
    (ω : Obs ℓ K) : mass r ∅ C ω ≤ 2 * mass r {i} C ω := by
  unfold mass
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [lik_eq_mul_rest r ∅ i, lik_single]
  have h1 := likRest_nonneg hr ∅ i ω c
  have h2 := bsw_le_one (rel_nonneg hr ∅ ω i) (rel_le_one hr ∅ ω i) ((ω i).2 + (c : Word ℓ) i)
  nlinarith

/-- A fixed coordinate (`c_i = 0` on `C`) has `a_i = 1`. -/
theorem secMom_fixed (hν : LawOK ν) (hr : RelOK r) (C : Submodule (ZMod 2) (Word ℓ)) {i : Fin ℓ}
    (hi : ∀ c ∈ C, c i = 0) : secMom ν r C i = 1 := by
  have hpt : ∀ ω : Obs ℓ K, mass r ∅ C ω * ext r C i ω ^ 2 = mass r ∅ C ω := by
    intro ω
    by_cases hm : mass r {i} C ω = 0
    · have h0 := mass_le_two_mass hr C i ω
      have h1 := mass_nonneg hr ∅ C ω
      have : mass r ∅ C ω = 0 := by linarith
      rw [this, zero_mul]
    · have he : ext r C i ω = 1 := by
        simp only [ext, post]
        have : ∑ c : C, sgn ((c : Word ℓ) i) * lik r {i} ω c = mass r {i} C ω := by
          unfold mass
          exact Finset.sum_congr rfl fun c _ => by rw [hi c c.2, sgn_zero, one_mul]
        rw [this, div_self hm]
      rw [he]; ring
  rw [secMom, ← expect_one (r := r) hν C]
  unfold expect
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [mul_one, mul_assoc, div_mul_eq_mul_div, hpt]

theorem lik2_add_pair {i j : Fin ℓ} (r : K → ℝ) (ω : Obs ℓ K) (c : Word ℓ) :
    lik2 r i j ω (c + (unit i + unit j)) = lik2 r i j ω c := by
  unfold lik2
  refine Finset.prod_congr rfl fun k hk => ?_
  have hk' := mem_rest2.mp hk
  simp [unit_ne (Ne.symm hk'.2), unit_ne (Ne.symm hk'.1)]

theorem pair_i {i j : Fin ℓ} (hij : i ≠ j) (c : Word ℓ) : (c + (unit i + unit j)) i = c i + 1 := by
  simp [unit_self, unit_ne (Ne.symm hij)]

theorem pair_j {i j : Fin ℓ} (hij : i ≠ j) (c : Word ℓ) : (c + (unit i + unit j)) j = c j + 1 := by
  simp [unit_self, unit_ne hij]

/-- A coordinate tied to another by a weight-two parity has `a_i ≤ u²`. -/
theorem secMom_pair (hν : LawOK ν) (hr : RelOK r) (C : Submodule (ZMod 2) (Word ℓ)) {i j : Fin ℓ}
    (hij : i ≠ j) (hp : unit i + unit j ∈ C) {u : ℝ} (hsupp : ∀ a, ν a ≠ 0 → r a ≤ u) :
    secMom ν r C i ≤ u ^ 2 := by
  have hI : ∀ ω : Obs ℓ K, mI r C i j ω = 0 := by
    intro ω
    have h := sum_code_shift C hp (fun c => sgn (c i) * lik2 r i j ω c)
    simp only [pair_i hij, lik2_add_pair, sgn_add_one, neg_mul, Finset.sum_neg_distrib] at h
    simp only [mI, mom]; linarith
  have hJ : ∀ ω : Obs ℓ K, mJ r C i j ω = 0 := by
    intro ω
    have h := sum_code_shift C hp (fun c => sgn (c j) * lik2 r i j ω c)
    simp only [pair_j hij, lik2_add_pair, sgn_add_one, neg_mul, Finset.sum_neg_distrib] at h
    simp only [mJ, mom]; linarith
  have hω : ∀ ω : Obs ℓ K, upd2 ω i j (ω i) (ω j) = ω := by intro ω; unfold upd2; simp
  have hpt : ∀ ω : Obs ℓ K, lw ν ω * ext r C i ω ^ 2 ≤ lw ν ω * u ^ 2 := by
    intro ω
    by_cases hn : ν (ω j).1 = 0
    · have : lw ν ω = 0 := by
        unfold lw; exact Finset.prod_eq_zero (Finset.mem_univ j) hn
      rw [this, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ (lw_nonneg hν ω)
    have he := ext_i_upd2 (r := r) hij C ω (ω i) (ω j)
    rw [hω, hI, hJ, zero_add, mul_zero, add_zero] at he
    rw [he]
    have hZ0 : 0 ≤ mZ r C i j ω := mZ_nonneg hr C ω
    have hc1 := mom_cells (i := i) (j := j) hr C ω 1 1 (by simp) (by simp)
    have hc2 := mom_cells (i := i) (j := j) hr C ω 1 (-1) (by simp) (by simp)
    rw [hI, hJ] at hc1 hc2
    have hs : |sr r (ω j)| ≤ u := by
      unfold sr; rw [abs_mul, abs_sgn, mul_one, abs_of_nonneg (hr _).1]; exact hsupp _ hn
    have hu0 : 0 ≤ u := (abs_nonneg _).trans hs
    rcases hZ0.lt_or_eq with hZ | hZ
    · have hq : |mIJ r C i j ω / mZ r C i j ω| ≤ 1 := by
        rw [abs_div, abs_of_pos hZ, div_le_one hZ, abs_le]; constructor <;> linarith
      rw [mul_div_assoc, mul_pow]
      have h1 : (mIJ r C i j ω / mZ r C i j ω) ^ 2 ≤ 1 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (mIJ r C i j ω / mZ r C i j ω)]
      have h2 : sr r (ω j) ^ 2 ≤ u ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2
      nlinarith [sq_nonneg (sr r (ω j)), mul_le_mul_of_nonneg_left h1 (sq_nonneg (sr r (ω j)))]
    · rw [← hZ, div_zero]; nlinarith [sq_nonneg u]
  have hle : secMom ν r C i ≤ expect ν r C (fun _ => u ^ 2) := by
    unfold secMom expect
    refine Finset.sum_le_sum fun ω _ => ?_
    have hm : 0 ≤ mass r ∅ C ω / Fintype.card C :=
      div_nonneg (mass_nonneg hr ∅ C ω) (card_code_pos C).le
    have := mul_le_mul_of_nonneg_right (hpt ω) hm
    nlinarith
  have h1 : expect ν r C (fun _ => u ^ 2) = u ^ 2 := by
    have := expect_one (r := r) hν C
    unfold expect at this ⊢
    simp only [mul_one] at this
    rw [← Finset.sum_mul, this, one_mul]
  linarith

/-! ### Linear algebra of one parity step -/

/-- **Index two from dimensions.** -/
theorem index2_of_finrank {C D : Submodule (ZMod 2) (Word ℓ)} (hDC : D ≤ C)
    (h : Module.finrank (ZMod 2) D + 1 = Module.finrank (ZMod 2) C) : ∃ cs, Index2 C D cs := by
  have hne : D ≠ C := fun e => by rw [e] at h; omega
  obtain ⟨cs, hcsC, hcsD⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hDC hne)
  have hcs0 : cs ≠ 0 := fun e => hcsD (e ▸ D.zero_mem)
  have hinf : D ⊓ Submodule.span (ZMod 2) {cs} = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨hxD, hxs⟩ := Submodule.mem_inf.mp hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hxs
    rcases zmod2_cases a with rfl | rfl
    · simp
    · exfalso; apply hcsD; simpa using hxD
  have hsup : D ⊔ Submodule.span (ZMod 2) {cs} = C := by
    refine Submodule.eq_of_le_of_finrank_eq (sup_le hDC ?_) ?_
    · rw [Submodule.span_le]; simpa using hcsC
    · have h1 := Submodule.finrank_sup_add_finrank_inf_eq D (Submodule.span (ZMod 2) {cs})
      rw [hinf, finrank_bot, add_zero, finrank_span_singleton hcs0] at h1
      omega
  refine ⟨cs, hDC, hcsC, hcsD, fun x hx hxD => ?_⟩
  rw [← hsup] at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
  rcases zmod2_cases a with rfl | rfl
  · exfalso; apply hxD; simpa using hy
  · simpa [add_assoc, word_add_self] using hy

/-- At a step out of a coordinate subspace, every coordinate is free, tied to
another by a weight-two parity, or fixed already before the step. -/
theorem coord_trichotomy {C D : Submodule (ZMod 2) (Word ℓ)} {cs : Word ℓ} (hC : IsCoord C)
    (hCD : Index2 C D cs) (hD : ¬ IsCoord D) (i : Fin ℓ) :
    unit i ∈ D ∨ (∃ j, j ≠ i ∧ unit i + unit j ∈ D) ∨ (∀ c ∈ C, c i = 0) := by
  obtain ⟨S, hS⟩ := hC
  by_cases hiS : i ∈ S
  · exact Or.inr (Or.inr fun c hc => (hS c).mp hc i hiS)
  have hiC : unit i ∈ C := (hS _).mpr fun k hk => unit_ne fun e => hiS (e ▸ hk)
  by_cases h1 : unit i ∈ D
  · exact Or.inl h1
  by_cases h2 : ∃ j, j ≠ i ∧ unit i + unit j ∈ D
  · exact Or.inr (Or.inl h2)
  exfalso
  push_neg at h2
  have hic := hCD.cover _ hiC h1
  have cover' : ∀ x ∈ C, x ∉ D → x + unit i ∈ D := by
    intro x hx hxD
    have := D.add_mem (hCD.cover x hx hxD) hic
    have e : x + cs + (unit i + cs) = x + unit i := by
      calc x + cs + (unit i + cs) = x + unit i + (cs + cs) := by abel
        _ = x + unit i := by rw [word_add_self, add_zero]
    rwa [e] at this
  have hej : ∀ j, j ∉ S → j ≠ i → unit j ∈ D := by
    intro j hjS hji
    have hjC : unit j ∈ C := (hS _).mpr fun k hk => unit_ne fun e => hjS (e ▸ hk)
    by_contra hjD
    have := cover' _ hjC hjD
    rw [add_comm] at this
    exact h2 j hji this
  have hsub : ∀ x : Word ℓ, (∀ k ∈ insert i S, x k = 0) → x ∈ D := by
    intro x hx
    rw [pi_eq_sum_univ x]
    refine D.sum_mem fun k _ => ?_
    by_cases hk : k ∈ insert i S
    · rw [hx k hk, zero_smul]; exact D.zero_mem
    · rw [Finset.mem_insert, not_or] at hk
      exact D.smul_mem _ (hej k hk.2 hk.1)
  apply hD
  refine ⟨insert i S, fun x => ⟨fun hx k hk => ?_, hsub x⟩⟩
  rcases Finset.mem_insert.mp hk with hki | hk
  · rw [hki]
    by_contra hxi
    have hx1 : x i = 1 := (zmod2_cases (x i)).resolve_left hxi
    have hy : x + unit i ∈ D := by
      refine hsub _ fun m hm => ?_
      rcases Finset.mem_insert.mp hm with hmi | hm
      · rw [hmi]; simp [hx1, unit_self, zmod2_add_self]
      · have hmk : i ≠ m := fun e => hiS (e ▸ hm)
        simp [unit_ne hmk, (hS x).mp (hCD.le hx) m hm]
    exact h1 (by have := D.add_mem hx hy; rwa [add_add_cancel'] at this)
  · exact (hS x).mp (hCD.le hx) k hk

/-! ### The counting argument -/

variable {t u : ℝ}

theorem epsC_pos (hp : Params t u) : 0 < epsC t u := by
  unfold epsC
  have := hp.t_pos; have := hp.u_lt_one
  exact lt_min (by positivity) (by linarith)

theorem epsC_le (hp : Params t u) : epsC t u ≤ 1 / 128 := by
  have ht1 : t < 1 := hp.t_lt_u.trans hp.u_lt_one
  have : t ^ 2 / 128 ≤ 1 / 128 := by have := hp.t_pos; nlinarith
  exact (min_le_left _ _).trans this

/-- The flag-rigidity threshold `κ ε / (6 M)`. -/
noncomputable def rigidity (t u : ℝ) : ℝ := kappa t u * epsC t u / (6 * Mconst t u)

/-- The code mutual-information gap `I(X; Y_E) - I(X; Y_S) = H_S - H_E` (nats). -/
noncomputable def gapSE (t u : ℝ) (C : Submodule (ZMod 2) (Word ℓ)) : ℝ :=
  condEnt lawS (rel4 t u) C - condEnt (lawE t) (rel4 t u) C

theorem dichotomy (hES : EfronStein) (hp : Params t u) (C : Submodule (ZMod 2) (Word ℓ))
    (hC : gapSE t u C < rigidity t u) (i : Fin ℓ) :
    secMom (lawW t u (1 / 2)) (rel4 t u) C i < epsC t u ∨
      1 - epsC t u < secMom (lawW t u (1 / 2)) (rel4 t u) C i := by
  have h6 := lemma6 hES hp C i
  set a := secMom (lawW t u (1 / 2)) (rel4 t u) C i
  have ha := expect_sq_mem hp C i (θ := 1 / 2) ⟨by norm_num, by norm_num⟩
  change 0 ≤ a ∧ a ≤ 1 at ha
  change a * (1 - a) ≤ 3 * Mconst t u * gapSE t u C / kappa t u at h6
  have hκ := hp.kappa_pos
  have hM := Mconst_pos hp
  have hε := epsC_pos hp
  have hε1 := epsC_le hp
  have hlt : 3 * Mconst t u * gapSE t u C / kappa t u < epsC t u / 2 := by
    rw [div_lt_iff₀ hκ]
    unfold rigidity at hC
    rw [lt_div_iff₀ (by positivity)] at hC
    nlinarith
  by_contra hc
  push_neg at hc
  nlinarith [mul_nonneg (sub_nonneg.mpr hc.1) (sub_nonneg.mpr hc.2),
    mul_nonneg hε.le (show (0 : ℝ) ≤ 1 / 128 - epsC t u by linarith)]

/-- **Theorem 1(1), flag rigidity.** For every full flag of binary linear
codes that is not made of coordinate subspaces only, some prefix code has
`I(X; Y_E) - I(X; Y_S) ≥ κ ε / (6 M)` (nats). -/
theorem flag_rigidity (hES : EfronStein) (hp : Params t u)
    (C : ℕ → Submodule (ZMod 2) (Word ℓ)) (h0 : C 0 = ⊤)
    (hle : ∀ r < ℓ, C (r + 1) ≤ C r)
    (hdim : ∀ r ≤ ℓ, Module.finrank (ZMod 2) (C r) = ℓ - r)
    (hnt : ∃ r ≤ ℓ, ¬ IsCoord (C r)) :
    ∃ r ≤ ℓ, rigidity t u ≤ gapSE t u (C r) := by
  by_contra hcon
  push_neg at hcon
  set ε := epsC t u
  set a : ℕ → Fin ℓ → ℝ := fun r i => secMom (lawW t u (1 / 2)) (rel4 t u) (C r) i
  have hε := epsC_pos hp
  have hε1 := epsC_le hp
  have hθ : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hν := lawW_ok hp hθ
  have hr := rel4_ok hp
  have dich : ∀ r ≤ ℓ, ∀ i, a r i < ε ∨ 1 - ε < a r i := fun r hr' i =>
    dichotomy hES hp (C r) (hcon r hr') i
  set known : ℕ → Finset (Fin ℓ) := fun r => Finset.univ.filter fun i => 1 - ε < a r i
  have c0 : (known 0).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    have : a 0 i = 0 := secMom_unit (ν := lawW t u (1 / 2)) (r := rel4 t u) (C 0)
      (by rw [h0]; exact Submodule.mem_top)
    rw [this]; linarith
  have cℓ : (known ℓ).card = ℓ := by
    have hbot : C ℓ = ⊥ := Submodule.finrank_eq_zero.mp (by rw [hdim ℓ le_rfl]; simp)
    have : known ℓ = Finset.univ := by
      rw [Finset.filter_eq_self]
      intro i _
      have : a ℓ i = 1 := secMom_fixed (ν := lawW t u (1 / 2)) hν hr (C ℓ) fun c hc => by
        rw [hbot, Submodule.mem_bot] at hc; rw [hc]; rfl
      rw [this]; linarith
    rw [this, Finset.card_univ, Fintype.card_fin]
  have hidx : ∀ r < ℓ, ∃ cs, Index2 (C r) (C (r + 1)) cs := fun r hr' =>
    index2_of_finrank (hle r hr') (by rw [hdim r hr'.le, hdim (r + 1) hr']; omega)
  have step : ∀ r < ℓ, (known (r + 1)).card ≤ (known r).card + 1 := by
    intro r hr'
    obtain ⟨cs, hcs⟩ := hidx r hr'
    have hdiff : (known (r + 1) \ known r).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro i hi j hj
      by_contra hij
      simp only [known, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        not_lt] at hi hj
      have hi0 := (dich r hr'.le i).resolve_right (not_lt.mpr hi.2)
      have hj0 := (dich r hr'.le j).resolve_right (not_lt.mpr hj.2)
      exact parity_step hp hcs hij le_rfl hi0.le hj0.le hi.1.le hj.1.le
    calc (known (r + 1)).card ≤ (known r ∪ (known (r + 1) \ known r)).card :=
          Finset.card_le_card fun x hx => by
            by_cases h : x ∈ known r
            · exact Finset.mem_union_left _ h
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
      _ ≤ (known r).card + (known (r + 1) \ known r).card := Finset.card_union_le _ _
      _ ≤ (known r).card + 1 := by omega
  have up : ∀ r ≤ ℓ, (known r).card ≤ r := by
    intro r
    induction r with
    | zero => intro _; rw [c0]
    | succ n ih => intro h; have := step n (by omega); have := ih (by omega); omega
  have down : ∀ k ≤ ℓ, ℓ - k ≤ (known (ℓ - k)).card := by
    intro k
    induction k with
    | zero => intro _; simp [cℓ]
    | succ n ih =>
      intro h
      have h1 := ih (by omega)
      have h2 := step (ℓ - (n + 1)) (by omega)
      rw [show ℓ - (n + 1) + 1 = ℓ - n by omega] at h2
      omega
  have cnt : ∀ r ≤ ℓ, (known r).card = r := by
    intro r hr'
    have := down (ℓ - r) (by omega)
    rw [show ℓ - (ℓ - r) = r by omega] at this
    exact le_antisymm (up r hr') this
  -- the first step out of coordinate subspaces
  have hex : ∃ r, r ≤ ℓ ∧ ¬ IsCoord (C r) := by
    obtain ⟨r, h1, h2⟩ := hnt; exact ⟨r, h1, h2⟩
  set r0 := Nat.find hex
  have hr0 := Nat.find_spec hex
  have hcoord0 : IsCoord (C 0) := ⟨∅, fun x => by rw [h0]; simp⟩
  have hr0pos : r0 ≠ 0 := by
    intro e; apply hr0.2; rw [show Nat.find hex = 0 from e]; exact hcoord0
  obtain ⟨r, hr0eq⟩ : ∃ r, r0 = r + 1 := Nat.exists_eq_succ_of_ne_zero hr0pos
  have hrl : r < ℓ := by
    have := hr0.1; rw [show Nat.find hex = r + 1 from hr0eq] at this; omega
  have hcr : IsCoord (C r) := by
    by_contra hc
    exact Nat.find_min hex (show r < r0 by omega) ⟨by omega, hc⟩
  obtain ⟨cs, hcs⟩ := hidx r hrl
  have hnc : ¬ IsCoord (C (r + 1)) := by rw [← hr0eq]; exact hr0.2
  have hsub : known (r + 1) ⊆ known r := by
    intro i hi
    simp only [known, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rcases coord_trichotomy hcr hcs hnc i with h | ⟨j, hji, hj⟩ | h
    · have : a (r + 1) i = 0 := secMom_unit (ν := lawW t u (1 / 2)) (r := rel4 t u) (C (r + 1)) h
      rw [this] at hi; linarith
    · have hb := secMom_pair hν hr (C (r + 1)) hji.symm hj (supp_lawW hp (1 / 2))
      change a (r + 1) i ≤ u ^ 2 at hb
      have hu := hp.u_lt_one
      have hu0 := hp.t_pos.trans hp.t_lt_u
      have : ε ≤ (1 - u) / 32 := min_le_right _ _
      nlinarith
    · have : a r i = 1 := secMom_fixed (ν := lawW t u (1 / 2)) hν hr (C r) h
      rw [this]; linarith
  have := Finset.card_le_card hsub
  rw [cnt r hrl.le, cnt (r + 1) hrl] at this
  omega

end FlagRigidity
end InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap
