import InfoTheory.PaperProofs.ZeroErrorSideInfoPentagonCensusSupport.CitedInputs
import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.FractionalRate
import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.Theta
import Mathlib.Data.Nat.Choose.Sum

/-!
# Toolkit: Lemma 1 and Direct Primal–Dual Bounds for `Core.lovaszTheta`

This module proves:
- **Lemma 1(a):** Homomorphism monotonicity of `chi(G^{⊠ k})`, `R₀(G)`, `χ_∞(G)`, and `ϑ(Gᶜ)`.
- **Lemma 1(b):** Cohomomorphism monotonicity of `α(G^{⊠ k})` and `Θ(G)`.
- **Lemma 1(c):** `ϑ(Gᶜ) ≤ χ_∞(G)` (from `LovaszOrProduct`) and join subadditivity
  `χ_∞(G ∨ H) ≤ χ_∞(G) + χ_∞(H)` (unconditional).
- **Lemma 1(d):** Fractional power upper bound `χ_∞(G) ≤ χ_f(G^{⊠ m})^{1/m}` (unconditional).
- **Direct primal–dual `lovaszTheta` certificates (unconditional, zero cited inputs):**
  - `lovaszTheta_compl_ge_of_psd_sum` and `chiInf_ge_of_psd_sum` (rank-sum primal lower bound
    on `ϑ(Gᶜ)` and `χ_∞(G)` via Kronecker powers).
  - `lovaszTheta_compl_ge_of_ortho_rep` and `chiInf_ge_of_ortho_rep` (equation (3) handle sum).
  - `lovaszTheta_compl_le_of_dual_sum` (equation (2) PSD-complement dual upper bound).
-/

open scoped BigOperators
open InfoTheory InfoTheory.Known
open InfoTheory.Known.Certificates.ZeroErrorSourceCodingSideInfo
open InfoTheory.PaperProofs.WitsenhausenForestSubadditivity

namespace InfoTheory.PaperProofs.ZeroErrorSideInfoPentagonCensus

/-- Multiplicative Witsenhausen rate `χ_∞(G) := 2^{R₀(G)}`. -/
noncomputable def chiInf {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  (2 : ℝ) ^ witsenhausenRate G

theorem chiInf_pos {V : Type*} [Fintype V] (G : SimpleGraph V) : 0 < chiInf G :=
  Real.rpow_pos_of_pos (by norm_num) _

theorem one_le_chiInf {V : Type*} [Fintype V] (G : SimpleGraph V) : 1 ≤ chiInf G := by
  unfold chiInf
  have h0 : (0 : ℝ) ≤ witsenhausenRate G := witsenhausenRate_nonneg G
  simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h0

theorem log2_chiInf {V : Type*} [Fintype V] (G : SimpleGraph V) :
    log2 (chiInf G) = witsenhausenRate G := by
  unfold chiInf log2
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp [h2]

theorem chiInf_le_iff {V : Type*} [Fintype V] (G : SimpleGraph V) {t : ℝ} (ht : 0 < t) :
    chiInf G ≤ t ↔ witsenhausenRate G ≤ log2 t := by
  constructor
  · intro h
    rw [← log2_chiInf G]
    exact div_le_div_of_nonneg_right (Real.log_le_log (chiInf_pos G) h)
      (Real.log_pos one_lt_two).le
  · intro h
    have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h
    have h2 : (2 : ℝ) ^ log2 t = t :=
      Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) ht
    simpa [chiInf, h2] using h1

theorem le_chiInf_iff {V : Type*} [Fintype V] (G : SimpleGraph V) {t : ℝ} (ht : 0 < t) :
    t ≤ chiInf G ↔ log2 t ≤ witsenhausenRate G := by
  constructor
  · intro h
    rw [← log2_chiInf G]
    exact div_le_div_of_nonneg_right (Real.log_le_log ht h) (Real.log_pos one_lt_two).le
  · intro h
    have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h
    have h2 : (2 : ℝ) ^ log2 t = t :=
      Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) ht
    simpa [chiInf, h2] using h1

/-- Graph join `G ∨ H` on `V ⊕ W`: disjoint union plus all edges between `V` and `W`. -/
def graphJoin {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V ⊕ W) where
  Adj p q := match p, q with
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inr u, Sum.inr v => H.Adj u v
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
  symm := ⟨by
    intro p q h
    cases p <;> cases q <;> simp_all [SimpleGraph.adj_comm]⟩
  loopless := ⟨by
    intro p; cases p <;> simp [G.loopless, H.loopless]⟩

/-! ## Lemma 1(a): Homomorphism monotonicity -/

/-- Coordinatewise strong-power homomorphism `f^{⊗ k} : G^{⊠ k} →g H^{⊠ k}`. -/
def strongPowerHom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (k : ℕ) : strongPower G k →g strongPower H k where
  toFun x i := f (x i)
  map_rel' := by
    intro x y ⟨hne, hco⟩
    refine ⟨?_, fun i => ?_⟩
    · intro heq
      apply hne
      funext i
      rcases hco i with h | hadj
      · exact h
      · exact absurd (congrFun heq i) (H.ne_of_adj (f.map_adj hadj))
    · rcases hco i with h | hadj
      · exact Or.inl (congrArg f h)
      · exact Or.inr (f.map_adj hadj)

/-- **Lemma 1(a), rate monotonicity:** `G →g H` implies `R₀(G) ≤ R₀(H)`. -/
theorem witsenhausenRate_mono_hom {V W : Type*} [Fintype V] [Fintype W] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H) :
    witsenhausenRate G ≤ witsenhausenRate H := by
  have hne : { r : ℝ | ∃ (k m : ℕ) (c : (Fin k → W) → Fin m), 0 < k ∧ 0 < m ∧
      (∀ x y, (strongPower H k).Adj x y → c x ≠ c y) ∧ r = log2 (m : ℝ) / (k : ℝ) }.Nonempty := by
    let e := Fintype.equivFin (Fin 1 → W)
    exact ⟨_, 1, Fintype.card (Fin 1 → W), e, one_pos, Fintype.card_pos,
      fun _ _ h he => h.1 (e.injective he), rfl⟩
  refine le_csInf hne ?_
  rintro r ⟨k, m, c, hk, hm, hc, rfl⟩
  exact witsenhausenRate_le_of_power_coloring G hk hm (fun x => c (strongPowerHom f k x))
    fun x y hxy => hc _ _ ((strongPowerHom f k).map_adj hxy)

/-- **Lemma 1(a), multiplicative scale:** `G →g H` implies `χ_∞(G) ≤ χ_∞(H)`. -/
theorem chiInf_mono_hom {V W : Type*} [Fintype V] [Fintype W] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H) :
    chiInf G ≤ chiInf H :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (witsenhausenRate_mono_hom f)

/-- **Lemma 1(a), Lovász theta monotonicity:** `G →g H` implies `ϑ(Gᶜ) ≤ ϑ(Hᶜ)`. -/
theorem lovaszTheta_compl_mono_hom {V W : Type*} [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H) :
    lovaszTheta Gᶜ ≤ lovaszTheta Hᶜ := by
  refine le_csInf (lovaszTheta_set_nonempty Hᶜ) ?_
  rintro t ⟨d, u, c, hu, hc, ht⟩
  refine csInf_le (lovaszTheta_set_bddBelow Gᶜ) ⟨d, fun v => u (f v), c, ⟨?_, ?_⟩, hc, ?_⟩
  · intro v; exact hu.1 (f v)
  · intro v w hvw hnot
    have hadj : G.Adj v w := by
      by_contra h
      exact hnot ⟨hvw, h⟩
    have hHadj : H.Adj (f v) (f w) := f.map_adj hadj
    exact hu.2 (f v) (f w) (H.ne_of_adj hHadj) (fun h => h.2 hHadj)
  · intro v; exact ht (f v)

/-- **Lemma 1(a), homomorphic equivalence invariance.** -/
theorem chiInf_eq_of_hom_equiv {V W : Type*} [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H) (g : H →g G) :
    chiInf G = chiInf H :=
  le_antisymm (chiInf_mono_hom f) (chiInf_mono_hom g)

theorem lovaszTheta_compl_eq_of_hom_equiv {V W : Type*} [Fintype V] [Fintype W]
    [Nonempty V] [Nonempty W] {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H) (g : H →g G) :
    lovaszTheta Gᶜ = lovaszTheta Hᶜ :=
  le_antisymm (lovaszTheta_compl_mono_hom f) (lovaszTheta_compl_mono_hom g)

/-! ## Lemma 1(b): Cohomomorphism monotonicity -/

/-- **Lemma 1(b), finite-power independence monotonicity:**
`Gᶜ →g Hᶜ` implies `α(G^{⊠ k}) ≤ α(H^{⊠ k})`. -/
theorem indepNumber_strongPower_mono_cohom {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (g : Gᶜ →g Hᶜ) (k : ℕ) :
    indepNumber (strongPower G k) ≤ indepNumber (strongPower H k) := by
  classical
  obtain ⟨S, hS, hSc⟩ := exists_indepSet_card_eq_indepNumber (strongPower G k)
  let Φ : (Fin k → V) → (Fin k → W) := fun x i => g (x i)
  have hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ i : Fin k, Hᶜ.Adj (g (x i)) (g (y i)) := by
    intro x hx y hy hxy
    have hnot : ¬ (strongPower G k).Adj x y := hS x hx y hy
    have hex : ∃ i : Fin k, x i ≠ y i ∧ ¬ G.Adj (x i) (y i) := by
      by_contra h
      push_neg at h
      exact hnot ⟨hxy, fun i => by
        by_cases hi : x i = y i
        · exact Or.inl hi
        · exact Or.inr (h i hi)⟩
    obtain ⟨i, hne, hnadj⟩ := hex
    exact ⟨i, g.map_adj ⟨hne, hnadj⟩⟩
  have hinj : Set.InjOn Φ S := by
    intro x hx y hy hxy
    by_contra hne
    obtain ⟨i, hi⟩ := hsep x hx y hy hne
    exact hi.1 (congrFun hxy i)
  rw [← hSc, ← Finset.card_image_of_injOn hinj]
  apply card_le_indepNumber
  intro a ha b hb hab
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
  have hxy : x ≠ y := fun h => hab.1 (congrArg Φ h)
  obtain ⟨i, hi⟩ := hsep x hx y hy hxy
  rcases hab.2 i with heq | hadj
  · exact hi.1 heq
  · exact hi.2 hadj

/-- **Lemma 1(b), Shannon capacity monotonicity:** `Gᶜ →g Hᶜ` implies `Θ(G) ≤ Θ(H)`. -/
theorem shannonCapacity_mono_cohom {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (g : Gᶜ →g Hᶜ) :
    shannonCapacity G ≤ shannonCapacity H := by
  refine (shannonCapacity_le_iff G).2 fun k hk => ?_
  have h1 : (indepNumber (strongPower G k) : ℝ) ≤ indepNumber (strongPower H k) := by
    exact_mod_cast indepNumber_strongPower_mono_cohom g k
  exact (Real.rpow_le_rpow (Nat.cast_nonneg _) h1 (by positivity)).trans
    (indepNumber_strongPower_rpow_le_shannonCapacity H hk)

/-! ## Lemma 1(c): Lovász theta lower bound and join subadditivity -/

/-- Proper `m`-coloring gives `ϑ(Gᶜ) ≤ m`. -/
theorem lovaszTheta_compl_le_of_coloring {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {m : ℕ} (hm : 0 < m)
    (c : V → Fin m) (hc : ∀ x y, G.Adj x y → c x ≠ c y) :
    lovaszTheta Gᶜ ≤ (m : ℝ) := by
  classical
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  let u : V → Fin m → ℝ := fun v i => if c v = i then 1 else 0
  let h : Fin m → ℝ := fun _ => 1 / Real.sqrt m
  refine csInf_le (lovaszTheta_set_bddBelow Gᶜ) ⟨m, u, h, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro v; simp [u]
  · intro v w hvw hnot
    have hadj : G.Adj v w := by
      by_contra h1; exact hnot ⟨hvw, h1⟩
    simp [u, hc v w hadj]
  · simp only [h, div_pow, one_pow, Real.sq_sqrt hmR.le, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · intro v
    have hs : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.2 hmR).ne'
    simp only [u, h, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine ⟨by positivity, ?_⟩
    rw [div_pow, Real.sq_sqrt hmR.le, one_pow, one_div_one_div]

/-- **Lemma 1(c), first part:** `ϑ(Gᶜ) ≤ χ_∞(G)` (using `LovaszOrProduct`). -/
theorem lovaszTheta_compl_le_chiInf {V : Type*} [Fintype V] [Nonempty V]
    (hLov : LovaszOrProduct V) (G : SimpleGraph V) :
    lovaszTheta Gᶜ ≤ chiInf G := by
  have hθpos : 0 < lovaszTheta Gᶜ := by
    have h1 : (1 : ℝ) ≤ indepNumber Gᶜ := by exact_mod_cast one_le_indepNumber Gᶜ
    exact zero_lt_one.trans_le (h1.trans (indepNumber_le_lovaszTheta Gᶜ))
  rw [le_chiInf_iff G hθpos]
  have hne : { r : ℝ | ∃ (k m : ℕ) (c : (Fin k → V) → Fin m), 0 < k ∧ 0 < m ∧
      (∀ x y, (strongPower G k).Adj x y → c x ≠ c y) ∧ r = log2 (m : ℝ) / (k : ℝ) }.Nonempty := by
    let e := Fintype.equivFin (Fin 1 → V)
    exact ⟨_, 1, Fintype.card (Fin 1 → V), e, one_pos, Fintype.card_pos,
      fun _ _ h he => h.1 (e.injective he), rfl⟩
  refine le_csInf hne ?_
  rintro r ⟨k, m, c, hk, hm, hc, rfl⟩
  have hcol : lovaszTheta (strongPower G k)ᶜ ≤ (m : ℝ) :=
    lovaszTheta_compl_le_of_coloring (strongPower G k) hm c hc
  rw [hLov G k] at hcol
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hlog : log2 (lovaszTheta Gᶜ ^ k) ≤ log2 (m : ℝ) :=
    div_le_div_of_nonneg_right (Real.log_le_log (pow_pos hθpos k) hcol)
      (Real.log_pos one_lt_two).le
  have hpow : log2 (lovaszTheta Gᶜ ^ k) = (k : ℝ) * log2 (lovaszTheta Gᶜ) := by
    unfold log2; rw [Real.log_pow]; ring
  rw [hpow] at hlog
  exact (le_div_iff₀ hkpos).mpr (by linarith)

/-- Helper: chromatic number of a strong power (minimum palette size). -/
private theorem exists_power_coloring_le {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {ε : ℝ} (hε : 0 < ε) :
    ∃ (C : ℝ), 1 ≤ C ∧ ∀ k : ℕ, ∃ (m : ℕ) (c : (Fin k → V) → Fin m),
      0 < m ∧ (∀ x y, (strongPower G k).Adj x y → c x ≠ c y) ∧
      (m : ℝ) ≤ C * (chiInf G + ε) ^ k := by
  have hpos : 0 < chiInf G := chiInf_pos G
  have hlt : witsenhausenRate G < log2 (chiInf G + ε) := by
    rw [← log2_chiInf G]
    exact div_lt_div_of_pos_right (Real.log_lt_log hpos (by linarith))
      (Real.log_pos one_lt_two)
  have hne : { r : ℝ | ∃ (k m : ℕ) (c : (Fin k → V) → Fin m), 0 < k ∧ 0 < m ∧
      (∀ x y, (strongPower G k).Adj x y → c x ≠ c y) ∧ r = log2 (m : ℝ) / (k : ℝ) }.Nonempty := by
    let e := Fintype.equivFin (Fin 1 → V)
    exact ⟨_, 1, Fintype.card (Fin 1 → V), e, one_pos, Fintype.card_pos,
      fun _ _ h he => h.1 (e.injective he), rfl⟩
  obtain ⟨_, ⟨k₀, m₀, c₀, hk₀, hm₀, hc₀, rfl⟩, hrate⟩ := exists_lt_of_csInf_lt hne hlt
  have hm₀le : (m₀ : ℝ) ≤ (chiInf G + ε) ^ k₀ := by
    have hk₀R : (0 : ℝ) < k₀ := by exact_mod_cast hk₀
    have h1 : log2 (m₀ : ℝ) < log2 (chiInf G + ε) * (k₀ : ℝ) := (div_lt_iff₀ hk₀R).mp hrate
    have h2 : log2 (m₀ : ℝ) < log2 ((chiInf G + ε) ^ k₀) := by
      unfold log2 at h1 ⊢
      rw [Real.log_pow]
      rwa [mul_div_assoc, mul_comm (k₀ : ℝ)]
    have h3 : Real.log (m₀ : ℝ) < Real.log ((chiInf G + ε) ^ k₀) := by
      unfold log2 at h2
      exact (div_lt_div_iff_of_pos_right (Real.log_pos one_lt_two)).mp h2
    exact (Real.log_lt_log_iff (by exact_mod_cast hm₀) (by positivity)).mp h3 |>.le
  -- Use `C = (|V| : ℝ) ^ k₀` to absorb any remainder `r < k₀`
  let C : ℝ := (Fintype.card V : ℝ) ^ k₀
  have hC1 : 1 ≤ C := by
    have hV1 : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
    exact one_le_pow₀ hV1
  refine ⟨C, hC1, fun k => ?_⟩
  let q := k / k₀
  let r := k % k₀
  have hqr : k = q * k₀ + r := (Nat.div_add_mod' k k₀).symm
  have hrlt : r < k₀ := Nat.mod_lt k hk₀
  let m := m₀ ^ q * Fintype.card V ^ r
  have hmpos : 0 < m := Nat.mul_pos (pow_pos hm₀ q) (pow_pos Fintype.card_pos r)
  -- Product coloring on `q` blocks of length `k₀` and `r` individual coordinates
  let eFin : (Fin q → Fin m₀) × (Fin r → V) ≃ Fin m :=
    Fintype.equivFinOfCardEq (by simp [m])
  let c : (Fin k → V) → Fin m := fun x =>
    eFin (fun b => c₀ (fun j => x ⟨b.val * k₀ + j.val, by
            have hb : b.val + 1 ≤ q := b.isLt
            have hj : j.val < k₀ := j.isLt
            nlinarith⟩),
          fun t => x ⟨q * k₀ + t.val, by omega⟩)
  refine ⟨m, c, hmpos, ?_, ?_⟩
  · intro x y hxy heq
    have hp := eFin.injective heq
    have hp1 := congrArg Prod.fst hp
    have hp2 := congrArg Prod.snd hp
    apply hxy.1
    funext i
    by_cases hi : i.val < q * k₀
    · let b : Fin q := ⟨i.val / k₀, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
      let j : Fin k₀ := ⟨i.val % k₀, Nat.mod_lt i.val hk₀⟩
      have hij : b.val * k₀ + j.val = i.val := by
        simpa [b, j, Nat.mul_comm] using Nat.div_add_mod i.val k₀
      let xb : Fin k₀ → V := fun j' => x ⟨b.val * k₀ + j'.val, by
        have hb : b.val + 1 ≤ q := b.isLt
        have hj' : j'.val < k₀ := j'.isLt
        nlinarith⟩
      let yb : Fin k₀ → V := fun j' => y ⟨b.val * k₀ + j'.val, by
        have hb : b.val + 1 ≤ q := b.isLt
        have hj' : j'.val < k₀ := j'.isLt
        nlinarith⟩
      have hxyb : xb = yb := by
        by_contra hne'
        exact hc₀ xb yb ⟨hne', fun j' => hxy.2 _⟩ (congrFun hp1 b)
      have hval := congrFun hxyb j
      have hfin : (⟨b.val * k₀ + j.val, by
        have hb : b.val + 1 ≤ q := b.isLt
        have hj : j.val < k₀ := j.isLt
        nlinarith⟩ : Fin k) = i := Fin.ext hij
      simpa [xb, yb, hfin] using hval
    · let t : Fin r := ⟨i.val - q * k₀, by omega⟩
      have hit : (⟨q * k₀ + t.val, by dsimp [t]; omega⟩ : Fin k) = i := Fin.ext (by dsimp [t]; omega)
      have hval := congrFun hp2 t
      simpa [hit] using hval
  · push_cast [m]
    have hVge1 : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
    have hbase : 1 ≤ chiInf G + ε := by linarith [one_le_chiInf G]
    calc (m₀ : ℝ) ^ q * (Fintype.card V : ℝ) ^ r
        ≤ ((chiInf G + ε) ^ k₀) ^ q * C := by
          refine mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hm₀le q)
            (pow_le_pow_right₀ hVge1 hrlt.le) (by positivity) (by positivity)
      _ = C * (chiInf G + ε) ^ (q * k₀) := by rw [← pow_mul, mul_comm k₀ q, mul_comm]
      _ ≤ C * (chiInf G + ε) ^ k := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact pow_le_pow_right₀ hbase (by omega)

/-- **Lemma 1(c), join subadditivity:** `χ_∞(G ∨ H) ≤ χ_∞(G) + χ_∞(H)` (unconditional). -/
theorem chiInf_join_le {V W : Type*} [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    chiInf (graphJoin G H) ≤ chiInf G + chiInf H := by
  classical
  -- Prove `chiInf (G ∨ H) ≤ chiInf G + chiInf H + 2ε` for every `ε > 0`.
  suffices h : ∀ ε > 0, chiInf (graphJoin G H) ≤ chiInf G + chiInf H + 2 * ε by
    by_contra hlt
    push_neg at hlt
    have hε : 0 < (chiInf (graphJoin G H) - (chiInf G + chiInf H)) / 3 := by linarith
    have := h _ hε
    linarith
  intro ε hε
  obtain ⟨CG, hCG1, hG⟩ := exists_power_coloring_le G hε
  obtain ⟨CH, hCH1, hH⟩ := exists_power_coloring_le H hε
  set A := chiInf G + ε
  set B := chiInf H + ε
  have hApos : 0 < A := by linarith [chiInf_pos G]
  have hBpos : 0 < B := by linarith [chiInf_pos H]
  have hABpos : 0 < A + B := by linarith
  -- Choose coloring functions for each `j`
  choose mG cG hmGpos hcG hmGle using hG
  choose mH cH hmHpos hcH hmHle using hH
  -- For any `k ≥ 1`, color `(G ∨ H)^{⊠ k}` by partitioning by the subset `S ⊆ Fin k` of `inl` coords
  have hbound : ∀ k : ℕ, 0 < k →
      witsenhausenRate (graphJoin G H) ≤
        log2 (CG * CH) / (k : ℝ) + log2 (A + B) := by
    intro k hk
    -- Palette: Σ (S : Finset (Fin k)), Fin (mG S.card) × Fin (mH (k - S.card))
    let Pal := Σ (S : Finset (Fin k)), Fin (mG S.card) × Fin (mH (k - S.card))
    let M := Fintype.card Pal
    have hMpos : 0 < M := by
      haveI : Nonempty Pal := ⟨⟨∅, ⟨⟨0, hmGpos 0⟩, ⟨0, hmHpos (k - 0)⟩⟩⟩⟩
      exact Fintype.card_pos
    let ePal : Pal ≃ Fin M := Fintype.equivFin Pal
    let mask (x : Fin k → V ⊕ W) : Finset (Fin k) :=
      Finset.univ.filter fun i => (x i).isLeft
    let v₀ : V := Classical.choice ‹Nonempty V›
    let w₀ : W := Classical.choice ‹Nonempty W›
    let eL (S : Finset (Fin k)) : Fin S.card ≃ {i : Fin k // i ∈ S} :=
      (Fintype.equivFinOfCardEq (by simp)).symm
    let eR (S : Finset (Fin k)) : Fin (k - S.card) ≃ {i : Fin k // i ∉ S} :=
      (Fintype.equivFinOfCardEq (by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin])).symm
    let xL (S : Finset (Fin k)) (x : Fin k → V ⊕ W) : Fin S.card → V := fun j =>
      match x (eL S j).1 with | Sum.inl v => v | Sum.inr _ => v₀
    let xR (S : Finset (Fin k)) (x : Fin k → V ⊕ W) : Fin (k - S.card) → W := fun j =>
      match x (eR S j).1 with | Sum.inr w => w | Sum.inl _ => w₀
    let col : (Fin k → V ⊕ W) → Fin M := fun x =>
      let S := mask x
      ePal ⟨S, (cG S.card (xL S x), cH (k - S.card) (xR S x))⟩
    have hcol : ∀ x y, (strongPower (graphJoin G H) k).Adj x y → col x ≠ col y := by
      intro x y hxy hceq
      have hpair := ePal.injective hceq
      have hmask : mask x = mask y := congrArg Sigma.fst hpair
      have hheq : HEq (cG (mask x).card (xL (mask x) x), cH (k - (mask x).card) (xR (mask x) x))
          (cG (mask y).card (xL (mask y) y), cH (k - (mask y).card) (xR (mask y) y)) :=
        (Sigma.mk.inj hpair).2
      have hpair2 : cG (mask x).card (xL (mask x) x) = cG (mask x).card (xL (mask x) y) ∧
          cH (k - (mask x).card) (xR (mask x) x) = cH (k - (mask x).card) (xR (mask x) y) := by
        have hEq : (cG (mask x).card (xL (mask x) x), cH (k - (mask x).card) (xR (mask x) x)) =
            (cG (mask x).card (xL (mask x) y), cH (k - (mask x).card) (xR (mask x) y)) := by
          refine eq_of_heq (hheq.trans ?_)
          rw [hmask]
        exact Prod.mk.inj hEq
      set S := mask x
      have hxL_eq : ∀ j : Fin S.card, x (eL S j).1 = Sum.inl (xL S x j) := by
        intro j
        have hmem : (x (eL S j).1).isLeft = true := (Finset.mem_filter.mp (eL S j).2).2
        cases h : x (eL S j).1 with
        | inl v => simp [xL, h]
        | inr w => simp [h] at hmem
      have hyL_eq : ∀ j : Fin S.card, y (eL S j).1 = Sum.inl (xL S y j) := by
        intro j
        have hmem : (eL S j).1 ∈ mask y := hmask ▸ (eL S j).2
        have hmem' : (y (eL S j).1).isLeft = true := (Finset.mem_filter.mp hmem).2
        cases h : y (eL S j).1 with
        | inl v => simp [xL, h]
        | inr w => simp [h] at hmem'
      have hxR_eq : ∀ j : Fin (k - S.card), x (eR S j).1 = Sum.inr (xR S x j) := by
        intro j
        have hmem : (eR S j).1 ∉ mask x := (eR S j).2
        have hmem' : (x (eR S j).1).isLeft = false := by
          simpa [mask] using hmem
        cases h : x (eR S j).1 with
        | inr w => simp [xR, h]
        | inl v => simp [h] at hmem'
      have hyR_eq : ∀ j : Fin (k - S.card), y (eR S j).1 = Sum.inr (xR S y j) := by
        intro j
        have hmem : (eR S j).1 ∉ mask y := hmask ▸ (eR S j).2
        have hmem' : (y (eR S j).1).isLeft = false := by
          simpa [mask] using hmem
        cases h : y (eR S j).1 with
        | inr w => simp [xR, h]
        | inl v => simp [h] at hmem'
      have hxyL : xL S x = xL S y := by
        by_contra hne'
        refine hcG S.card (xL S x) (xL S y) ⟨hne', fun j => ?_⟩ hpair2.1
        have hco := hxy.2 (eL S j).1
        rw [hxL_eq j, hyL_eq j] at hco
        rcases hco with h | h
        · exact Or.inl (Sum.inl.inj h)
        · exact Or.inr h
      have hxyR : xR S x = xR S y := by
        by_contra hne'
        refine hcH (k - S.card) (xR S x) (xR S y) ⟨hne', fun j => ?_⟩ hpair2.2
        have hco := hxy.2 (eR S j).1
        rw [hxR_eq j, hyR_eq j] at hco
        rcases hco with h | h
        · exact Or.inl (Sum.inr.inj h)
        · exact Or.inr h
      apply hxy.1
      funext i
      by_cases hi : i ∈ S
      · let j := (eL S).symm ⟨i, hi⟩
        have hj : (eL S j).1 = i := congrArg Subtype.val ((eL S).apply_symm_apply ⟨i, hi⟩)
        rw [← hj, hxL_eq j, hyL_eq j, hxyL]
      · let j := (eR S).symm ⟨i, hi⟩
        have hj : (eR S j).1 = i := congrArg Subtype.val ((eR S).apply_symm_apply ⟨i, hi⟩)
        rw [← hj, hxR_eq j, hyR_eq j, hxyR]
    -- Bound `M ≤ CG * CH * (A + B)^k` by the binomial theorem
    have hMle : (M : ℝ) ≤ CG * CH * (A + B) ^ k := by
      have hMsum : (M : ℝ) = ∑ S : Finset (Fin k), (mG S.card : ℝ) * (mH (k - S.card) : ℝ) := by
        simp [M, Pal, Fintype.card_sigma, Fintype.card_prod]
      rw [hMsum]
      calc ∑ S : Finset (Fin k), (mG S.card : ℝ) * (mH (k - S.card) : ℝ)
          ≤ ∑ S : Finset (Fin k), (CG * A ^ S.card) * (CH * B ^ (k - S.card)) := by
            refine Finset.sum_le_sum fun S _ => mul_le_mul (hmGle S.card) (hmHle (k - S.card))
              (Nat.cast_nonneg _) (by positivity)
        _ = CG * CH * ∑ S : Finset (Fin k), A ^ S.card * B ^ (k - S.card) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun S _ => by ring
        _ = CG * CH * ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * A ^ j * B ^ (k - j) := by
            congr 1
            rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
              (t := Finset.range (k + 1)) (fun S _ => Finset.mem_range.mpr
                (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)))]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hcongr : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card = j),
                A ^ S.card * B ^ (k - S.card) =
                ∑ _S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card = j),
                  A ^ j * B ^ (k - j) :=
              Finset.sum_congr rfl fun S hS => by
                rw [(Finset.mem_filter.mp hS).2]
            rw [hcongr, Finset.sum_const, nsmul_eq_mul]
            have hcard : (Finset.univ.filter (fun S : Finset (Fin k) => S.card = j)).card =
                Nat.choose k j := by
              rw [show Finset.univ.filter (fun S : Finset (Fin k) => S.card = j) =
                Finset.powersetCard j (Finset.univ : Finset (Fin k)) by
                  ext S; simp [Finset.mem_powersetCard]]
              simp
            rw [hcard]; ring
        _ = CG * CH * (A + B) ^ k := by
            congr 1
            rw [add_pow]
            refine Finset.sum_congr rfl fun j _ => by ring
    have hrate := witsenhausenRate_le_of_power_coloring (graphJoin G H) hk hMpos col hcol
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk
    have hlogM : log2 (M : ℝ) ≤ log2 (CG * CH) + (k : ℝ) * log2 (A + B) := by
      have h1 : log2 (M : ℝ) ≤ log2 (CG * CH * (A + B) ^ k) :=
        div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast hMpos) hMle)
          (Real.log_pos one_lt_two).le
      have h2 : log2 (CG * CH * (A + B) ^ k) = log2 (CG * CH) + (k : ℝ) * log2 (A + B) := by
        unfold log2
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
        ring
      linarith
    calc witsenhausenRate (graphJoin G H)
        ≤ log2 (M : ℝ) / (k : ℝ) := hrate
      _ ≤ (log2 (CG * CH) + (k : ℝ) * log2 (A + B)) / (k : ℝ) :=
          div_le_div_of_nonneg_right hlogM hkR.le
      _ = log2 (CG * CH) / (k : ℝ) + log2 (A + B) := by field_simp [hkR.ne']
  -- Let `k → ∞` to get `witsenhausenRate (G ∨ H) ≤ log2 (A + B)`
  have hrate_le : witsenhausenRate (graphJoin G H) ≤ log2 (A + B) := by
    by_contra hgt
    push_neg at hgt
    set d := witsenhausenRate (graphJoin G H) - log2 (A + B)
    have hd : 0 < d := by linarith
    obtain ⟨k, hk⟩ := exists_nat_gt (log2 (CG * CH) / d)
    have hkpos : 0 < k + 1 := Nat.succ_pos k
    have hkR : log2 (CG * CH) / d < (k + 1 : ℝ) := by linarith
    have h1 := hbound (k + 1) hkpos
    have h2 : log2 (CG * CH) / ((k + 1 : ℕ) : ℝ) < d := by
      rw [div_lt_iff₀ (by positivity)]
      have h3 := (div_lt_iff₀ hd).mp hkR
      push_cast
      linarith
    linarith
  have hchi := (chiInf_le_iff (graphJoin G H) hABpos).mpr hrate_le
  simpa [A, B, add_assoc, add_left_comm, add_comm, two_mul] using hchi

/-! ## Lemma 1(d): Fractional power upper bound -/

/-- **Lemma 1(d):** For every `m ≥ 1`, `χ_∞(G) ≤ χ_f(G^{⊠ m})^{1/m}` (unconditional). -/
theorem chiInf_le_fractionalChromatic_rpow {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {m : ℕ} (hm : 0 < m) :
    chiInf G ≤ fractionalChromatic (strongPower G m) ^ ((1 : ℝ) / (m : ℝ)) := by
  have hFpos : 0 < fractionalChromatic (strongPower G m) :=
    zero_lt_one.trans_le (one_le_fractionalChromatic _)
  have hrpowPos : 0 < fractionalChromatic (strongPower G m) ^ ((1 : ℝ) / (m : ℝ)) :=
    Real.rpow_pos_of_pos hFpos _
  rw [chiInf_le_iff G hrpowPos]
  have h := witsenhausenRate_le_fractionalBlockRate G hm
  refine h.trans_eq ?_
  unfold fractionalBlockRate log2
  rw [Real.log_rpow hFpos]
  ring

/-! ## Direct Primal–Dual Certificates for `Core.lovaszTheta` (Unconditional) -/

/-- **Primal weak duality (eq. (1)):** Any positive semidefinite matrix `X = ∑_s w_s v_s v_sᵀ`
(`w_s ≥ 0`) vanishing on all non-edges of `G` (`i ≠ j ∧ ¬ G.Adj i j`) satisfies
`1ᵀ X 1 / Tr(X) ≤ ϑ(Gᶜ)` directly against `Core.lovaszTheta` (no SDP duality axiom needed). -/
theorem lovaszTheta_compl_ge_of_psd_sum {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {r : ℕ} (w : Fin r → ℝ) (hw : ∀ s, 0 ≤ w s)
    (v : Fin r → V → ℝ)
    (hzero : ∀ i j : V, i ≠ j → ¬ G.Adj i j → ∑ s : Fin r, w s * v s i * v s j = 0)
    (htr : 0 < ∑ i : V, ∑ s : Fin r, w s * v s i * v s i) :
    (∑ i : V, ∑ j : V, ∑ s : Fin r, w s * v s i * v s j) /
      (∑ i : V, ∑ s : Fin r, w s * v s i * v s i) ≤ lovaszTheta Gᶜ := by
  refine le_csInf (lovaszTheta_set_nonempty Gᶜ) ?_
  rintro t ⟨d, u, c, hu, hc, ht⟩
  rw [div_le_iff₀ htr]
  -- Define `y i := 1 / ⟨c, u i⟩` and `z i k := y i * u i k - c k`.
  let cu : V → ℝ := fun i => ∑ k : Fin d, c k * u i k
  let y : V → ℝ := fun i => (cu i)⁻¹
  let z : V → Fin d → ℝ := fun i k => y i * u i k - c k
  -- Gram matrix `Y i j = ⟨z i, z j⟩ = y i * y j * ⟨u i, u j⟩ - 1`
  have hY : ∀ i j : V, ∑ k : Fin d, z i k * z j k =
      y i * y j * (∑ k : Fin d, u i k * u j k) - 1 := by
    intro i j
    have hcu_i : y i * cu i = 1 := inv_mul_cancel₀ (ht i).1
    have hcu_j : y j * cu j = 1 := inv_mul_cancel₀ (ht j).1
    have hexp : ∀ k : Fin d, z i k * z j k =
        y i * y j * (u i k * u j k) - y i * (c k * u i k) - y j * (c k * u j k) + c k ^ 2 := by
      intro k; dsimp [z]; ring
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change y i * y j * (∑ k, u i k * u j k) - y i * cu i - y j * cu j + ∑ k, c k ^ 2 = _
    rw [hcu_i, hcu_j, hc]; ring
  -- `0 ≤ ∑ s, w s * ∑ k, (∑ i, v s i * z i k)^2 = ∑ i j, X i j * Y i j`
  have hnonneg : 0 ≤ ∑ i : V, ∑ j : V,
      (∑ s : Fin r, w s * v s i * v s j) * (∑ k : Fin d, z i k * z j k) := by
    have hrew : ∑ i : V, ∑ j : V,
        (∑ s : Fin r, w s * v s i * v s j) * (∑ k : Fin d, z i k * z j k) =
        ∑ s : Fin r, w s * ∑ k : Fin d, (∑ i : V, v s i * z i k) ^ 2 := by
      trans ∑ s : Fin r, ∑ k : Fin d, ∑ i : V, ∑ j : V,
          w s * (v s i * z i k) * (v s j * z j k)
      · calc ∑ i : V, ∑ j : V, (∑ s : Fin r, w s * v s i * v s j) * (∑ k : Fin d, z i k * z j k)
            = ∑ i : V, ∑ j : V, ∑ s : Fin r, ∑ k : Fin d,
                w s * (v s i * z i k) * (v s j * z j k) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by ring
          _ = ∑ s : Fin r, ∑ k : Fin d, ∑ i : V, ∑ j : V,
                w s * (v s i * z i k) * (v s j * z j k) := by
              rw [Finset.sum_comm]
              trans ∑ j : V, ∑ s : Fin r, ∑ k : Fin d, ∑ i : V,
                  w s * (v s i * z i k) * (v s j * z j k)
              · refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun s _ => ?_
                rw [Finset.sum_comm]
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun s _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.sum_comm]
      · refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
    rw [hrew]
    exact Finset.sum_nonneg fun s _ =>
      mul_nonneg (hw s) (Finset.sum_nonneg fun k _ => sq_nonneg _)
  -- Bound each `(i, j)` term
  classical
  have hterm : ∀ i j : V,
      (∑ s : Fin r, w s * v s i * v s j) * (∑ k : Fin d, z i k * z j k) ≤
      (if i = j then t * (∑ s : Fin r, w s * v s i * v s i) else 0) -
        (∑ s : Fin r, w s * v s i * v s j) := by
    intro i j
    rw [hY i j]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true]
      have hnorm : ∑ k : Fin d, u i k * u i k = 1 := by
        simpa [sq] using hu.1 i
      have hXnn : 0 ≤ ∑ s : Fin r, w s * v s i * v s i :=
        Finset.sum_nonneg fun s _ => by
          have : w s * v s i * v s i = w s * (v s i) ^ 2 := by ring
          rw [this]; exact mul_nonneg (hw s) (sq_nonneg _)
      have hy2 : y i * y i ≤ t := by
        have h1 := (ht i).2
        simp only [one_div, sq, mul_inv] at h1
        simpa [y, cu] using h1
      rw [hnorm, mul_one, mul_sub, mul_one]
      nlinarith
    · simp only [hij, ite_false, zero_sub]
      by_cases hadj : G.Adj i j
      · have horth : ∑ k : Fin d, u i k * u j k = 0 :=
          hu.2 i j hij (fun h => h.2 hadj)
        rw [horth, mul_zero, zero_sub, mul_neg, mul_one]
      · rw [hzero i j hij hadj, zero_mul, neg_zero]
  have hsum : ∑ i : V, ∑ j : V,
        (∑ s : Fin r, w s * v s i * v s j) * (∑ k : Fin d, z i k * z j k) ≤
      ∑ i : V, ∑ j : V,
        ((if i = j then t * (∑ s : Fin r, w s * v s i * v s i) else 0) -
          (∑ s : Fin r, w s * v s i * v s j)) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
  have hdiag : ∑ i : V, ∑ j : V,
      ((if i = j then t * (∑ s : Fin r, w s * v s i * v s i) else 0) -
        (∑ s : Fin r, w s * v s i * v s j)) =
      t * (∑ i : V, ∑ s : Fin r, w s * v s i * v s i) -
        ∑ i : V, ∑ j : V, ∑ s : Fin r, w s * v s i * v s j := by
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      ← Finset.mul_sum]
  linarith

/-- **Unconditional primal lower bound on `χ_∞(G)` via Kronecker powers:**
Any PSD sum `X = ∑_s w_s v_s v_sᵀ` (`w_s ≥ 0`) vanishing on non-edges of `G` with `Tr(X) > 0`
satisfies `1ᵀ X 1 / Tr(X) ≤ χ_∞(G)` directly (without assuming `LovaszOrProduct`). -/
theorem chiInf_ge_of_psd_sum {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {r : ℕ} (w : Fin r → ℝ) (hw : ∀ s, 0 ≤ w s)
    (v : Fin r → V → ℝ)
    (hzero : ∀ i j : V, i ≠ j → ¬ G.Adj i j → ∑ s : Fin r, w s * v s i * v s j = 0)
    (htr : 0 < ∑ i : V, ∑ s : Fin r, w s * v s i * v s i) :
    (∑ i : V, ∑ j : V, ∑ s : Fin r, w s * v s i * v s j) /
      (∑ i : V, ∑ s : Fin r, w s * v s i * v s i) ≤ chiInf G := by
  set num := ∑ i : V, ∑ j : V, ∑ s : Fin r, w s * v s i * v s j
  set den := ∑ i : V, ∑ s : Fin r, w s * v s i * v s i
  by_cases hnum : num ≤ 0
  · exact (div_nonpos_of_nonpos_of_nonneg hnum htr.le).trans (chiInf_pos G).le
  push_neg at hnum
  have hval_pos : 0 < num / den := div_pos hnum htr
  rw [le_chiInf_iff G hval_pos]
  have hne : { q : ℝ | ∃ (k m : ℕ) (c : (Fin k → V) → Fin m), 0 < k ∧ 0 < m ∧
      (∀ x y, (strongPower G k).Adj x y → c x ≠ c y) ∧ q = log2 (m : ℝ) / (k : ℝ) }.Nonempty := by
    let e := Fintype.equivFin (Fin 1 → V)
    exact ⟨_, 1, Fintype.card (Fin 1 → V), e, one_pos, Fintype.card_pos,
      fun _ _ h he => h.1 (e.injective he), rfl⟩
  refine le_csInf hne ?_
  rintro q ⟨k, m, c, hk, hm, hc, rfl⟩
  -- Build the `k`-th Kronecker power of `X` on `Fin k → V`, indexed by `Fin (r ^ k)`
  let wk : Fin (r ^ k) → ℝ := fun idx => ∏ t : Fin k, w (finFunctionFinEquiv.symm idx t)
  let vk : Fin (r ^ k) → (Fin k → V) → ℝ := fun idx x =>
    ∏ t : Fin k, v (finFunctionFinEquiv.symm idx t) (x t)
  have hwk : ∀ idx, 0 ≤ wk idx := fun idx => Finset.prod_nonneg fun t _ => hw _
  have hXk : ∀ x y : Fin k → V,
      ∑ idx : Fin (r ^ k), wk idx * vk idx x * vk idx y =
      ∏ t : Fin k, ∑ s : Fin r, w s * v s (x t) * v s (y t) := by
    intro x y
    have hprod : ∀ idx : Fin (r ^ k), wk idx * vk idx x * vk idx y =
        ∏ t : Fin k, w (finFunctionFinEquiv.symm idx t) *
          v (finFunctionFinEquiv.symm idx t) (x t) *
          v (finFunctionFinEquiv.symm idx t) (y t) := by
      intro idx
      simp only [wk, vk, ← Finset.prod_mul_distrib]
    simp only [hprod]
    exact sum_finFunctionFinEquiv_prod (fun t s => w s * v s (x t) * v s (y t))
  have hzerok : ∀ x y : Fin k → V, x ≠ y → ¬ (strongPower G k).Adj x y →
      ∑ idx : Fin (r ^ k), wk idx * vk idx x * vk idx y = 0 := by
    intro x y hxy hnadj
    rw [hXk x y]
    have hex : ∃ t : Fin k, x t ≠ y t ∧ ¬ G.Adj (x t) (y t) := by
      by_contra h
      push_neg at h
      exact hnadj ⟨hxy, fun t => by
        by_cases ht : x t = y t
        · exact Or.inl ht
        · exact Or.inr (h t ht)⟩
    obtain ⟨t, hne, hn⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ t) (hzero (x t) (y t) hne hn)
  have htrk : ∑ x : Fin k → V, ∑ idx : Fin (r ^ k), wk idx * vk idx x * vk idx x = den ^ k := by
    simp only [hXk]
    rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (f := fun (_ : Fin k) (a : V) =>
      ∑ s : Fin r, w s * v s a * v s a)]
    simp [den]
  have hnumk : ∑ x : Fin k → V, ∑ y : Fin k → V,
      ∑ idx : Fin (r ^ k), wk idx * vk idx x * vk idx y = num ^ k := by
    simp only [hXk]
    have h1 : ∀ x : Fin k → V,
        (∑ y : Fin k → V, ∏ t : Fin k, ∑ s : Fin r, w s * v s (x t) * v s (y t)) =
        ∏ t : Fin k, ∑ b : V, ∑ s : Fin r, w s * v s (x t) * v s b := by
      intro x
      rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (f := fun (t : Fin k) (b : V) =>
        ∑ s : Fin r, w s * v s (x t) * v s b)]
    simp only [h1]
    rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (f := fun (_ : Fin k) (a : V) =>
      ∑ b : V, ∑ s : Fin r, w s * v s a * v s b)]
    simp [num]
  have hθge := lovaszTheta_compl_ge_of_psd_sum (strongPower G k) wk hwk vk hzerok
    (by rw [htrk]; exact pow_pos htr k)
  rw [hnumk, htrk, ← div_pow] at hθge
  have hθle := lovaszTheta_compl_le_of_coloring (strongPower G k) hm c hc
  have hpowle : (num / den) ^ k ≤ (m : ℝ) := hθge.trans hθle
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hlog : log2 ((num / den) ^ k) ≤ log2 (m : ℝ) :=
    div_le_div_of_nonneg_right (Real.log_le_log (pow_pos hval_pos k) hpowle)
      (Real.log_pos one_lt_two).le
  have hlogpow : log2 ((num / den) ^ k) = (k : ℝ) * log2 (num / den) := by
    unfold log2; rw [Real.log_pow]; ring
  rw [hlogpow] at hlog
  exact (le_div_iff₀ hkpos).mpr (by linarith)

/-- **Orthonormal-representation lower bound (eq. (3)):**
Given unit vectors `u : V → Fin d → ℝ` orthogonal on non-edges of `G` and a unit handle `h`,
`∑ v, ⟨h, u_v⟩² ≤ ϑ(Gᶜ)` and `≤ χ_∞(G)` (unconditional). -/
theorem lovaszTheta_compl_and_chiInf_ge_of_ortho_rep {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {d : ℕ} (u : V → Fin d → ℝ) (h : Fin d → ℝ)
    (hu_norm : ∀ v, ∑ i : Fin d, (u v i) ^ 2 = 1)
    (hu_orth : ∀ v w, v ≠ w → ¬ G.Adj v w → ∑ i : Fin d, u v i * u w i = 0)
    (hh_norm : ∑ i : Fin d, (h i) ^ 2 = 1) :
    (∑ v : V, (∑ i : Fin d, h i * u v i) ^ 2) ≤ lovaszTheta Gᶜ ∧
    (∑ v : V, (∑ i : Fin d, h i * u v i) ^ 2) ≤ chiInf G := by
  set S := ∑ v : V, (∑ i : Fin d, h i * u v i) ^ 2
  by_cases hS0 : S ≤ 0
  · have hθ : 0 ≤ lovaszTheta Gᶜ :=
      (Nat.cast_nonneg _).trans (indepNumber_le_lovaszTheta Gᶜ)
    exact ⟨hS0.trans hθ, hS0.trans (chiInf_pos G).le⟩
  push_neg at hS0
  -- Form `X_{vw} = ∑_{i : Fin d} ((⟨h, u_v⟩ u_{v,i}) * (⟨h, u_w⟩ u_{w,i}))`
  let a : V → ℝ := fun v => ∑ i : Fin d, h i * u v i
  let vec : Fin d → V → ℝ := fun i v => a v * u v i
  let w : Fin d → ℝ := fun _ => 1
  have hzero : ∀ v w', v ≠ w' → ¬ G.Adj v w' →
      ∑ i : Fin d, w i * vec i v * vec i w' = 0 := by
    intro v w' hne hnadj
    have hrew : ∑ i : Fin d, w i * vec i v * vec i w' =
        a v * a w' * ∑ i : Fin d, u v i * u w' i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by simp only [w, vec]; ring
    rw [hrew, hu_orth v w' hne hnadj, mul_zero]
  have htr : ∑ v : V, ∑ i : Fin d, w i * vec i v * vec i v = S := by
    refine Finset.sum_congr rfl fun v _ => ?_
    have hrew : ∑ i : Fin d, w i * vec i v * vec i v =
        (a v) ^ 2 * ∑ i : Fin d, (u v i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by simp only [w, vec]; ring
    rw [hrew, hu_norm v, mul_one]
  -- By Cauchy–Schwarz with unit vector `h`, `S² ≤ ∑_{v,w} X_{vw} = ‖∑_v a_v u_v‖²`
  have hnum : S ^ 2 ≤ ∑ v : V, ∑ w' : V, ∑ i : Fin d, w i * vec i v * vec i w' := by
    let p : Fin d → ℝ := fun i => ∑ v : V, a v * u v i
    have hXsum : ∑ v : V, ∑ w' : V, ∑ i : Fin d, w i * vec i v * vec i w' =
        ∑ i : Fin d, (p i) ^ 2 := by
      have h1 : ∀ i : Fin d, (p i) ^ 2 = ∑ v : V, ∑ w' : V, w i * vec i v * vec i w' := by
        intro i
        simp only [p, sq, Finset.sum_mul, Finset.mul_sum, w, vec]
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w' _ => by ring
      simp only [h1]
      calc ∑ v : V, ∑ w' : V, ∑ i : Fin d, w i * vec i v * vec i w'
          = ∑ v : V, ∑ i : Fin d, ∑ w' : V, w i * vec i v * vec i w' :=
            Finset.sum_congr rfl fun v _ => Finset.sum_comm
        _ = ∑ i : Fin d, ∑ v : V, ∑ w' : V, w i * vec i v * vec i w' := Finset.sum_comm
    have hdot : ∑ i : Fin d, h i * p i = S := by
      simp only [p, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hrew : ∑ i : Fin d, h i * (a v * u v i) = a v * ∑ i : Fin d, h i * u v i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hrew, sq]
    rw [hXsum]
    have hcs : (∑ i : Fin d, h i * p i) ^ 2 ≤ (∑ i : Fin d, (h i) ^ 2) * (∑ i : Fin d, (p i) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ h p
    rw [hdot, hh_norm, one_mul] at hcs
    exact hcs
  have hle_div : S ≤ (∑ v : V, ∑ w' : V, ∑ i : Fin d, w i * vec i v * vec i w') /
      (∑ v : V, ∑ i : Fin d, w i * vec i v * vec i v) := by
    rw [htr, le_div_iff₀ hS0, ← sq]
    exact hnum
  have h1 := lovaszTheta_compl_ge_of_psd_sum G w (fun _ => zero_le_one) vec hzero (by rw [htr]; exact hS0)
  have h2 := chiInf_ge_of_psd_sum G w (fun _ => zero_le_one) vec hzero (by rw [htr]; exact hS0)
  exact ⟨hle_div.trans h1, hle_div.trans h2⟩

/-- **Dual upper bound (eq. (2)):** If `t > 0`, `A` has `1` on the diagonal and all edges of `G`,
and `t I - A = ∑_s w_s z_s z_sᵀ` with `w_s ≥ 0`, then `ϑ(Gᶜ) ≤ t` directly against
`Core.lovaszTheta` (no spectral theorem or SDP duality needed). -/
theorem lovaszTheta_compl_le_of_dual_sum {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) {t : ℝ} (ht : 0 < t)
    (A : V → V → ℝ) (hdiag : ∀ v, A v v = 1) (hedge : ∀ v w, G.Adj v w → A v w = 1)
    {r : ℕ} (w : Fin r → ℝ) (hw : ∀ s, 0 ≤ w s) (z : Fin r → V → ℝ)
    (hfac : ∀ v w', (if v = w' then t else 0) - A v w' = ∑ s : Fin r, w s * z s v * z s w') :
    lovaszTheta Gᶜ ≤ t := by
  let st := Real.sqrt t
  have hst : 0 < st := Real.sqrt_pos.2 ht
  have hst2 : st ^ 2 = t := Real.sq_sqrt ht.le
  -- Vectors `u v ∈ ℝ^{r + 1}`: coord `0` is `1 / √t`, coord `s.succ` is `√(w s) * z s v / √t`.
  let u : V → Fin (r + 1) → ℝ := fun v =>
    Fin.cons (1 / st) (fun s => Real.sqrt (w s) * z s v / st)
  let c : Fin (r + 1) → ℝ := Fin.cons 1 (fun _ => 0)
  have hdot : ∀ v w' : V, ∑ i : Fin (r + 1), u v i * u w' i =
      (1 + ((if v = w' then t else 0) - A v w')) / t := by
    intro v w'
    rw [Fin.sum_univ_succ]
    simp only [u, Fin.cons_zero, Fin.cons_succ]
    have hsum : ∑ s : Fin r, (Real.sqrt (w s) * z s v / st) * (Real.sqrt (w s) * z s w' / st) =
        (∑ s : Fin r, w s * z s v * z s w') / t := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hws : Real.sqrt (w s) * Real.sqrt (w s) = w s := Real.mul_self_sqrt (hw s)
      have hst' : st * st = t := by rw [← sq, hst2]
      calc (Real.sqrt (w s) * z s v / st) * (Real.sqrt (w s) * z s w' / st)
          = (Real.sqrt (w s) * Real.sqrt (w s)) * z s v * z s w' / (st * st) := by ring
        _ = w s * z s v * z s w' / t := by rw [hws, hst']
    rw [hsum, ← hfac v w']
    have h0 : 1 / st * (1 / st) = 1 / t := by
      rw [one_div_mul_one_div, ← sq, hst2]
    rw [h0, ← add_div]
  refine csInf_le (lovaszTheta_set_bddBelow Gᶜ) ⟨r + 1, u, c, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro v
    have hd := hdot v v
    simp only [ite_true, hdiag v] at hd
    have hsq : ∑ i : Fin (r + 1), (u v i) ^ 2 = ∑ i : Fin (r + 1), u v i * u v i :=
      Finset.sum_congr rfl fun i _ => sq _
    rw [hsq, hd]
    field_simp [ht.ne']
    ring
  · intro v w' hne hnot
    have hadj : G.Adj v w' := by
      by_contra h1; exact hnot ⟨hne, h1⟩
    have hd := hdot v w'
    simp only [hne, ite_false, hedge v w' hadj] at hd
    rw [hd]; ring
  · rw [Fin.sum_univ_succ]
    simp [c]
  · intro v
    have hcu : ∑ i : Fin (r + 1), c i * u v i = 1 / st := by
      rw [Fin.sum_univ_succ]
      simp [c, u]
    rw [hcu]
    refine ⟨by positivity, ?_⟩
    rw [div_pow, one_pow, hst2, one_div_one_div]

end InfoTheory.PaperProofs.ZeroErrorSideInfoPentagonCensus

