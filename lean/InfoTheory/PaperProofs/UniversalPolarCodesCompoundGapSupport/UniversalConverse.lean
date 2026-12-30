import InfoTheory.PaperProofs.UniversalPolarCodesCompoundGapSupport.PrefixIdentity
import InfoTheory.PaperProofs.UniversalPolarCodesCompoundGapSupport.TwoChannel

/-!
# Theorem 1(2): the universal `Ω(1/ℓ)` converse

For the actual channels `S = BSC(p)` and `E = BEC(h₂(p))`, every invertible
kernel of size `ℓ ≥ 2`, and SC decoding with standard tie-breaking,
`C - R_G(BMS(C)) ≥ C - R_G({S, E}) ≥ c_C / ℓ`.

* Nontrivial prefix flags: flag rigidity, the prefix identity and the prefix
  converse.
* Trivial prefix flags: every synthetic channel at every depth has the
  entropy of the channel itself, so no information bit can be reliable and
  `R_G({S, E}) = 0`.
-/

open scoped BigOperators
open Filter Topology

namespace InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap
namespace UniversalConverse

open InfoTheory.Solutions.PolarCodeScalingExponent
open InfoTheory.Problems.PolarCodeScalingExponent
open CodeModel Interp BinaryF Concentration ParityCount FlagRigidity PrefixIdentity

variable {ℓ : ℕ}

/-! ### Channel equivalence -/

/-- Mutual degradation. -/
def ChEquiv (W V : FiniteBMS) : Prop := W.DegradesTo V ∧ V.DegradesTo W

theorem ChEquiv.symm {W V : FiniteBMS} (h : ChEquiv W V) : ChEquiv V W := ⟨h.2, h.1⟩

theorem ChEquiv.entropy_eq {W V : FiniteBMS} (h : ChEquiv W V) : W.entropy = V.entropy :=
  le_antisymm (FiniteBMS.entropy_le_of_degradesTo h.1) (FiniteBMS.entropy_le_of_degradesTo h.2)

theorem ChEquiv.child {W V : FiniteBMS} (h : ChEquiv W V) (G : Fin ℓ → Fin ℓ → ZMod 2)
    (a : Fin ℓ) : ChEquiv (W.child G a) (V.child G a) :=
  ⟨FiniteBMS.child_degradesTo h.1 G a, FiniteBMS.child_degradesTo h.2 G a⟩

theorem chEquiv_reliability (W : FiniteBMS) : ChEquiv W W.reliability.channel :=
  W.reliability_degradation_equivalence

/-! ### Trivial flags -/

theorem child_entropy_trivial {G K : Fin ℓ → Fin ℓ → ZMod 2}
    (hK : Function.LeftInverse (kernelWord K) (kernelWord G))
    (ht : ∀ k ≤ ℓ, IsCoord (prefixCode K k)) (W : FiniteBMS) (a : Fin ℓ) :
    (W.child G a).entropy = W.entropy := by
  have h := chEquiv_reliability W
  rw [(h.child G a).entropy_eq, h.entropy_eq]
  exact child_entropy_of_trivial W.reliability hK ht a

theorem descend_entropy_trivial {G K : Fin ℓ → Fin ℓ → ZMod 2}
    (hK : Function.LeftInverse (kernelWord K) (kernelWord G))
    (ht : ∀ k ≤ ℓ, IsCoord (prefixCode K k)) (m : ℕ) (W : FiniteBMS) (v : Fin m → Fin ℓ) :
    (descend (FiniteBMS.child G) m W v).entropy = W.entropy := by
  induction m generalizing W with
  | zero => rfl
  | succ m ih =>
    change (descend (FiniteBMS.child G) m (W.child G (v 0)) fun j => v j.succ).entropy = _
    rw [ih, child_entropy_trivial hK ht]

/-- **Trivial flag: zero compound rate.** -/
theorem compoundRate_trivial (hℓ : 0 < ℓ) {G K : Fin ℓ → Fin ℓ → ZMod 2}
    (hG : IsInvertibleKernel ℓ G)
    (hK : Function.LeftInverse (kernelWord K) (kernelWord G))
    (ht : ∀ k ≤ ℓ, IsCoord (prefixCode K k)) {F : Set FiniteBMS} {W : FiniteBMS} (hW : W ∈ F)
    (hpos : 0 < W.entropy) (D : DecoderFamily ℓ) (hD : ∀ W m A, IsStandardSC hℓ G W (D W m A)) :
    compoundRate ℓ F (scError hℓ G D) ≤ 0 := by
  refine compoundRate_le (fun W m => (seqBlockError_empty hℓ G W _).le) ?_
  rintro R hR ⟨A, hA, hconv⟩
  obtain ⟨ε, hε, hε2, hεH⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ binaryEntropy ε < W.entropy := by
    have h1 := binaryEntropy_tendsto_zero.eventually (gt_mem_nhds hpos)
    have h2 : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
      Ioo_mem_nhdsGT (by norm_num)
    obtain ⟨ε, h3, h4⟩ := (h1.and h2).exists
    exact ⟨ε, h4.1, h4.2.le, h3⟩
  obtain ⟨M, hM⟩ := hconv ε hε
  have hempty : A M = ∅ := by
    by_contra hne
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have h := leaf_entropy_le hℓ G hG W (A M) _ (hD W M (A M)) i hi (hM M le_rfl W hW) hε2
    rw [descend_entropy_trivial hK ht] at h
    linarith
  have h := hA M
  rw [hempty, Finset.card_empty, Nat.cast_zero] at h
  have hℓR : (0 : ℝ) < (ℓ : ℝ) ^ M := by positivity
  nlinarith

/-! ### Monotonicity of the compound rate in the family -/

theorem compoundRate_anti {F F' : Set FiniteBMS} (h : F ⊆ F')
    {Pe : FiniteBMS → (m : ℕ) → Finset (Fin m → Fin ℓ) → ℝ} (h0 : ∀ W m, Pe W m ∅ ≤ 0) :
    compoundRate ℓ F' Pe ≤ compoundRate ℓ F Pe := by
  refine compoundRate_le h0 ?_
  rintro R hR ⟨A, hA, hconv⟩
  refine le_compoundRate hR ⟨A, hA, fun ε hε => ?_⟩
  obtain ⟨M, hM⟩ := hconv ε hε
  exact ⟨M, fun m hm W hW => hM m hm W (h hW)⟩

/-! ### The channels `BSC(p)` and `BEC(e)` -/

/-- The binary erasure channel with erasure probability `e`; `none` is the
erasure symbol. -/
def bec (e : ℝ) (h0 : 0 ≤ e) (h1 : e ≤ 1) : FiniteBMS where
  Output := Option (ZMod 2)
  channel :=
    { trans := fun b y => match y with
        | none => e
        | some v => if v = b then 1 - e else 0
      nonneg := fun b y => by
        cases y with
        | none => exact h0
        | some v => dsimp only; split_ifs <;> linarith
      sum_one := fun b => by
        rw [Fintype.sum_option]
        simp }
  flip := Option.map (· + 1)
  flip_involutive := fun y => by
    cases y with
    | none => rfl
    | some v =>
      simp only [Option.map_some, add_assoc, show (1 : ZMod 2) + 1 = 0 by decide, add_zero]
  trans_flip := fun b y => by
    cases y with
    | none => rfl
    | some v => simp

variable {t u : ℝ}

/-- `S` on the four labels. -/
noncomputable def RS (hp : Params t u) : ReliabilityLabels (Fin 4) where
  law := ⟨lawS, lawS_ok.1, lawS_ok.2⟩
  crossover l := (1 - rel4 t u l) / 2
  crossover_nonneg l := by linarith [(rel4_ok hp l).2]
  crossover_le_half l := by linarith [(rel4_ok hp l).1]

/-- `E` on the four labels. -/
noncomputable def RE (hp : Params t u) : ReliabilityLabels (Fin 4) where
  law := ⟨lawE t, (lawE_ok hp).1, (lawE_ok hp).2⟩
  crossover l := (1 - rel4 t u l) / 2
  crossover_nonneg l := by linarith [(rel4_ok hp l).2]
  crossover_le_half l := by linarith [(rel4_ok hp l).1]

theorem relOf_RS (hp : Params t u) : relOf (RS hp) = rel4 t u := by
  funext l; simp only [relOf, RS]; ring

theorem relOf_RE (hp : Params t u) : relOf (RE hp) = rel4 t u := by
  funext l; simp only [relOf, RE]; ring

theorem bsc_equiv_RS (hp : Params t u) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (htp : t = 1 - 2 * p) :
    ChEquiv (FiniteBMS.ofBsc p h0 h1) (RS hp).channel := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  constructor
  · refine ⟨⟨fun (y : Bool) (o : ZMod 2 × Fin 4) =>
      if o.2 = 0 ∧ o.1 = (if y then 1 else 0) then 1 else 0,
      fun y o => by beta_reduce; split_ifs <;> norm_num, fun y => ?_⟩, ?_⟩
    · change ∑ o : ZMod 2 × Fin 4, _ = _
      rw [Fintype.sum_prod_type, zmodTwo_sum]
      cases y <;> simp
    · rintro b ⟨v, l⟩
      change _ = ∑ y : Bool, _
      rw [ReliabilityLabels.channel_trans, Fintype.sum_bool]
      rcases zmodTwo_eq_zero_or_one b with rfl | rfl <;>
        rcases zmodTwo_eq_zero_or_one v with rfl | rfl <;> fin_cases l <;>
          simp [FiniteBMS.ofBsc, bsc, RS, lawS, rel4, ReliabilityLabels.noise, h11, htp] <;> ring
  · refine ⟨⟨fun (o : ZMod 2 × Fin 4) (y : Bool) => if y = decide (o.1 = 1) then 1 else 0,
      fun y o => by beta_reduce; split_ifs <;> norm_num, fun y => ?_⟩, ?_⟩
    · change ∑ o : Bool, _ = _
      simp
    · intro b y
      change _ = ∑ o : ZMod 2 × Fin 4, _
      rw [Fintype.sum_prod_type, zmodTwo_sum]
      simp only [Fin.sum_univ_four, ReliabilityLabels.channel_trans]
      rcases zmodTwo_eq_zero_or_one b with rfl | rfl <;> cases y <;>
          simp [FiniteBMS.ofBsc, bsc, RS, lawS, rel4, ReliabilityLabels.noise, h11, htp] <;> ring

theorem bec_equiv_RE (hp : Params t u) {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1)
    (hte : fb t / Real.log 2 = 1 - e) : ChEquiv (bec e h0 h1) (RE hp).channel := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  constructor
  · refine ⟨⟨fun (y : Option (ZMod 2)) (o : ZMod 2 × Fin 4) => match y with
        | none => if o.2 = 2 then 1 / 2 else 0
        | some w => if o.2 = 3 ∧ o.1 = w then 1 else 0,
      fun y o => by cases y <;> dsimp only <;> split_ifs <;> norm_num, fun y => ?_⟩, ?_⟩
    · change ∑ o : ZMod 2 × Fin 4, _ = _
      rw [Fintype.sum_prod_type, zmodTwo_sum]
      cases y with
      | none => simp; norm_num
      | some w =>
        rcases zmodTwo_eq_zero_or_one w with rfl | rfl <;> simp
    · rintro b ⟨v, l⟩
      change _ = ∑ y : Option (ZMod 2), _
      rw [ReliabilityLabels.channel_trans, Fintype.sum_option, zmodTwo_sum]
      rcases zmodTwo_eq_zero_or_one b with rfl | rfl <;>
        rcases zmodTwo_eq_zero_or_one v with rfl | rfl <;> fin_cases l <;>
          simp [bec, RE, lawE, rel4, ReliabilityLabels.noise, h11, hte] <;> (try left) <;> ring
  · refine ⟨⟨fun (o : ZMod 2 × Fin 4) (y : Option (ZMod 2)) =>
        if y = (if o.2 = 3 then some o.1 else none) then 1 else 0,
      fun y o => by beta_reduce; positivity, fun y => ?_⟩, ?_⟩
    · change ∑ o : Option (ZMod 2), _ = _
      simp
    · intro b y
      change _ = ∑ o : ZMod 2 × Fin 4, _
      rw [Fintype.sum_prod_type, zmodTwo_sum]
      simp only [Fin.sum_univ_four, ReliabilityLabels.channel_trans]
      cases y with
      | none =>
        rcases zmodTwo_eq_zero_or_one b with rfl | rfl <;>
          simp [bec, RE, lawE, rel4, ReliabilityLabels.noise, h11, hte] <;> (try left) <;> ring
      | some w =>
        rcases zmodTwo_eq_zero_or_one b with rfl | rfl <;>
          rcases zmodTwo_eq_zero_or_one w with rfl | rfl <;>
            simp [bec, RE, lawE, rel4, ReliabilityLabels.noise, h11, hte]

/-! ### The code gap is a prefix-entropy gap -/

theorem sum_castLE_eq_filter {k : ℕ} (hk : k ≤ ℓ) (f : Fin ℓ → ℝ) :
    ∑ a : Fin k, f (Fin.castLE hk a) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => i.val < k), f i := by
  have h : Finset.univ.filter (fun i : Fin ℓ => i.val < k) =
      Finset.univ.map (Fin.castLEEmb hk) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hi; exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
    · rintro ⟨a, rfl⟩; exact a.2
  rw [h, Finset.sum_map]
  rfl

/-- `I(X_{C_k}; Y_E) - I(X_{C_k}; Y_S) = Σ_{i<k} (H_i(E) - H_i(S))`, for any
channels `S`, `E` equivalent to the labelled ones. -/
theorem gapSE_prefixCode (hp : Params t u) {S E : FiniteBMS} (hS : ChEquiv S (RS hp).channel)
    (hE : ChEquiv E (RE hp).channel) (hSE : S.entropy = E.entropy)
    {G K : Fin ℓ → Fin ℓ → ZMod 2} (hK : Function.LeftInverse (kernelWord K) (kernelWord G))
    {k : ℕ} (hk : k ≤ ℓ) :
    gapSE t u (prefixCode K k) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => i.val < k),
        ((E.child G i).entropy - (S.child G i).entropy)) * Real.log 2 := by
  have h1 := condEnt_prefixCode (RS hp) hK hk
  have h2 := condEnt_prefixCode (RE hp) hK hk
  rw [relOf_RS, ← hS.entropy_eq] at h1
  rw [relOf_RE, ← hE.entropy_eq] at h2
  simp only [← (hS.child G _).entropy_eq] at h1
  simp only [← (hE.child G _).entropy_eq] at h2
  unfold gapSE
  change condEnt lawS _ _ = _ at h1
  change condEnt (lawE t) _ _ = _ at h2
  rw [h1, h2, hSE, Finset.sum_sub_distrib, ← sum_castLE_eq_filter hk fun i => (E.child G i).entropy,
    ← sum_castLE_eq_filter hk fun i => (S.child G i).entropy]
  ring

/-! ### Constants as printed -/

/-- `f(z) = 1 - h₂((1-z)/2)`. -/
noncomputable def fbits (z : ℝ) : ℝ := 1 - binaryEntropy ((1 - z) / 2)

theorem fbits_eq {z : ℝ} (h0 : -1 ≤ z) (h1 : z ≤ 1) : fbits z = fb z / Real.log 2 := by
  have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  unfold fbits fb
  rw [Known.binaryEntropy_eq_binEntropy (by linarith) (by linarith),
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    show 1 - (1 - z) / 2 = (1 + z) / 2 by ring]
  field_simp
  ring

/-- `κ_C = t² u² (u² - t²) / (24 (ln 2)² f(u))`. -/
noncomputable def kappaC (t u : ℝ) : ℝ :=
  t ^ 2 * u ^ 2 * (u ^ 2 - t ^ 2) / (24 * Real.log 2 ^ 2 * fbits u)

/-- `M = 16 / (c (1 - t) t² (1 - u)²)`, `c = ((1-t)/(1+t))²`. -/
noncomputable def MC (t u : ℝ) : ℝ := 16 / (((1 - t) / (1 + t)) ^ 2 * (1 - t) * t ^ 2 * (1 - u) ^ 2)

/-- `ε = min(t²/128, (1-u)/32)`. -/
noncomputable def epsilonC (t u : ℝ) : ℝ := min (t ^ 2 / 128) ((1 - u) / 32)

/-- The flag-rigidity constant `κ_C ε / (6 M)` at `t = 1 - 2p`, `u = (1+t)/2`. -/
noncomputable def rigidityC (p : ℝ) : ℝ :=
  let t := 1 - 2 * p
  let u := (1 + t) / 2
  kappaC t u * epsilonC t u / (6 * MC t u)

/-- `c_C = min(C, κ_C ε / (6 M))` with `C = 1 - h₂(p)`. -/
noncomputable def cC (p : ℝ) : ℝ := min (1 - binaryEntropy p) (rigidityC p)

theorem params_of (p : ℝ) (h0 : 0 < p) (h1 : p < 1 / 2) :
    Params (1 - 2 * p) ((1 + (1 - 2 * p)) / 2) :=
  ⟨by linarith, by linarith, by linarith⟩

theorem rigidityC_eq {p : ℝ} (h0 : 0 < p) (h1 : p < 1 / 2) :
    rigidityC p * Real.log 2 = rigidity (1 - 2 * p) ((1 + (1 - 2 * p)) / 2) := by
  have hp := params_of p h0 h1
  have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hf := hp.fb_u_pos
  have hM : MC (1 - 2 * p) ((1 + (1 - 2 * p)) / 2) = Mconst (1 - 2 * p) ((1 + (1 - 2 * p)) / 2) := rfl
  have he : epsilonC (1 - 2 * p) ((1 + (1 - 2 * p)) / 2) =
    epsC (1 - 2 * p) ((1 + (1 - 2 * p)) / 2) := rfl
  have hk : kappaC (1 - 2 * p) ((1 + (1 - 2 * p)) / 2) * Real.log 2 =
      kappa (1 - 2 * p) ((1 + (1 - 2 * p)) / 2) := by
    unfold kappaC kappa
    rw [fbits_eq (by linarith) (by linarith)]
    field_simp
  unfold rigidityC rigidity
  simp only
  rw [hM, he, ← hk]
  ring

theorem rigidityC_pos {p : ℝ} (h0 : 0 < p) (h1 : p < 1 / 2) : 0 < rigidityC p := by
  have hp := params_of p h0 h1
  have h := rigidityC_eq h0 h1
  have hr : 0 < rigidity (1 - 2 * p) ((1 + (1 - 2 * p)) / 2) :=
    div_pos (mul_pos hp.kappa_pos (epsC_pos hp)) (by linarith [Mconst_pos hp])
  rw [← h] at hr
  exact (mul_pos_iff_of_pos_right (Real.log_pos one_lt_two)).mp hr

theorem binaryEntropy_lt_one {p : ℝ} (h0 : 0 < p) (h1 : p < 1 / 2) : binaryEntropy p < 1 := by
  rw [Known.binaryEntropy_eq_binEntropy h0.le (by linarith), div_lt_one (Real.log_pos one_lt_two)]
  exact Real.binEntropy_lt_log_two.mpr (by rw [← one_div]; exact h1.ne)

theorem binaryEntropy_pos' {p : ℝ} (h0 : 0 < p) (h1 : p < 1 / 2) : 0 < binaryEntropy p := by
  rw [Known.binaryEntropy_eq_binEntropy h0.le (by linarith)]
  exact div_pos (Real.binEntropy_pos h0 (by linarith)) (Real.log_pos one_lt_two)

theorem cC_pos {p : ℝ} (h0 : 0 < p) (h1 : p < 1 / 2) : 0 < cC p :=
  lt_min (by linarith [binaryEntropy_lt_one h0 h1]) (rigidityC_pos h0 h1)

/-- `S = BSC(p)`. -/
noncomputable def chS (p : ℝ) (h0 : 0 < p) (h1 : p < 1 / 2) : FiniteBMS :=
  FiniteBMS.ofBsc p h0.le (by linarith)

/-- `E = BEC(h₂(p))`. -/
noncomputable def chE (p : ℝ) (h0 : 0 < p) (h1 : p < 1 / 2) : FiniteBMS :=
  bec (binaryEntropy p) (binaryEntropy_pos' h0 h1).le (binaryEntropy_lt_one h0 h1).le

theorem chS_equiv {p : ℝ} (h0 : 0 < p) (h1 : p < 1 / 2) :
    ChEquiv (chS p h0 h1) (RS (params_of p h0 h1)).channel :=
  bsc_equiv_RS _ _ _ rfl

theorem fb_t_eq {p : ℝ} (h0 : 0 < p) (h1 : p < 1 / 2) :
    fb (1 - 2 * p) / Real.log 2 = 1 - binaryEntropy p := by
  rw [← fbits_eq (by linarith) (by linarith), fbits, show (1 - (1 - 2 * p)) / 2 = p by ring]

theorem chE_equiv {p : ℝ} (h0 : 0 < p) (h1 : p < 1 / 2) :
    ChEquiv (chE p h0 h1) (RE (params_of p h0 h1)).channel :=
  bec_equiv_RE _ _ _ (fb_t_eq h0 h1)

theorem binaryEntropy_zero' : binaryEntropy 0 = 0 := by
  rw [Known.binaryEntropy_eq_binEntropy le_rfl zero_le_one, Real.binEntropy_zero, zero_div]

theorem binaryEntropy_half' : binaryEntropy (1 / 2) = 1 := by
  rw [Known.binaryEntropy_eq_binEntropy (by norm_num) (by norm_num), one_div,
    Real.binEntropy_two_inv, div_self (Real.log_pos (by norm_num)).ne']

theorem chS_entropy {p : ℝ} (h0 : 0 < p) (h1 : p < 1 / 2) :
    (chS p h0 h1).entropy = binaryEntropy p := by
  rw [(chS_equiv h0 h1).entropy_eq, ReliabilityLabels.entropy_channel]
  simp [Fin.sum_univ_four, RS, lawS, rel4]

theorem chE_entropy {p : ℝ} (h0 : 0 < p) (h1 : p < 1 / 2) :
    (chE p h0 h1).entropy = binaryEntropy p := by
  rw [(chE_equiv h0 h1).entropy_eq, ReliabilityLabels.entropy_channel]
  have hh := binaryEntropy_half'
  rw [one_div] at hh
  simp [Fin.sum_univ_four, RE, lawE, rel4, fb_t_eq h0 h1, hh, binaryEntropy_zero']

/-- **Theorem 1(2), universal SC kernel converse.** For `0 < p < 1/2`,
`C = 1 - h₂(p)`, `S = BSC(p)`, `E = BEC(1 - C)`, every `ℓ ≥ 2`, every
invertible kernel `G`, and SC decoding with standard tie-breaking:
`C - R_G(BMS(C)) ≥ C - R_G({S, E}) ≥ c_C / ℓ`. The Efron–Stein inequality is a
hypothesis (cited). -/
theorem universal_converse (hES : EfronStein) {p : ℝ} (h0 : 0 < p) (h1 : p < 1 / 2)
    (hℓ : 2 ≤ ℓ) (G : Fin ℓ → Fin ℓ → ZMod 2) (hG : IsInvertibleKernel ℓ G)
    (D : DecoderFamily ℓ) (hD : ∀ W m A, IsStandardSC (by omega : 0 < ℓ) G W (D W m A)) :
    (1 - binaryEntropy p) - compoundRate ℓ {chS p h0 h1, chE p h0 h1}
        (scError (by omega : 0 < ℓ) G D) ≤
      (1 - binaryEntropy p) - compoundRate ℓ {W | W.entropy = binaryEntropy p}
        (scError (by omega : 0 < ℓ) G D) ∧
    cC p / ℓ ≤ (1 - binaryEntropy p) - compoundRate ℓ {chS p h0 h1, chE p h0 h1}
        (scError (by omega : 0 < ℓ) G D) := by
  have hℓ0 : 0 < ℓ := by omega
  have hℓR : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hC := binaryEntropy_lt_one h0 h1
  have hH := binaryEntropy_pos' h0 h1
  have hSH := chS_entropy h0 h1
  have hEH := chE_entropy h0 h1
  constructor
  · refine sub_le_sub_left (compoundRate_anti ?_ fun W m => (seqBlockError_empty hℓ0 G W _).le) _
    rintro W (rfl | rfl)
    · exact hSH
    · exact hEH
  obtain ⟨K, hinv⟩ := hG
  have hK := kernelWord_leftInverse hinv
  by_cases hnt : ∃ r ≤ ℓ, ¬ IsCoord (prefixCode K r)
  · have hp := params_of p h0 h1
    obtain ⟨r, hr, hgap⟩ := flag_rigidity hES hp (prefixCode K) (prefixCode_zero K)
      (fun r _ => prefixCode_le K r) (fun r hr => finrank_prefixCode hK hr) hnt
    have hSE : (chS p h0 h1).entropy = (chE p h0 h1).entropy := by rw [hSH, hEH]
    rw [gapSE_prefixCode hp (chS_equiv h0 h1) (chE_equiv h0 h1) hSE hK hr, ← rigidityC_eq h0 h1]
      at hgap
    have hgap' := le_of_mul_le_mul_right hgap (Real.log_pos one_lt_two)
    have hpc := prefix_converse hℓ0 G ⟨K, hinv⟩ (chS p h0 h1) (chE p h0 h1) hSE D hD r
    rw [hSH] at hpc
    have h3 : cC p / ℓ ≤ 1 / (ℓ : ℝ) * |∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => i.val < r),
        (((chE p h0 h1).child G i).entropy - ((chS p h0 h1).child G i).entropy)| := by
      rw [div_eq_mul_one_div, mul_comm]
      exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (hgap'.trans (le_abs_self _)))
        (by positivity)
    exact h3.trans (hpc.2.trans hpc.1)
  · push Not at hnt
    have h := compoundRate_trivial (F := {chS p h0 h1, chE p h0 h1}) (W := chS p h0 h1) hℓ0
      ⟨K, hinv⟩ hK hnt (Set.mem_insert _ _) (by rw [hSH]; exact hH) D hD
    have h3 : cC p / ℓ ≤ 1 - binaryEntropy p :=
      (div_le_self (cC_pos h0 h1).le (by linarith)).trans (min_le_left _ _)
    linarith

end UniversalConverse
end InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap
