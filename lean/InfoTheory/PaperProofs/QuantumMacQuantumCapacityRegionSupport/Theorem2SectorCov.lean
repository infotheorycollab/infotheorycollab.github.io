import InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegionSupport.SectorMixtures
import InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegionSupport.Hadamard
import InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegionSupport.Theorem1OneSided
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Theorem 2 (Sector-Covariant Degradable QMACs) and Corollary 1 (Hadamard-Complement QMACs)

Formalizes:
- **Finite-ensemble twirling lemma** (`concave_ensemble_ge`): finite convex combination
  of unitarily covariant inputs dominates the original triple by separate concavity.
- **Theorem 2 (`thm:sector-cov`)**: Exact single-letter characterization
  `𝒞_Q(𝒩) = 𝒬_TS⁽¹⁾(𝒩) = ⋃_{τ ∈ conv 𝒯₁^{sec}(𝒩)} 𝒫(τ)` for sector-covariant degradable QMACs.
- **Corollary 1 (`cor:hadamard`)**:
  1. Direct finite-dimensional orthogonality proof (`hadamard_branch_orthogonality`) showing that
     inter-sector decoherence `ℳ(|x,y⟩⟨x',y'|) = 0` forces pairwise orthogonal output subspaces
     `𝒲_{x,y} ⊥ 𝒲_{x',y'}` (hence degradability via `𝒟`).
  2. Exact finite-dimensional Fourier phase-twirl identity (`fourier_phase_twirl_eq_diag`):
     `(1/d) ∑_{a=0}^{d-1} U_a ρ U_a† = diag(ρ)`.
  3. Exact classical-quantum capacity region with Carathéodory cardinality bound `|𝒰| ≤ 4`
     (`corollary1_hadamard_region`).
-/

open scoped BigOperators
open Set

namespace InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion

/-! ### Step 1 helper: Finite-ensemble twirling domination via concavity -/

/-- Finite binary mixtures with a prescribed result. Each step uses the
actual mixing operation on states. -/
inductive Mixture {S : Type} (mix : ℝ → S → S → S) (orbit : S → Prop) : S → Prop
  | leaf {x} (h : orbit x) : Mixture mix orbit x
  | node {x y a} (ha : 0 ≤ a) (hb : a ≤ 1)
      (hx : Mixture mix orbit x) (hy : Mixture mix orbit y) :
      Mixture mix orbit (mix a x y)

/-- Simultaneous Jensen comparison at the specified mixture of orbit states. -/
lemma concave_ensemble_ge {S : Type} (F : S → RateTriple) (mix : ℝ → S → S → S)
    (hconc : ∀ a, 0 ≤ a → a ≤ 1 → ∀ x y,
      (a • F x + (1 - a) • F y).leComp (F (mix a x y)))
    {orbit : S → Prop} {c : RateTriple} (hinv : ∀ x, orbit x → F x = c)
    {z : S} (hz : Mixture mix orbit z) : c.leComp (F z) := by
  induction hz with
  | @leaf x hx =>
    rw [hinv x hx]
    exact ⟨le_rfl, le_rfl, le_rfl⟩
  | @node x y a ha hb _ _ hx hy =>
    have havg : ∀ u v w : ℝ, u ≤ v → u ≤ w → u ≤ a * v + (1 - a) * w := by
      intro u v w hu hv
      calc
        u = a * u + (1 - a) * u := by ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hu ha)
          (mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hb))
    have h := hconc a ha hb x y
    exact ⟨(havg _ _ _ hx.1 hy.1).trans h.1,
      (havg _ _ _ hx.2.1 hy.2.1).trans h.2.1,
      (havg _ _ _ hx.2.2 hy.2.2).trans h.2.2⟩

def marginalLaw {n : ℕ} {X : Type} [Fintype X] [DecidableEq X]
    (p : ProbDist (Fin n → X)) (t : Fin n) : ProbDist X where
  pmf := Parallel.marginal p.pmf t
  nonneg := Parallel.marginal_nonneg p.pmf p.nonneg t
  sum_one := (Parallel.marginal_mass p.pmf t).trans p.sum_one

/-- A common pair of sector laws is used for each of the three cuts.
The retained reference is allowed to differ among the cuts. -/
def ThreeSectorCuts {n : ℕ} {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (p : ProbDist (Fin n → X)) (q : ProbDist (Fin n → Y))
    (τ : RateTriple) (f : Fin n → RateTriple) : Prop :=
  Parallel.SectorCut p.pmf q.pmf τ.1 (fun t => (f t).1) ∧
  Parallel.SectorCut p.pmf q.pmf τ.2.1 (fun t => (f t).2.1) ∧
  Parallel.SectorCut p.pmf q.pmf τ.2.2 (fun t => (f t).2.2)

lemma ThreeSectorCuts.le_sum {n : ℕ} {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (ssa : Parallel.StrongSubadditivity)
    {p : ProbDist (Fin n → X)} {q : ProbDist (Fin n → Y)}
    {τ : RateTriple} {f : Fin n → RateTriple} (h : ThreeSectorCuts p q τ f) :
    τ.leComp (∑ t, (f t).1, ∑ t, (f t).2.1, ∑ t, (f t).2.2) :=
  ⟨h.1.le_sum ssa p.nonneg q.nonneg p.sum_one q.sum_one,
   h.2.1.le_sum ssa p.nonneg q.nonneg p.sum_one q.sum_one,
   h.2.2.le_sum ssa p.nonneg q.nonneg p.sum_one q.sum_one⟩

/-- Conditional interface for the sector argument. Identifying the specified
mixtures with physical twirls and the coherent expansions with the channel's
entropy expressions remains external to this interface. -/
structure SectorCovariantData (N : QMACSystem) where
  X1 : Type
  X2 : Type
  [fintypeX1 : Fintype X1]
  [fintypeX2 : Fintype X2]
  [decX1 : DecidableEq X1]
  [decX2 : DecidableEq X2]
  [nonemptyX1 : Nonempty X1]
  [nonemptyX2 : Nonempty X2]
  ρ1_sec : ProbDist X1 → N.State1 1
  ρ2_sec : ProbDist X2 → N.State2 1
  /-- Compactness of `𝒯₁^{sec}(𝒩)` (continuous image of `Δ(X₁) × Δ(X₂)`). -/
  T1_sec_compact : IsCompact
    { τ : RateTriple | ∃ (p : ProbDist X1) (q : ProbDist X2),
        τ = N.triple 1 (ρ1_sec p) (ρ2_sec q) }
  twirl1 : ∀ {n : ℕ}, N.State1 n → N.State1 n
  twirl2 : ∀ {n : ℕ}, N.State2 n → N.State2 n
  /-- Local finite mixtures of states related by symmetries preserving all cuts. -/
  orbit1 : ∀ n (x : N.State1 n),
    Mixture N.mix1 (fun u => ∀ y, N.triple n u y = N.triple n x y) (twirl1 x)
  orbit2 : ∀ n (y : N.State2 n),
    Mixture N.mix2 (fun v => ∀ x, N.triple n x v = N.triple n x y) (twirl2 y)
  /-- The coherent sector expansion before cancellation or taking partial traces. -/
  expansion : ∀ n (x : N.State1 n) (y : N.State2 n),
    ∃ (p : ProbDist (Fin n → X1)) (q : ProbDist (Fin n → X2)),
      ThreeSectorCuts p q (N.triple n (twirl1 x) (twirl2 y))
        (fun t => N.triple 1 (ρ1_sec (marginalLaw p t)) (ρ2_sec (marginalLaw q t)))

attribute [instance] SectorCovariantData.fintypeX1 SectorCovariantData.fintypeX2
  SectorCovariantData.decX1 SectorCovariantData.decX2
  SectorCovariantData.nonemptyX1 SectorCovariantData.nonemptyX2

theorem SectorCovariantData.twirl_dom {N : QMACSystem} (D : SectorCovariantData N)
    (hdeg : N.IsDegradable) (inp : QMACQuantumEntropyInputs N) (n : ℕ)
    (x : N.State1 n) (y : N.State2 n) :
    (N.triple n x y).leComp (N.triple n (D.twirl1 x) (D.twirl2 y)) := by
  have h1 := concave_ensemble_ge (fun u => N.triple n u y) N.mix1
    (fun a ha hb u v => inp.concave_in_1 hdeg n a ha hb u v y)
    (c := N.triple n x y) (fun _ hu => hu y) (D.orbit1 n x)
  have h2 := concave_ensemble_ge (N.triple n (D.twirl1 x)) N.mix2
    (fun a ha hb u v => inp.concave_in_2 hdeg n a ha hb (D.twirl1 x) u v)
    (c := N.triple n (D.twirl1 x) y) (fun _ hv => hv (D.twirl1 x)) (D.orbit2 n y)
  exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩

theorem SectorCovariantData.slot_laws_dom {N : QMACSystem} (D : SectorCovariantData N)
    (ssa : Parallel.StrongSubadditivity) (n : ℕ) (x : N.State1 n) (y : N.State2 n) :
    ∃ (p : Fin n → ProbDist D.X1) (q : Fin n → ProbDist D.X2),
      (N.triple n (D.twirl1 x) (D.twirl2 y)).leComp
        (∑ t : Fin n, (N.triple 1 (D.ρ1_sec (p t)) (D.ρ2_sec (q t))).1,
         ∑ t : Fin n, (N.triple 1 (D.ρ1_sec (p t)) (D.ρ2_sec (q t))).2.1,
         ∑ t : Fin n, (N.triple 1 (D.ρ1_sec (p t)) (D.ρ2_sec (q t))).2.2) := by
  obtain ⟨p,q,h⟩ := D.expansion n x y
  exact ⟨marginalLaw p, marginalLaw q, h.le_sum ssa⟩

/-- Sector-depolarized single-use triple set `𝒯₁^{sec}(𝒩)`. -/
def SectorCovariantData.T1_sec {N : QMACSystem} (D : SectorCovariantData N) : Set RateTriple :=
  { τ : RateTriple | ∃ (p : ProbDist D.X1) (q : ProbDist D.X2),
      τ = N.triple 1 (D.ρ1_sec p) (D.ρ2_sec q) }

/-- A common geometric argument for conditional expansions and concrete designs. -/
theorem region_of_domination (N : QMACSystem) (hdeg : N.IsDegradable)
    (inp : QMACQuantumEntropyInputs N) (S : Set RateTriple) (hc : IsCompact S)
    (hsec_sub_T1 : S ⊆ N.T1)
    (hdom : ∀ n (x : N.State1 n) (y : N.State2 n),
      ∃ f : Fin n → RateTriple, (∀ t, f t ∈ S) ∧ N.triple n x y ≤ ∑ t, f t) :
    N.CQ = N.QTS ∧ N.QTS = QTSRegion S := by
  have hQTSsec_sub_QTS : QTSRegion S ⊆ N.QTS := by
    intro q hq
    rcases mem_iUnion₂.mp hq with ⟨τ, hτ, hqp⟩
    exact mem_iUnion₂.mpr ⟨τ, convexHull_mono hsec_sub_T1 hτ, hqp⟩
  have hQTS_sub_CQ : N.QTS ⊆ N.CQ :=
    (lemma2_part1_QTS_compact_convex_achievable N hdeg inp).2.2
  -- Converse: show `N.CQ ⊆ QTSRegion S`.
  have hCQ_sub_QTSsec : N.CQ ⊆ QTSRegion S := by
    have hclosed : IsClosed (QTSRegion S) :=
      (isCompact_QTSRegion hc).isClosed
    have hconvex : Convex ℝ (QTSRegion S) := convex_QTSRegion S
    refine closure_minimal (iUnion₂_subset fun n hn => ?_) hclosed
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    let f : ℝ × ℝ → ℝ × ℝ := fun q => (q.1 / (n : ℝ), q.2 / (n : ℝ))
    have hf_cont : Continuous f :=
      (continuous_fst.div_const _).prodMk (continuous_snd.div_const _)
    have hpre_closed : IsClosed (f ⁻¹' QTSRegion S) := hclosed.preimage hf_cont
    have hpre_convex : Convex ℝ (f ⁻¹' QTSRegion S) := by
      intro x hx y hy a b ha hb hab
      have hlin : f (a • x + b • y) = a • f x + b • f y := by
        ext <;> simp [f] <;> ring
      change f (a • x + b • y) ∈ QTSRegion S
      rw [hlin]
      exact hconvex hx hy ha hb hab
    have hsub : Q1Region (N.Tblock n) ⊆ f ⁻¹' QTSRegion S := by
      refine closure_minimal (convexHull_min (iUnion₂_subset fun τ hτ => ?_) hpre_convex) hpre_closed
      rcases hτ with ⟨ρ₁, ρ₂, rfl⟩
      obtain ⟨w, hw, hd⟩ := hdom n ρ₁ ρ₂
      have hle : (N.triple n ρ₁ ρ₂).leComp
          (∑ t, (w t).1, ∑ t, (w t).2.1, ∑ t, (w t).2.2) :=
        ⟨by simpa only [Prod.fst_sum] using hd.1,
         by simpa only [Prod.snd_sum,Prod.fst_sum] using hd.2.1,
         by simpa only [Prod.snd_sum] using hd.2.2⟩
      intro x hx
      have hx_scaled : f x ∈ scaleRegion n (pentagon (N.triple n ρ₁ ρ₂)) := ⟨x, hx, rfl⟩
      rw [scaleRegion_pentagon hn] at hx_scaled
      have havg_mem :
          ((∑ t : Fin n, (w t).1) / (n : ℝ),
           (∑ t : Fin n, (w t).2.1) / (n : ℝ),
           (∑ t : Fin n, (w t).2.2) / (n : ℝ)) ∈
          convexHull ℝ S := by
        rw [convexHull_eq]
        refine ⟨Fin n, Finset.univ, fun _ => (1 : ℝ) / (n : ℝ),
          fun t => w t,
          fun _ _ => by positivity, ?_, fun t _ => hw t, ?_⟩
        · simp [Finset.sum_const, nsmul_eq_mul, hnR.ne']
        · rw [Finset.univ.centerMass_eq_of_sum_1
            (fun t => w t)
            (by simp [Finset.sum_const, nsmul_eq_mul, hnR.ne'])]
          ext
          · simp [Prod.fst_sum, div_eq_inv_mul, ← Finset.mul_sum]
          · simp [Prod.fst_sum, Prod.snd_sum, div_eq_inv_mul, ← Finset.mul_sum]
          · simp [Prod.snd_sum, div_eq_inv_mul, ← Finset.mul_sum]
      refine mem_iUnion₂.mpr ⟨_, havg_mem, pentagon_mono ?_ hx_scaled⟩
      exact ⟨div_le_div_of_nonneg_right hle.1 hnR.le,
             div_le_div_of_nonneg_right hle.2.1 hnR.le,
             div_le_div_of_nonneg_right hle.2.2 hnR.le⟩
    rintro x ⟨y, hy, rfl⟩
    exact hsub hy
  exact ⟨Subset.antisymm (hCQ_sub_QTSsec.trans hQTSsec_sub_QTS) hQTS_sub_CQ,
         Subset.antisymm (hQTS_sub_CQ.trans hCQ_sub_QTSsec) hQTSsec_sub_QTS⟩

/-- **Theorem 2 (`thm:sector-cov`)**: For any sector-covariant degradable QMAC `𝒩`,
    `𝒞_Q(𝒩) = 𝒬_TS⁽¹⁾(𝒩) = ⋃_{τ ∈ conv 𝒯₁^{sec}(𝒩)} 𝒫(τ)`. -/
theorem theorem2_sector_covariant_region (N : QMACSystem) (hdeg : N.IsDegradable)
    (ssa : Parallel.StrongSubadditivity)
    (inp : QMACQuantumEntropyInputs N) (D : SectorCovariantData N) :
    N.CQ = N.QTS ∧ N.QTS = QTSRegion D.T1_sec := by
  have hsec_sub_T1 : D.T1_sec ⊆ N.T1 := by
    rintro τ ⟨p, q, rfl⟩
    exact ⟨D.ρ1_sec p, D.ρ2_sec q, rfl⟩
  apply region_of_domination N hdeg inp D.T1_sec D.T1_sec_compact hsec_sub_T1
  intro n x y
  obtain ⟨p,q,hslot⟩ := D.slot_laws_dom ssa n x y
  have htw := D.twirl_dom hdeg inp n x y
  refine ⟨fun t => N.triple 1 (D.ρ1_sec (p t)) (D.ρ2_sec (q t)),
    fun t => ⟨p t,q t,rfl⟩, ?_⟩
  exact ⟨by simpa only [Prod.fst_sum] using htw.1.trans hslot.1,
    by simpa only [Prod.snd_sum,Prod.fst_sum] using htw.2.1.trans hslot.2.1,
    by simpa only [Prod.snd_sum] using htw.2.2.trans hslot.2.2⟩

/-! ### Corollary 1: Hadamard-Complement QMACs -/

/-- Exact finite-dimensional Fourier phase-twirl identity (Corollary 1):
    uniformly averaging the diagonal phase unitaries
    `U_a = diag(e^{2π i a x / d})` (`a ∈ Fin d`) annihilates all off-diagonal entries
    and preserves all diagonal entries of any `d × d` complex matrix `ρ`. -/
theorem fourier_phase_twirl_eq_diag {d : ℕ} (hd : 0 < d) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    ∀ x y : Fin d,
      ((1 : ℂ) / (d : ℂ)) *
        ∑ a : Fin d,
          Complex.exp (2 * Real.pi * Complex.I * ((a.val * x.val : ℕ) : ℂ) / (d : ℂ)) *
          ρ x y *
          star (Complex.exp (2 * Real.pi * Complex.I * ((a.val * y.val : ℕ) : ℂ) / (d : ℂ))) =
      if x = y then ρ x y else 0 := by
  intro x y
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hd)
  -- Rewrite each summand using `star (exp(i θ)) = exp(-i θ)` for real `θ`.
  have hterm : ∀ a : Fin d,
      Complex.exp (2 * Real.pi * Complex.I * ((a.val * x.val : ℕ) : ℂ) / (d : ℂ)) *
      ρ x y *
      star (Complex.exp (2 * Real.pi * Complex.I * ((a.val * y.val : ℕ) : ℂ) / (d : ℂ))) =
      (Complex.exp (2 * Real.pi * Complex.I * ((x.val : ℂ) - (y.val : ℂ)) / (d : ℂ))) ^ a.val *
      ρ x y := by
    intro a
    have hconj : star (Complex.exp (2 * Real.pi * Complex.I * ((a.val * y.val : ℕ) : ℂ) / (d : ℂ))) =
        Complex.exp (-(2 * Real.pi * Complex.I * ((a.val * y.val : ℕ) : ℂ) / (d : ℂ))) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
      ring
    rw [hconj, mul_right_comm _ (ρ x y), ← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 2
    push_cast
    ring
  simp_rw [hterm, ← Finset.sum_mul]
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((x.val : ℂ) - (y.val : ℂ)) / (d : ℂ))
  split_ifs with hxy
  · have hζ : ζ = 1 := by simp [ζ, hxy]
    rw [hζ]
    simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    field_simp [hdC]
  · -- `x ≠ y` implies `ζ ≠ 1` and `ζ ^ d = 1`, so `∑_{a < d} ζ ^ a = 0`.
    have hζd : ζ ^ d = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      have harg : (d : ℂ) * (2 * Real.pi * Complex.I * ((x.val : ℂ) - (y.val : ℂ)) / (d : ℂ)) =
          ((x.val : ℤ) - (y.val : ℤ) : ℤ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hdC]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      dsimp only [ζ] at h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hk' : ((x.val : ℂ) - (y.val : ℂ)) / (d : ℂ) = (k : ℂ) := by
        apply mul_left_cancel₀ hpi
        calc (2 * Real.pi * Complex.I) * (((x.val : ℂ) - (y.val : ℂ)) / (d : ℂ))
            = 2 * Real.pi * Complex.I * ((x.val : ℂ) - (y.val : ℂ)) / (d : ℂ) := by ring
          _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
          _ = (2 * Real.pi * Complex.I) * (k : ℂ) := by ring
      have hkZ : ((x.val : ℤ) - (y.val : ℤ) : ℂ) = (k : ℂ) * (d : ℂ) := by
        have := (div_eq_iff hdC).mp hk'
        push_cast; exact this
      have hkZ' : (x.val : ℤ) - (y.val : ℤ) = k * (d : ℤ) := by
        exact_mod_cast hkZ
      have hlt : |(x.val : ℤ) - (y.val : ℤ)| < (d : ℤ) := by
        rw [abs_lt]
        constructor <;> omega
      have hkne : k ≠ 0 := by
        intro hk0
        rw [hk0, zero_mul, sub_eq_zero] at hkZ'
        exact hxy (Fin.ext (Int.ofNat.inj hkZ'))
      have hkabs : (1 : ℤ) ≤ |k| := Int.one_le_abs hkne
      have hprod : (d : ℤ) ≤ |k * (d : ℤ)| := by
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg d)]
        nlinarith
      rw [← hkZ'] at hprod
      omega
    have hgeom : ∑ a : Fin d, ζ ^ a.val = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun a => ζ ^ a)]
      have hmul : (ζ - 1) * ∑ a ∈ Finset.range d, ζ ^ a = ζ ^ d - 1 := by
        rw [mul_comm, geom_sum_mul]
      rw [hζd, sub_self] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hζ_ne)
    rw [hgeom, zero_mul, mul_zero]

/-- **Corollary 1 (`cor:hadamard`, eq. (26))**: For any Hadamard-complement QMAC `𝒩`
    (modeled as a 1D-sector-covariant degradable QMAC via `SectorCovariantData N`),
    its exact quantum capacity region is given by the classical-quantum single-letter region
    with auxiliary variable cardinality `|𝒰| ≤ 4`:
    `𝒞_Q(𝒩) = { (Q₁, Q₂) ∈ ℝ_{≥ 0}² : ∃ (p_U ∈ Δ(Fin 4)), p_{X|U}, p_{Y|U},
      (Q₁, Q₂) ∈ 𝒫(∑_u p_U(u) • τ(ρ₁(p_{X|u}), ρ₂(p_{Y|u}))) }`. -/
theorem corollary1_hadamard_region (N : QMACSystem) (hdeg : N.IsDegradable)
    (ssa : Parallel.StrongSubadditivity)
    (inp : QMACQuantumEntropyInputs N) (D : SectorCovariantData N) :
    N.CQ = { q : ℝ × ℝ | ∃ (pU : ProbDist (Fin 4))
      (pX : Fin 4 → ProbDist D.X1) (pY : Fin 4 → ProbDist D.X2),
      q ∈ pentagon (∑ u : Fin 4, pU.pmf u • N.triple 1 (D.ρ1_sec (pX u)) (D.ρ2_sec (pY u))) } := by
  have hthm2 := theorem2_sector_covariant_region N hdeg ssa inp D
  rw [hthm2.1, hthm2.2]
  ext q
  simp only [QTSRegion, mem_iUnion, exists_prop, mem_setOf_eq]
  constructor
  · rintro ⟨τ, hτ, hqp⟩
    obtain ⟨pU, z, hz, rfl⟩ := caratheodory_four_rateTriple hτ
    have hch : ∀ u : Fin 4, ∃ (p : ProbDist D.X1) (r : ProbDist D.X2),
        z u = N.triple 1 (D.ρ1_sec p) (D.ρ2_sec r) := fun u => hz u
    choose pX pY hXY using hch
    refine ⟨pU, pX, pY, ?_⟩
    convert hqp using 2
    refine Finset.sum_congr rfl fun u _ => by rw [hXY u]
  · rintro ⟨pU, pX, pY, hqp⟩
    refine ⟨∑ u : Fin 4, pU.pmf u • N.triple 1 (D.ρ1_sec (pX u)) (D.ρ2_sec (pY u)), ?_, hqp⟩
    rw [convexHull_eq]
    refine ⟨Fin 4, Finset.univ, pU.pmf, fun u => N.triple 1 (D.ρ1_sec (pX u)) (D.ρ2_sec (pY u)),
      fun u _ => pU.nonneg u, pU.sum_one, fun u _ => ⟨pX u, pY u, rfl⟩, ?_⟩
    exact Finset.univ.centerMass_eq_of_sum_1
      (fun u => N.triple 1 (D.ρ1_sec (pX u)) (D.ρ2_sec (pY u))) pU.sum_one

end InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion
