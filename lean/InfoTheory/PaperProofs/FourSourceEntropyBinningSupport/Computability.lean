import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.BasicHelpers
import InfoTheory.Bridge.ContinuityAndShearer
import Lean.Util.CollectAxioms

/-!
# Concave-Envelope Modulus Preservation and Simplex-Grid Discretization (Theorem 6)

Proves Theorem 6 (`thm:computability`) of `main.tex`:
- **Part (a) (`concaveEnvelope_modulus_preserved`)**: If `ω : [0, 1] → ℝ≥0` is concave and
  nondecreasing and `|f(p) - f(q)| ≤ ω(TV(p, q))` on `Δ(X)`, then
  `|conc[f](p) - conc[f](q)| ≤ ω(TV(p, q))` on `Δ(X)`.
- **Part (b) (`simplex_grid_convex_decomp`, `concaveEnvelope_grid_error`,
  `nestedEnvelope_grid_error`)**: Every `q ∈ Δ(X)` is a convex combination of `m`-grid points
  `g ∈ G_m` with `TV(g, q) ≤ δ_m := min(1, ⌊|X|/2⌋ / m)`, yielding error `≤ ω(δ_m)` for single
  envelopes and `≤ ω₁(δ_m) + 2 ω₂(δ_m)` for nested envelopes.
- **Part (c) (`uniform_nested_envelope_approx`)**: For any `ε > 0` and any concave nondecreasing
  moduli `ω₁, ω₂` with `ω_i(δ) → 0` as `δ → 0`, there is a grid resolution `m ≥ 1` (depending only
  on `|X|, ω₁, ω₂, ε`) such that the finite-grid nested envelope on `G_m` approximates
  `conc[f₁ + conc[f₂]](p)` within `ε` uniformly over all `p ∈ G_m`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.FourSourceEntropyCharacterization

noncomputable section

namespace InfoTheory.PaperProofs.FourSourceEntropyBinning

/-! ### Concave envelope restricted to a subset `S ⊆ ProbDist X` -/

/-- Upper concave envelope of `f : ProbDist X → ℝ` restricted to mixtures of points in `S`. -/
def concaveEnvelopeOn {X : Type} [Fintype X] (S : Set (ProbDist X)) (f : ProbDist X → ℝ)
    (p : ProbDist X) : ℝ :=
  sSup { val : ℝ | ∃ (U : Type) (_ : Fintype U) (μ : ProbDist U) (q : U → ProbDist X),
    (∀ u, q u ∈ S) ∧ (∀ x, p.pmf x = ∑ u, μ.pmf u * (q u).pmf x) ∧
    val = ∑ u, μ.pmf u * f (q u) }

/-- The `m`-grid `G_m = { g ∈ Δ(X) : m * g(x) ∈ ℤ≥0 }` on `ProbDist X`. -/
def simplexGrid (X : Type) [Fintype X] (m : ℕ) : Set (ProbDist X) :=
  { g : ProbDist X | ∀ x : X, ∃ k : ℕ, g.pmf x = (k : ℝ) / (m : ℝ) }

/-- Grid TV resolution `δ_m = min(1, ⌊|X| / 2⌋ / m)`. -/
def gridTVRadius (X : Type) [Fintype X] (m : ℕ) : ℝ :=
  min 1 ((Fintype.card X / 2 : ℕ) / (m : ℝ))

lemma gridTVRadius_nonneg (X : Type) [Fintype X] (m : ℕ) : 0 ≤ gridTVRadius X m := by
  unfold gridTVRadius; exact le_min zero_le_one (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

lemma gridTVRadius_le_one (X : Type) [Fintype X] (m : ℕ) : gridTVRadius X m ≤ 1 :=
  min_le_left _ _

/-! ### Part (a): Concave-envelope modulus preservation -/

/-- Helper: `tvDistance p q ≤ 1` for all `p, q : ProbDist X`. -/
lemma tvDistance_le_one {X : Type} [Fintype X] (p q : ProbDist X) :
    tvDistance p q ≤ 1 := by
  rw [InfoTheory.Bridge.tvDistance_eq_one_sub_sum_min]
  have hnn : 0 ≤ ∑ x : X, min (p.pmf x) (q.pmf x) :=
    Finset.sum_nonneg fun x _ => le_min (p.nonneg x) (q.nonneg x)
  linarith

/-- Helper: `tvDistance p q ≥ 0`. -/
lemma tvDistance_nonneg' {X : Type} [Fintype X] (p q : ProbDist X) :
    0 ≤ tvDistance p q := by
  unfold tvDistance
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => abs_nonneg _)

/-- Helper: `concaveEnvelope f` is bounded above whenever `f` is bounded above on `ProbDist X`. -/
private lemma concaveEnvelope_bddAbove_of_modulus {X : Type} [Fintype X]
    (f : ProbDist X → ℝ) (ω : ℝ → ℝ)
    (hω_mono : MonotoneOn ω (Set.Icc (0 : ℝ) 1))
    (hf : ∀ p q : ProbDist X, |f p - f q| ≤ ω (tvDistance p q))
    (p : ProbDist X) :
    BddAbove { val : ℝ | ∃ (U : Type) (_ : Fintype U) (μ : ProbDist U) (q : U → ProbDist X),
      (∀ x, p.pmf x = ∑ u, μ.pmf u * (q u).pmf x) ∧
      val = ∑ u, μ.pmf u * f (q u) } := by
  refine ⟨f p + ω 1, ?_⟩
  rintro y ⟨U, _, μ, q, _, rfl⟩
  have hle : ∀ i : U, f (q i) ≤ f p + ω 1 := fun i => by
    have h1 := (abs_le.mp (hf (q i) p)).2
    have h2 := hω_mono ⟨tvDistance_nonneg' (q i) p, tvDistance_le_one (q i) p⟩ ⟨zero_le_one, le_rfl⟩ (tvDistance_le_one (q i) p)
    linarith
  calc ∑ i : U, μ.pmf i * f (q i)
      ≤ ∑ i : U, μ.pmf i * (f p + ω 1) := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hle i) (μ.nonneg i)
    _ = f p + ω 1 := by rw [← Finset.sum_mul, μ.sum_one, one_mul]

/-- **Theorem 6(a) (`thm:computability` part (a))**:
    Concave-envelope modulus preservation under total variation distance. -/
theorem concaveEnvelope_modulus_preserved {X : Type} [Fintype X]
    (f : ProbDist X → ℝ) (ω : ℝ → ℝ)
    (hω_conc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) ω)
    (hω_mono : MonotoneOn ω (Set.Icc (0 : ℝ) 1))
    (hf : ∀ p q : ProbDist X, |f p - f q| ≤ ω (tvDistance p q))
    (p p' : ProbDist X) :
    |concaveEnvelope f p - concaveEnvelope f p'| ≤ ω (tvDistance p p') := by
  have hone : ∀ a b : ProbDist X, concaveEnvelope f b - concaveEnvelope f a ≤ ω (tvDistance b a) := by
    intro a b
    let M := InfoTheory.Bridge.maxCoupling b a
    have hM_fst : M.fst = b := InfoTheory.Bridge.maxCoupling_fst b a
    have hM_snd : M.snd = a := InfoTheory.Bridge.maxCoupling_snd b a
    have hM_err : InfoTheory.Bridge.estErrorProb M id = tvDistance b a :=
      InfoTheory.Bridge.maxCoupling_estErrorProb b a
    have hne : { val : ℝ | ∃ (U : Type) (_ : Fintype U) (μ : ProbDist U) (q : U → ProbDist X),
        (∀ x, b.pmf x = ∑ u, μ.pmf u * (q u).pmf x) ∧
        val = ∑ u, μ.pmf u * f (q u) }.Nonempty := by
      refine ⟨f b, Unit, inferInstance, pointMass (), fun _ => b, fun x => by simp [pointMass], by simp [pointMass]⟩
    have hsup_le : concaveEnvelope f b ≤ concaveEnvelope f a + ω (tvDistance b a) := by
      change sSup _ ≤ concaveEnvelope f a + ω (tvDistance b a)
      refine csSup_le hne ?_
      rintro y ⟨U, _, μ, q, hmix, rfl⟩
      let K : Channel X X := fun x' =>
        if h : 0 < b.pmf x' then
          { pmf := fun x => M.pmf (x', x) / b.pmf x'
            nonneg := fun x => div_nonneg (M.nonneg (x', x)) h.le
            sum_one := by
              rw [← Finset.sum_div, div_eq_one_iff_eq h.ne']
              exact congrArg (fun d => d.pmf x') hM_fst }
        else a
      let z : U → ProbDist X := fun i => pushforward (q i) K
      have hz_mix : ∀ x : X, a.pmf x = ∑ i : U, μ.pmf i * (z i).pmf x := fun x => by
        symm
        change ∑ i : U, μ.pmf i * (∑ x' : X, (q i).pmf x' * (K x').pmf x) = a.pmf x
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        have hterm : ∀ x' : X, ∑ i : U, μ.pmf i * ((q i).pmf x' * (K x').pmf x) = M.pmf (x', x) := fun x' => by
          have hmul : ∑ i : U, μ.pmf i * ((q i).pmf x' * (K x').pmf x) =
              (∑ i : U, μ.pmf i * (q i).pmf x') * (K x').pmf x := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
          rw [hmul, ← hmix x']
          by_cases hx' : 0 < b.pmf x'
          · dsimp only [K]; rw [dif_pos hx']; exact mul_div_cancel₀ _ hx'.ne'
          · have hb0 : b.pmf x' = 0 := le_antisymm (not_lt.mp hx') (b.nonneg x')
            have hM0 : M.pmf (x', x) = 0 := by
              have hle : M.pmf (x', x) ≤ b.pmf x' := by
                have := congrArg (fun d => d.pmf x') hM_fst
                rw [← this]; exact Finset.single_le_sum (fun x'' _ => M.nonneg (x', x'')) (Finset.mem_univ x)
              linarith [M.nonneg (x', x)]
            rw [hb0, zero_mul, hM0]
        simp_rw [hterm]
        exact congrArg (fun d => d.pmf x) hM_snd
      have htv_avg : ∑ i : U, μ.pmf i * tvDistance (q i) (z i) ≤ tvDistance b a := by
        have htv_i : ∀ i : U, tvDistance (q i) (z i) ≤
            1 - ∑ x' : X, (q i).pmf x' * (K x').pmf x' := fun i => by
          rw [InfoTheory.Bridge.tvDistance_eq_one_sub_sum_min]
          have hle : ∀ x : X, (q i).pmf x * (K x).pmf x ≤ min ((q i).pmf x) ((z i).pmf x) := fun x => by
            refine le_min ?_ ?_
            · have hK1 : (K x).pmf x ≤ 1 := by
                calc (K x).pmf x ≤ ∑ y : X, (K x).pmf y := Finset.single_le_sum (fun y _ => (K x).nonneg y) (Finset.mem_univ x)
                  _ = 1 := (K x).sum_one
              nlinarith [(q i).nonneg x]
            · exact Finset.single_le_sum (fun x' _ => mul_nonneg ((q i).nonneg x') ((K x').nonneg x)) (Finset.mem_univ x)
          have hsum_le : ∑ x : X, (q i).pmf x * (K x).pmf x ≤ ∑ x : X, min ((q i).pmf x) ((z i).pmf x) :=
            Finset.sum_le_sum fun x _ => hle x
          linarith
        calc ∑ i : U, μ.pmf i * tvDistance (q i) (z i)
            ≤ ∑ i : U, μ.pmf i * (1 - ∑ x' : X, (q i).pmf x' * (K x').pmf x') :=
              Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (htv_i i) (μ.nonneg i)
          _ = 1 - ∑ x' : X, ∑ i : U, μ.pmf i * ((q i).pmf x' * (K x').pmf x') := by
              simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, μ.sum_one, Finset.mul_sum]; rw [Finset.sum_comm]
          _ = 1 - ∑ x' : X, M.pmf (x', x') := by
              congr 1; refine Finset.sum_congr rfl fun x' _ => ?_
              have hmul : ∑ i : U, μ.pmf i * ((q i).pmf x' * (K x').pmf x') =
                  (∑ i : U, μ.pmf i * (q i).pmf x') * (K x').pmf x' := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
              rw [hmul, ← hmix x']
              by_cases hx' : 0 < b.pmf x'
              · dsimp only [K]; rw [dif_pos hx']; exact mul_div_cancel₀ _ hx'.ne'
              · have hb0 : b.pmf x' = 0 := le_antisymm (not_lt.mp hx') (b.nonneg x')
                have hM0 : M.pmf (x', x') = 0 := by
                  have hle : M.pmf (x', x') ≤ b.pmf x' := by
                    have := congrArg (fun d => d.pmf x') hM_fst
                    rw [← this]; exact Finset.single_le_sum (fun x'' _ => M.nonneg (x', x'')) (Finset.mem_univ x')
                  linarith [M.nonneg (x', x')]
                rw [hb0, zero_mul, hM0]
          _ = InfoTheory.Bridge.estErrorProb M id := by
              have h1 := InfoTheory.Bridge.one_sub_estErrorProb M id
              dsimp only [id] at h1; linarith
          _ = tvDistance b a := hM_err
      have hconc_a : ∑ i : U, μ.pmf i * f (z i) ≤ concaveEnvelope f a :=
        le_csSup (concaveEnvelope_bddAbove_of_modulus f ω hω_mono hf a)
          ⟨U, inferInstance, μ, z, hz_mix, rfl⟩
      have hjensen : ∑ i : U, μ.pmf i * ω (tvDistance (q i) (z i)) ≤
          ω (∑ i : U, μ.pmf i * tvDistance (q i) (z i)) := by
        simpa [smul_eq_mul] using hω_conc.le_map_sum (fun i _ => μ.nonneg i) μ.sum_one
          (fun i _ => ⟨tvDistance_nonneg' (q i) (z i), tvDistance_le_one (q i) (z i)⟩)
      have havg_mem : ∑ i : U, μ.pmf i * tvDistance (q i) (z i) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨Finset.sum_nonneg fun i _ => mul_nonneg (μ.nonneg i) (tvDistance_nonneg' _ _),
         le_trans htv_avg (tvDistance_le_one b a)⟩
      have hmono := hω_mono havg_mem ⟨tvDistance_nonneg' b a, tvDistance_le_one b a⟩ htv_avg
      have hdiff : ∑ i : U, μ.pmf i * f (q i) - ∑ i : U, μ.pmf i * f (z i) ≤
          ∑ i : U, μ.pmf i * ω (tvDistance (q i) (z i)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← mul_sub]
        exact mul_le_mul_of_nonneg_left (abs_le.mp (hf (q i) (z i))).2 (μ.nonneg i)
      linarith
    linarith
  rw [abs_le]; constructor
  · have h := hone p p'; rw [InfoTheory.Bridge.tvDistance_comm] at h; linarith
  · exact hone p' p

/-! ### Part (b): Hypersimplex vertex decomposition and simplex-grid discretization -/

/-- Hypersimplex vertex decomposition: every `r : X → [0, 1]` with integer sum `s` is a convex
    combination of `{0, 1}` indicator vectors `e_S` with `|S| = s`. -/
private lemma hypersimplex_convex_decomp {X : Type} [Fintype X] [DecidableEq X] :
    ∀ (k : ℕ) (r : X → ℝ) (s : ℕ),
      (∀ x, 0 ≤ r x ∧ r x ≤ 1) →
      (∑ x, r x = (s : ℝ)) →
      (Finset.univ.filter (fun x : X => 0 < r x ∧ r x < 1)).card ≤ k →
      ∃ (n : ℕ) (w : Fin n → ℝ) (S : Fin n → Finset X),
        (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
        (∀ i, (S i).card = s) ∧
        (∀ x, ∑ i, w i * (if x ∈ S i then (1 : ℝ) else 0) = r x) := by
  intro k
  induction k with
  | zero =>
    intro r s hr hsum hcard
    have hempty : Finset.univ.filter (fun x : X => 0 < r x ∧ r x < 1) = ∅ :=
      Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    have h01 : ∀ x : X, r x = 0 ∨ r x = 1 := fun x => by
      by_contra h; push_neg at h
      have hmem : x ∈ Finset.univ.filter (fun x : X => 0 < r x ∧ r x < 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (hr x).1 (Ne.symm h.1),
          lt_of_le_of_ne (hr x).2 h.2⟩
      rw [hempty] at hmem; exact Finset.notMem_empty x hmem
    let S₀ : Finset X := Finset.univ.filter (fun x : X => r x = 1)
    have hS₀_card : S₀.card = s := by
      have h1 : ∑ x : X, r x = (S₀.card : ℝ) := by
        have hrew : ∀ x : X, r x = if x ∈ S₀ then 1 else 0 := fun x => by
          rcases h01 x with h | h <;> simp [S₀, h]
        simp_rw [hrew, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact Nat.cast_injective (h1.symm.trans hsum)
    refine ⟨1, fun _ => 1, fun _ => S₀, fun _ => zero_le_one, by simp, fun _ => hS₀_card, fun x => ?_⟩
    rcases h01 x with h | h <;> simp [S₀, h]
  | succ k ih =>
    intro r s hr hsum hcard
    set F := Finset.univ.filter (fun x : X => 0 < r x ∧ r x < 1)
    by_cases hF : F.card ≤ k
    · exact ih r s hr hsum hF
    · have hF_pos : 0 < F.card := by omega
      obtain ⟨a, haF⟩ := Finset.card_pos.mp hF_pos
      have ha : 0 < r a ∧ r a < 1 := (Finset.mem_filter.mp haF).2
      -- There must be a second element b ∈ F with b ≠ a, because ∑ x, r x = s is an integer!
      have hF_two : ∃ b ∈ F, b ≠ a := by
        by_contra hall; push_neg at hall
        -- Then every x ≠ a has r x ∈ {0, 1}, so ∑_{x ≠ a} r x is an integer, contradicting 0 < r a < 1!
        let T := (Finset.univ.erase a).filter (fun x => r x = 1)
        have hrest : ∑ x ∈ Finset.univ.erase a, r x = (T.card : ℝ) := by
          have hrew : ∀ x ∈ Finset.univ.erase a, r x = if x ∈ T then 1 else 0 := fun x hx => by
            have hne : x ≠ a := (Finset.mem_erase.mp hx).1
            have hnotF : x ∉ F := fun hxF => hne (hall x hxF)
            have h01 : r x = 0 ∨ r x = 1 := by
              by_contra h; push_neg at h
              exact hnotF (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                lt_of_le_of_ne (hr x).1 (Ne.symm h.1), lt_of_le_of_ne (hr x).2 h.2⟩)
            rcases h01 with h | h <;> simp [T, hx, h]
          rw [Finset.sum_congr rfl hrew, Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
            Finset.sum_const, nsmul_eq_mul, mul_one]
        have hadd := Finset.add_sum_erase Finset.univ r (Finset.mem_univ a)
        rw [hrest, hsum] at hadd
        have hlt1 : ((T.card : ℤ) : ℝ) < (s : ℝ) := by push_cast; linarith [ha.1]
        have hlt2 : (s : ℝ) < ((T.card + 1 : ℕ) : ℝ) := by push_cast; linarith [ha.2]
        have h1 : T.card < s := by exact_mod_cast hlt1
        have h2 : s < T.card + 1 := by exact_mod_cast hlt2
        omega
      obtain ⟨b, hbF, hba⟩ := hF_two
      have hb : 0 < r b ∧ r b < 1 := (Finset.mem_filter.mp hbF).2
      let tp : ℝ := min (1 - r a) (r b)
      let tm : ℝ := min (r a) (1 - r b)
      have htp_pos : 0 < tp := lt_min (by linarith [ha.2]) hb.1
      have htm_pos : 0 < tm := lt_min ha.1 (by linarith [hb.2])
      let rp : X → ℝ := fun x => if x = a then r a + tp else if x = b then r b - tp else r x
      let rm : X → ℝ := fun x => if x = a then r a - tm else if x = b then r b + tm else r x
      have hrp_bds : ∀ x, 0 ≤ rp x ∧ rp x ≤ 1 := fun x => by
        dsimp only [rp]; split_ifs with h1 h2
        · exact ⟨by linarith [ha.1], by linarith [min_le_left (1 - r a) (r b)]⟩
        · exact ⟨by linarith [min_le_right (1 - r a) (r b)], by linarith [hb.2]⟩
        · exact hr x
      have hrm_bds : ∀ x, 0 ≤ rm x ∧ rm x ≤ 1 := fun x => by
        dsimp only [rm]; split_ifs with h1 h2
        · exact ⟨by linarith [min_le_left (r a) (1 - r b)], by linarith [ha.2]⟩
        · exact ⟨by linarith [hb.1], by linarith [min_le_right (r a) (1 - r b)]⟩
        · exact hr x
      have hrp_sum : ∑ x, rp x = (s : ℝ) := by
        rw [← hsum]; have hdiff : ∑ x, (rp x - r x) = 0 := by
          have : ∀ x, rp x - r x = (if x = a then tp else 0) + (if x = b then -tp else 0) := fun x => by
            dsimp only [rp]; by_cases h1 : x = a
            · subst h1; simp [Ne.symm hba]
            · by_cases h2 : x = b
              · subst h2; simp [hba]
              · simp [h1, h2]
          simp_rw [this]; rw [Finset.sum_add_distrib]; simp
        rw [Finset.sum_sub_distrib] at hdiff; exact sub_eq_zero.mp hdiff
      have hrm_sum : ∑ x, rm x = (s : ℝ) := by
        rw [← hsum]; have hdiff : ∑ x, (rm x - r x) = 0 := by
          have : ∀ x, rm x - r x = (if x = a then -tm else 0) + (if x = b then tm else 0) := fun x => by
            dsimp only [rm]; by_cases h1 : x = a
            · subst h1; simp [Ne.symm hba]
            · by_cases h2 : x = b
              · subst h2; simp [hba]
              · simp [h1, h2]
          simp_rw [this]; rw [Finset.sum_add_distrib]; simp
        rw [Finset.sum_sub_distrib] at hdiff; exact sub_eq_zero.mp hdiff
      have hrp_card : (Finset.univ.filter (fun x : X => 0 < rp x ∧ rp x < 1)).card ≤ k := by
        have hsub : Finset.univ.filter (fun x : X => 0 < rp x ∧ rp x < 1) ⊂ F := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx => ?_, ?_⟩
          · have hx' := (Finset.mem_filter.mp hx).2
            by_cases h1 : x = a; · exact h1 ▸ haF
            · by_cases h2 : x = b; · exact h2 ▸ hbF
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [rp, h1, h2] using hx'⟩
          · intro heq
            rcases min_choice (1 - r a) (r b) with hmin | hmin
            · have ha_in : a ∈ Finset.univ.filter (fun x : X => 0 < rp x ∧ rp x < 1) := heq ▸ haF
              have ha_lt := (Finset.mem_filter.mp ha_in).2.2
              dsimp only [rp] at ha_lt; simp [tp, hmin] at ha_lt
            · have hb_in : b ∈ Finset.univ.filter (fun x : X => 0 < rp x ∧ rp x < 1) := heq ▸ hbF
              have hb_pos := (Finset.mem_filter.mp hb_in).2.1
              dsimp only [rp] at hb_pos; simp [hba, tp, hmin] at hb_pos
        have := Finset.card_lt_card hsub; omega
      have hrm_card : (Finset.univ.filter (fun x : X => 0 < rm x ∧ rm x < 1)).card ≤ k := by
        have hsub : Finset.univ.filter (fun x : X => 0 < rm x ∧ rm x < 1) ⊂ F := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx => ?_, ?_⟩
          · have hx' := (Finset.mem_filter.mp hx).2
            by_cases h1 : x = a; · exact h1 ▸ haF
            · by_cases h2 : x = b; · exact h2 ▸ hbF
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [rm, h1, h2] using hx'⟩
          · intro heq
            rcases min_choice (r a) (1 - r b) with hmin | hmin
            · have ha_in : a ∈ Finset.univ.filter (fun x : X => 0 < rm x ∧ rm x < 1) := heq ▸ haF
              have ha_pos := (Finset.mem_filter.mp ha_in).2.1
              dsimp only [rm] at ha_pos; simp [tm, hmin] at ha_pos
            · have hb_in : b ∈ Finset.univ.filter (fun x : X => 0 < rm x ∧ rm x < 1) := heq ▸ hbF
              have hb_lt := (Finset.mem_filter.mp hb_in).2.2
              dsimp only [rm] at hb_lt; simp [hba, tm, hmin] at hb_lt
        have := Finset.card_lt_card hsub; omega
      obtain ⟨np, wp, Sp, hwp_nn, hwp_sum, hSp_card, hrp_eq⟩ := ih rp s hrp_bds hrp_sum hrp_card
      obtain ⟨nm, wm, Sm, hwm_nn, hwm_sum, hSm_card, hrm_eq⟩ := ih rm s hrm_bds hrm_sum hrm_card
      let α : ℝ := tm / (tp + tm)
      let β : ℝ := tp / (tp + tm)
      have hαβ : α + β = 1 := by dsimp only [α, β]; field_simp [(add_pos htp_pos htm_pos).ne']; ring
      have hα_nn : 0 ≤ α := div_nonneg htm_pos.le (add_pos htp_pos htm_pos).le
      have hβ_nn : 0 ≤ β := div_nonneg htp_pos.le (add_pos htp_pos htm_pos).le
      let w : Fin (np + nm) → ℝ := Fin.append (fun i => α * wp i) (fun j => β * wm j)
      let S : Fin (np + nm) → Finset X := Fin.append Sp Sm
      refine ⟨np + nm, w, S, ?_, ?_, ?_, ?_⟩
      · intro i; refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
        · simp only [w, Fin.append_left]; exact mul_nonneg hα_nn (hwp_nn i₁)
        · simp only [w, Fin.append_right]; exact mul_nonneg hβ_nn (hwm_nn i₂)
      · rw [Fin.sum_univ_add]; simp only [w, Fin.append_left, Fin.append_right]
        rw [← Finset.mul_sum, ← Finset.mul_sum, hwp_sum, hwm_sum]; linarith
      · intro i; refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
        · simp only [S, Fin.append_left]; exact hSp_card i₁
        · simp only [S, Fin.append_right]; exact hSm_card i₂
      · intro x; rw [Fin.sum_univ_add]; simp only [w, S, Fin.append_left, Fin.append_right]
        simp_rw [mul_assoc, ← Finset.mul_sum, hrp_eq x, hrm_eq x]
        dsimp only [rp, rm, α, β]
        by_cases h1 : x = a
        · subst h1; simp only [↓reduceIte]; field_simp [(add_pos htp_pos htm_pos).ne']; ring
        · by_cases h2 : x = b
          · subst h2; simp only [h1, ↓reduceIte]; field_simp [(add_pos htp_pos htm_pos).ne']; ring
          · simp only [h1, h2, ↓reduceIte]; field_simp [(add_pos htp_pos htm_pos).ne']; ring

/-- **Theorem 6(b) (`thm:computability` part (b), eq. (9))**:
    Every `q : ProbDist X` is a convex combination of `m`-grid points `g ∈ G_m` with
    `TV(g, q) ≤ δ_m = min(1, ⌊|X|/2⌋ / m)`. -/
theorem simplex_grid_convex_decomp {X : Type} [Fintype X] [DecidableEq X]
    {m : ℕ} (hm : 1 ≤ m) (q : ProbDist X) :
    ∃ (n : ℕ) (w : Fin n → ℝ) (g : Fin n → ProbDist X),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      (∀ i, g i ∈ simplexGrid X m) ∧
      (∀ i, tvDistance (g i) q ≤ gridTVRadius X m) ∧
      (∀ x, ∑ i, w i * (g i).pmf x = q.pmf x) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let k : X → ℕ := fun x => Nat.floor ((m : ℝ) * q.pmf x)
  let r : X → ℝ := fun x => (m : ℝ) * q.pmf x - (k x : ℝ)
  have hr_bds : ∀ x, 0 ≤ r x ∧ r x ≤ 1 := fun x =>
    ⟨sub_nonneg.mpr (Nat.floor_le (mul_nonneg hm_pos.le (q.nonneg x))),
     le_of_lt (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _))⟩
  have hk_le : ∑ x : X, k x ≤ m := by
    have h1 : ((∑ x : X, k x : ℕ) : ℝ) ≤ (m : ℝ) := by
      push_cast
      calc ∑ x : X, (k x : ℝ) ≤ ∑ x : X, (m : ℝ) * q.pmf x :=
            Finset.sum_le_sum fun x _ => Nat.floor_le (mul_nonneg hm_pos.le (q.nonneg x))
        _ = (m : ℝ) := by rw [← Finset.mul_sum, q.sum_one, mul_one]
    exact_mod_cast h1
  let s : ℕ := m - ∑ x : X, k x
  have hr_sum : ∑ x : X, r x = (s : ℝ) := by
    dsimp only [r, s]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, q.sum_one, mul_one,
      Nat.cast_sub hk_le, Nat.cast_sum]
  obtain ⟨n, w, S, hw_nn, hw_sum, hS_card, hr_eq⟩ :=
    hypersimplex_convex_decomp (Fintype.card X) r s hr_bds hr_sum (Finset.card_le_univ _)
  let g : Fin n → ProbDist X := fun i =>
    { pmf := fun x => ((k x + if x ∈ S i then 1 else 0 : ℕ) : ℝ) / (m : ℝ)
      nonneg := fun x => div_nonneg (Nat.cast_nonneg _) hm_pos.le
      sum_one := by
        rw [← Finset.sum_div, div_eq_one_iff_eq hm_pos.ne']
        simp_rw [Nat.cast_add, Finset.sum_add_distrib]
        have h1 : ∑ x : X, ((if x ∈ S i then 1 else 0 : ℕ) : ℝ) = ((S i).card : ℝ) := by
          have : ∀ x : X, ((if x ∈ S i then 1 else 0 : ℕ) : ℝ) = if x ∈ S i then 1 else 0 := fun x => by split_ifs <;> simp
          simp_rw [this, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [h1, hS_card i]; dsimp only [s]; rw [Nat.cast_sub hk_le, Nat.cast_sum]; ring }
  refine ⟨n, w, g, hw_nn, hw_sum, ?_, ?_, ?_⟩
  · intro i x; exact ⟨k x + if x ∈ S i then 1 else 0, rfl⟩
  · intro i
    refine le_min (tvDistance_le_one (g i) q) ?_
    -- TV(g_S, q) = (1 / (2 m)) * (∑_{x ∈ S} (1 - r x) + ∑_{x ∉ S} r x) = (1 / m) ∑_{x ∉ S} r x = (1 / m) ∑_{x ∈ S} (1 - r x)
    have hdiff : ∀ x : X, |(g i).pmf x - q.pmf x| =
        (if x ∈ S i then 1 - r x else r x) / (m : ℝ) := fun x => by
      dsimp only [g, r]
      have h1 : ((k x + if x ∈ S i then 1 else 0 : ℕ) : ℝ) / (m : ℝ) - q.pmf x =
          ((if x ∈ S i then (1 : ℝ) else 0) - ((m : ℝ) * q.pmf x - (k x : ℝ))) / (m : ℝ) := by
        split_ifs <;> (push_cast; field_simp [hm_pos.ne']; ring)
      rw [h1, abs_div, abs_of_pos hm_pos]
      congr 1; split_ifs
      · exact abs_of_nonneg (by linarith [(hr_bds x).2])
      · rw [zero_sub, abs_neg]; exact abs_of_nonneg (hr_bds x).1
    have hbal : ∑ x ∈ S i, (1 - r x) = ∑ x ∈ (S i)ᶜ, r x := by
      have h1 : ∑ x ∈ S i, (1 - r x) = ((S i).card : ℝ) - ∑ x ∈ S i, r x := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      have h2 := Finset.sum_add_sum_compl (S i) r
      rw [hr_sum] at h2; rw [h1, hS_card i]; linarith
    have htv_eq : tvDistance (g i) q = (∑ x ∈ (S i)ᶜ, r x) / (m : ℝ) := by
      unfold tvDistance; simp_rw [hdiff, ← Finset.sum_div]
      rw [← Finset.sum_add_sum_compl (S i)]
      have hA : ∑ x ∈ S i, (if x ∈ S i then 1 - r x else r x) = ∑ x ∈ S i, (1 - r x) :=
        Finset.sum_congr rfl fun x hx => by simp [hx]
      have hB : ∑ x ∈ (S i)ᶜ, (if x ∈ S i then 1 - r x else r x) = ∑ x ∈ (S i)ᶜ, r x :=
        Finset.sum_congr rfl fun x hx => by simp [Finset.mem_compl.mp hx]
      rw [hA, hB, hbal]; ring
    have hle1 : ∑ x ∈ (S i)ᶜ, r x ≤ ((Fintype.card X - s : ℕ) : ℝ) := by
      calc ∑ x ∈ (S i)ᶜ, r x ≤ ∑ _x ∈ (S i)ᶜ, (1 : ℝ) := Finset.sum_le_sum fun x _ => (hr_bds x).2
        _ = ((S i)ᶜ.card : ℝ) := by simp
        _ = ((Fintype.card X - s : ℕ) : ℝ) := by rw [Finset.card_compl, hS_card i]
    have hle2 : ∑ x ∈ (S i)ᶜ, r x ≤ (s : ℝ) := by
      rw [← hbal]
      calc ∑ x ∈ S i, (1 - r x) ≤ ∑ _x ∈ S i, (1 : ℝ) := Finset.sum_le_sum fun x _ => by linarith [(hr_bds x).1]
        _ = (s : ℝ) := by simp [hS_card i]
    have hmin_le : min s (Fintype.card X - s) ≤ Fintype.card X / 2 := by omega
    have hnum_le : ∑ x ∈ (S i)ᶜ, r x ≤ ((Fintype.card X / 2 : ℕ) : ℝ) := by
      have : ∑ x ∈ (S i)ᶜ, r x ≤ ((min s (Fintype.card X - s) : ℕ) : ℝ) := by
        rw [Nat.cast_min]; exact le_min hle2 hle1
      exact le_trans this (Nat.cast_le.mpr hmin_le)
    rw [htv_eq]; exact div_le_div_of_nonneg_right hnum_le hm_pos.le
  · intro x
    dsimp only [g]
    have hrew : ∀ i : Fin n, w i * (((k x + if x ∈ S i then 1 else 0 : ℕ) : ℝ) / (m : ℝ)) =
        (w i * (k x : ℝ) + w i * (if x ∈ S i then (1 : ℝ) else 0)) / (m : ℝ) := fun i => by
      split_ifs <;> (push_cast; ring)
    simp_rw [hrew, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul, hw_sum, one_mul, hr_eq x]
    dsimp only [r]; field_simp [hm_pos.ne']; ring

/-- **Theorem 6(b) (`thm:computability` part (b))**:
    Single-envelope grid error bound: for every `p ∈ G_m`,
    `conc_{G_m}[f](p) ≤ conc[f](p) ≤ conc_{G_m}[f](p) + ω(δ_m)`. -/
theorem concaveEnvelope_grid_error {X : Type} [Fintype X] [DecidableEq X]
    {m : ℕ} (hm : 1 ≤ m) (f : ProbDist X → ℝ) (ω : ℝ → ℝ)
    (hω_mono : MonotoneOn ω (Set.Icc (0 : ℝ) 1))
    (hf : ∀ p q : ProbDist X, |f p - f q| ≤ ω (tvDistance p q))
    {p : ProbDist X} (hp : p ∈ simplexGrid X m) :
    concaveEnvelopeOn (simplexGrid X m) f p ≤ concaveEnvelope f p ∧
    concaveEnvelope f p ≤ concaveEnvelopeOn (simplexGrid X m) f p + ω (gridTVRadius X m) := by
  have hne_G : { val : ℝ | ∃ (U : Type) (_ : Fintype U) (μ : ProbDist U) (q : U → ProbDist X),
      (∀ u, q u ∈ simplexGrid X m) ∧ (∀ x, p.pmf x = ∑ u, μ.pmf u * (q u).pmf x) ∧
      val = ∑ u, μ.pmf u * f (q u) }.Nonempty :=
    ⟨f p, Unit, inferInstance, pointMass (), fun _ => p, fun _ => hp, fun _ => by simp [pointMass], by simp [pointMass]⟩
  have hbdd_all := concaveEnvelope_bddAbove_of_modulus f ω hω_mono hf p
  have hbdd_G : BddAbove { val : ℝ | ∃ (U : Type) (_ : Fintype U) (μ : ProbDist U) (q : U → ProbDist X),
      (∀ u, q u ∈ simplexGrid X m) ∧ (∀ x, p.pmf x = ∑ u, μ.pmf u * (q u).pmf x) ∧
      val = ∑ u, μ.pmf u * f (q u) } := by
    obtain ⟨M, hM⟩ := hbdd_all
    exact ⟨M, fun y ⟨U, hF, μ, q, _, h3, h4⟩ => hM ⟨U, hF, μ, q, h3, h4⟩⟩
  constructor
  · unfold concaveEnvelopeOn concaveEnvelope
    refine csSup_le hne_G ?_
    rintro y ⟨U, hF, μ, q, _, h3, h4⟩
    exact le_csSup hbdd_all ⟨U, hF, μ, q, h3, h4⟩
  · have hne_all : { val : ℝ | ∃ (U : Type) (_ : Fintype U) (μ : ProbDist U) (q : U → ProbDist X),
        (∀ x, p.pmf x = ∑ u, μ.pmf u * (q u).pmf x) ∧ val = ∑ u, μ.pmf u * f (q u) }.Nonempty :=
      ⟨f p, Unit, inferInstance, pointMass (), fun _ => p, fun _ => by simp [pointMass], by simp [pointMass]⟩
    unfold concaveEnvelope
    refine csSup_le hne_all ?_
    rintro y ⟨U, _, μ, q, hmix, rfl⟩
    have hdec : ∀ i : U, ∃ (ki : ℕ) (ui : Fin ki → ℝ) (gi : Fin ki → ProbDist X),
        (∀ j, 0 ≤ ui j) ∧ (∑ j, ui j = 1) ∧ (∀ j, gi j ∈ simplexGrid X m) ∧
        (∀ j, tvDistance (gi j) (q i) ≤ gridTVRadius X m) ∧
        (∀ x, ∑ j, ui j * (gi j).pmf x = (q i).pmf x) := fun i => simplex_grid_convex_decomp hm (q i)
    choose ki ui gi hui_nn hui_sum hgi_mem hgi_tv hgi_mix using hdec
    let idx := Σ i : U, Fin (ki i)
    let μ' : ProbDist idx :=
      { pmf := fun s => μ.pmf s.1 * ui s.1 s.2
        nonneg := fun s => mul_nonneg (μ.nonneg s.1) (hui_nn s.1 s.2)
        sum_one := by rw [Fintype.sum_sigma]; simp_rw [← Finset.mul_sum, hui_sum, mul_one, μ.sum_one] }
    let g' : idx → ProbDist X := fun s => gi s.1 s.2
    have hg'_mem : ∀ s, g' s ∈ simplexGrid X m := fun s => hgi_mem s.1 s.2
    have hg'_mix : ∀ x : X, p.pmf x = ∑ s : idx, μ'.pmf s * (g' s).pmf x := fun x => by
      rw [hmix x, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [μ', g']; simp_rw [mul_assoc, ← Finset.mul_sum, hgi_mix i x]
    have hgrid_ge : ∑ s : idx, μ'.pmf s * f (g' s) ≤ concaveEnvelopeOn (simplexGrid X m) f p :=
      le_csSup hbdd_G ⟨idx, inferInstance, μ', g', hg'_mem, hg'_mix, rfl⟩
    have hdiff_le : ∑ i : U, μ.pmf i * f (q i) - ∑ s : idx, μ'.pmf s * f (g' s) ≤ ω (gridTVRadius X m) := by
      rw [Fintype.sum_sigma, ← Finset.sum_sub_distrib]
      have hterm : ∀ i : U, μ.pmf i * f (q i) - ∑ j : Fin (ki i), (μ.pmf i * ui i j) * f (gi i j) ≤
          μ.pmf i * ω (gridTVRadius X m) := fun i => by
        have h1 : μ.pmf i * f (q i) = ∑ j : Fin (ki i), μ.pmf i * ui i j * f (q i) := by
          simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hui_sum, one_mul]
        rw [h1, ← Finset.sum_sub_distrib]
        calc ∑ j : Fin (ki i), (μ.pmf i * ui i j * f (q i) - μ.pmf i * ui i j * f (gi i j))
            = ∑ j : Fin (ki i), (μ.pmf i * ui i j) * (f (q i) - f (gi i j)) := by
              refine Finset.sum_congr rfl fun j _ => by ring
          _ ≤ ∑ j : Fin (ki i), (μ.pmf i * ui i j) * ω (gridTVRadius X m) := by
              refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (mul_nonneg (μ.nonneg i) (hui_nn i j))
              have h1 := (abs_le.mp (hf (q i) (gi i j))).2
              rw [InfoTheory.Bridge.tvDistance_comm] at h1
              exact le_trans h1 (hω_mono ⟨tvDistance_nonneg' _ _, tvDistance_le_one _ _⟩
                ⟨gridTVRadius_nonneg X m, gridTVRadius_le_one X m⟩ (hgi_tv i j))
          _ = μ.pmf i * ω (gridTVRadius X m) := by
              simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hui_sum, one_mul]
      calc ∑ i : U, (μ.pmf i * f (q i) - ∑ j : Fin (ki i), (μ.pmf i * ui i j) * f (gi i j))
          ≤ ∑ i : U, μ.pmf i * ω (gridTVRadius X m) := Finset.sum_le_sum fun i _ => hterm i
        _ = ω (gridTVRadius X m) := by rw [← Finset.sum_mul, μ.sum_one, one_mul]
    linarith

/-- **Theorem 6(b) (`thm:computability` part (b), nested envelope)**:
    Evaluating the nested grid envelope `conc_{G_m}[f₁ + conc_{G_m}[f₂]](p)` incurs error at most
    `ω₁(δ_m) + 2 ω₂(δ_m)` for every `p ∈ G_m`. -/
theorem nestedEnvelope_grid_error {X : Type} [Fintype X] [DecidableEq X]
    {m : ℕ} (hm : 1 ≤ m) (f₁ f₂ : ProbDist X → ℝ) (ω₁ ω₂ : ℝ → ℝ)
    (hω₁_conc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) ω₁)
    (hω₁_mono : MonotoneOn ω₁ (Set.Icc (0 : ℝ) 1))
    (hω₂_conc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) ω₂)
    (hω₂_mono : MonotoneOn ω₂ (Set.Icc (0 : ℝ) 1))
    (hf₁ : ∀ p q : ProbDist X, |f₁ p - f₁ q| ≤ ω₁ (tvDistance p q))
    (hf₂ : ∀ p q : ProbDist X, |f₂ p - f₂ q| ≤ ω₂ (tvDistance p q))
    {p : ProbDist X} (hp : p ∈ simplexGrid X m) :
    concaveEnvelopeOn (simplexGrid X m) (fun q => f₁ q + concaveEnvelopeOn (simplexGrid X m) f₂ q) p ≤
      concaveEnvelope (fun q => f₁ q + concaveEnvelope f₂ q) p ∧
    concaveEnvelope (fun q => f₁ q + concaveEnvelope f₂ q) p ≤
      concaveEnvelopeOn (simplexGrid X m) (fun q => f₁ q + concaveEnvelopeOn (simplexGrid X m) f₂ q) p +
        ω₁ (gridTVRadius X m) + 2 * ω₂ (gridTVRadius X m) := by
  let F : ProbDist X → ℝ := fun q => f₁ q + concaveEnvelope f₂ q
  let Fg : ProbDist X → ℝ := fun q => f₁ q + concaveEnvelopeOn (simplexGrid X m) f₂ q
  let ω : ℝ → ℝ := fun t => ω₁ t + ω₂ t
  have hω_mono : MonotoneOn ω (Set.Icc (0 : ℝ) 1) := fun a ha b hb hab =>
    add_le_add (hω₁_mono ha hb hab) (hω₂_mono ha hb hab)
  have hF_mod : ∀ a b : ProbDist X, |F a - F b| ≤ ω (tvDistance a b) := fun a b => by
    dsimp only [F, ω]
    calc |(f₁ a + concaveEnvelope f₂ a) - (f₁ b + concaveEnvelope f₂ b)|
        = |(f₁ a - f₁ b) + (concaveEnvelope f₂ a - concaveEnvelope f₂ b)| := by ring_nf
      _ ≤ |f₁ a - f₁ b| + |concaveEnvelope f₂ a - concaveEnvelope f₂ b| := abs_add_le _ _
      _ ≤ ω₁ (tvDistance a b) + ω₂ (tvDistance a b) :=
        add_le_add (hf₁ a b) (concaveEnvelope_modulus_preserved f₂ ω₂ hω₂_conc hω₂_mono hf₂ a b)
  have hgridF := concaveEnvelope_grid_error hm F ω hω_mono hF_mod hp
  have hpt : ∀ q ∈ simplexGrid X m, Fg q ≤ F q ∧ F q ≤ Fg q + ω₂ (gridTVRadius X m) := fun q hq => by
    have h2 := concaveEnvelope_grid_error hm f₂ ω₂ hω₂_mono hf₂ hq
    exact ⟨by dsimp only [Fg, F]; linarith [h2.1], by dsimp only [Fg, F]; linarith [h2.2]⟩
  have hne_Fg : { val : ℝ | ∃ (U : Type) (_ : Fintype U) (μ : ProbDist U) (q : U → ProbDist X),
      (∀ u, q u ∈ simplexGrid X m) ∧ (∀ x, p.pmf x = ∑ u, μ.pmf u * (q u).pmf x) ∧
      val = ∑ u, μ.pmf u * Fg (q u) }.Nonempty :=
    ⟨Fg p, Unit, inferInstance, pointMass (), fun _ => p, fun _ => hp, fun _ => by simp [pointMass], by simp [pointMass]⟩
  have hne_F : { val : ℝ | ∃ (U : Type) (_ : Fintype U) (μ : ProbDist U) (q : U → ProbDist X),
      (∀ u, q u ∈ simplexGrid X m) ∧ (∀ x, p.pmf x = ∑ u, μ.pmf u * (q u).pmf x) ∧
      val = ∑ u, μ.pmf u * F (q u) }.Nonempty :=
    ⟨F p, Unit, inferInstance, pointMass (), fun _ => p, fun _ => hp, fun _ => by simp [pointMass], by simp [pointMass]⟩
  have hbdd_F : BddAbove { val : ℝ | ∃ (U : Type) (_ : Fintype U) (μ : ProbDist U) (q : U → ProbDist X),
      (∀ u, q u ∈ simplexGrid X m) ∧ (∀ x, p.pmf x = ∑ u, μ.pmf u * (q u).pmf x) ∧
      val = ∑ u, μ.pmf u * F (q u) } := by
    obtain ⟨M, hM⟩ := concaveEnvelope_bddAbove_of_modulus F ω hω_mono hF_mod p
    exact ⟨M, fun y ⟨U, hF, μ, q, _, h3, h4⟩ => hM ⟨U, hF, μ, q, h3, h4⟩⟩
  have hbdd_Fg : BddAbove { val : ℝ | ∃ (U : Type) (_ : Fintype U) (μ : ProbDist U) (q : U → ProbDist X),
      (∀ u, q u ∈ simplexGrid X m) ∧ (∀ x, p.pmf x = ∑ u, μ.pmf u * (q u).pmf x) ∧
      val = ∑ u, μ.pmf u * Fg (q u) } := by
    obtain ⟨M, hM⟩ := hbdd_F
    refine ⟨M, ?_⟩
    rintro y ⟨U, hF, μ, q, hq_mem, hmix, rfl⟩
    refine le_trans ?_ (hM ⟨U, hF, μ, q, hq_mem, hmix, rfl⟩)
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpt (q i) (hq_mem i)).1 (μ.nonneg i)
  have hle1 : concaveEnvelopeOn (simplexGrid X m) Fg p ≤ concaveEnvelopeOn (simplexGrid X m) F p := by
    unfold concaveEnvelopeOn
    refine csSup_le hne_Fg ?_
    rintro y ⟨U, hF, μ, q, hq_mem, hmix, rfl⟩
    refine le_trans ?_ (le_csSup hbdd_F ⟨U, hF, μ, q, hq_mem, hmix, rfl⟩)
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpt (q i) (hq_mem i)).1 (μ.nonneg i)
  have hle2 : concaveEnvelopeOn (simplexGrid X m) F p ≤
      concaveEnvelopeOn (simplexGrid X m) Fg p + ω₂ (gridTVRadius X m) := by
    unfold concaveEnvelopeOn
    refine csSup_le hne_F ?_
    rintro y ⟨U, hF, μ, q, hq_mem, hmix, rfl⟩
    have hsum_le : ∑ i : U, μ.pmf i * F (q i) ≤ ∑ i : U, μ.pmf i * Fg (q i) + ω₂ (gridTVRadius X m) := by
      calc ∑ i : U, μ.pmf i * F (q i)
          ≤ ∑ i : U, μ.pmf i * (Fg (q i) + ω₂ (gridTVRadius X m)) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpt (q i) (hq_mem i)).2 (μ.nonneg i)
        _ = ∑ i : U, μ.pmf i * Fg (q i) + ω₂ (gridTVRadius X m) := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, μ.sum_one, one_mul]
    have hsup := le_csSup hbdd_Fg ⟨U, hF, μ, q, hq_mem, hmix, rfl⟩
    linarith
  exact ⟨le_trans hle1 hgridF.1, by dsimp only [ω] at hgridF; linarith [hgridF.2, hle2]⟩

/-- **Theorem 6(c) (`thm:computability` part (c))**:
    Uniform finite-grid approximation: for any `ε > 0` and any concave nondecreasing moduli
    `ω₁, ω₂` vanishing continuously at `0`, there exists an explicit grid resolution `m ≥ 1`
    (depending only on `|X|, ω₁, ω₂, ε`) such that the finite-grid nested envelope on `G_m`
    approximates `conc[f₁ + conc[f₂]](p)` within `ε` uniformly over all `p ∈ G_m`. -/
theorem uniform_nested_envelope_approx {X : Type} [Fintype X] [DecidableEq X]
    (ω₁ ω₂ : ℝ → ℝ)
    (hω₁_conc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) ω₁)
    (hω₁_mono : MonotoneOn ω₁ (Set.Icc (0 : ℝ) 1))
    (hω₂_conc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) ω₂)
    (hω₂_mono : MonotoneOn ω₂ (Set.Icc (0 : ℝ) 1))
    (hω₁_zero : Filter.Tendsto ω₁ (nhdsWithin 0 (Set.Icc 0 1)) (nhds 0))
    (hω₂_zero : Filter.Tendsto ω₂ (nhdsWithin 0 (Set.Icc 0 1)) (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 1 ≤ m ∧
      ∀ (f₁ f₂ : ProbDist X → ℝ),
        (∀ p q, |f₁ p - f₁ q| ≤ ω₁ (tvDistance p q)) →
        (∀ p q, |f₂ p - f₂ q| ≤ ω₂ (tvDistance p q)) →
        ∀ p ∈ simplexGrid X m,
          |concaveEnvelope (fun q => f₁ q + concaveEnvelope f₂ q) p -
            concaveEnvelopeOn (simplexGrid X m) (fun q => f₁ q + concaveEnvelopeOn (simplexGrid X m) f₂ q) p| ≤ ε := by
  have hcomb : Filter.Tendsto (fun t => ω₁ t + 2 * ω₂ t) (nhdsWithin 0 (Set.Icc 0 1)) (nhds 0) := by
    have := hω₁_zero.add (hω₂_zero.const_mul 2); simpa using this
  rw [Metric.tendsto_nhdsWithin_nhds] at hcomb
  obtain ⟨δ, hδ_pos, hδ⟩ := hcomb ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt ((Fintype.card X / 2 : ℕ) / δ)
  let m : ℕ := max 1 M
  have hm1 : 1 ≤ m := le_max_left _ _
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrad_lt : gridTVRadius X m < δ := by
    calc gridTVRadius X m ≤ (Fintype.card X / 2 : ℕ) / (m : ℝ) := min_le_right _ _
      _ < δ := by
        rw [div_lt_iff₀ hm_pos]
        have hm_gt : ((Fintype.card X / 2 : ℕ) : ℝ) / δ < (m : ℝ) :=
          lt_of_lt_of_le hM (Nat.cast_le.mpr (le_max_right _ _))
        rw [div_lt_iff₀ hδ_pos] at hm_gt; linarith
  have herr_le : ω₁ (gridTVRadius X m) + 2 * ω₂ (gridTVRadius X m) ≤ ε := by
    have hdist : dist (gridTVRadius X m) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (gridTVRadius_nonneg X m)]; exact hrad_lt
    have hlt := hδ ⟨gridTVRadius_nonneg X m, gridTVRadius_le_one X m⟩ hdist
    rw [Real.dist_eq, sub_zero] at hlt
    exact le_of_lt (le_abs_self _ |>.trans_lt hlt)
  refine ⟨m, hm1, fun f₁ f₂ hf₁ hf₂ p hp => ?_⟩
  have hne := nestedEnvelope_grid_error hm1 f₁ f₂ ω₁ ω₂ hω₁_conc hω₁_mono hω₂_conc hω₂_mono hf₁ hf₂ hp
  rw [abs_le]; constructor <;> linarith

open Lean in
run_cmd do
  for result in #[``concaveEnvelope_modulus_preserved,
      ``simplex_grid_convex_decomp,
      ``concaveEnvelope_grid_error,
      ``nestedEnvelope_grid_error,
      ``uniform_nested_envelope_approx] do
    let axioms ← collectAxioms result
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {result}: {axioms}"

end InfoTheory.PaperProofs.FourSourceEntropyBinning
