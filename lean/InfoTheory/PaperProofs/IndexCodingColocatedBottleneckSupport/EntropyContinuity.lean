import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Region
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertGadgetPrimitive
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open InfoTheory.PaperProofs.StrictLinearIipUndecidability
open InfoTheory.Known.Certificates.IndexCodingSingleLetter
namespace EntropicConverse

/-- Joint entropy vector of a distribution `P` on `Fin m → Fin k`. -/
def jointEntVec {m k : ℕ} (P : ProbDist (Fin m → Fin k)) : Space m :=
  fun S => shannonEntropy (P.map (fun x (i : S) => x i.1))

/-- $\Gamma^*_m[k]$: set of joint entropy vectors of $m$ discrete random variables
supported on alphabets of size at most $k$. -/
def BoundedEntropic (m k : ℕ) : Set (Space m) :=
  {h | ∃ P : ProbDist (Fin m → Fin k), h = jointEntVec P}

/-- The affine constraint set $\mathcal{L}_G$ of $\mathcal{F}_1(G)$. -/
def AffineSet {n : ℕ} (G : IndexCodingInstance n) : Set (Space (n + 1)) :=
  {x | (∀ i : Fin n, IC.before x {i} = 1) ∧
       IC.before x univ = n ∧
       (∀ i : Fin n, IC.after x (insert i (Region.known G i)) = IC.after x (Region.known G i)) ∧
       x univ = IC.before x univ}

/-! ### Elementary $1/2$-Hölder continuity of $-p \log_2 p$ on $[0, 1]$ -/

private lemma neg_mul_log_le_two_sqrt {u : ℝ} (hu0 : 0 ≤ u) :
    -(u * Real.log u) ≤ 2 * Real.sqrt u := by
  rcases hu0.eq_or_lt with rfl | hpos
  · simp
  · have hsq : 0 < Real.sqrt u := Real.sqrt_pos.mpr hpos
    have hlog : Real.log (1 / Real.sqrt u) ≤ 1 / Real.sqrt u :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have heq : -(u * Real.log u) = 2 * u * Real.log (1 / Real.sqrt u) := by
      rw [one_div, Real.log_inv, Real.log_sqrt hpos.le]; ring
    rw [heq]
    calc 2 * u * Real.log (1 / Real.sqrt u)
        ≤ 2 * u * (1 / Real.sqrt u) := by gcongr
      _ = 2 * Real.sqrt u := by
          have : u = Real.sqrt u * Real.sqrt u := (Real.mul_self_sqrt hpos.le).symm
          field_simp [hsq.ne']
          linarith

private lemma neg_one_sub_mul_log_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    -((1 - u) * Real.log (1 - u)) ≤ 2 * Real.sqrt u := by
  rcases hu1.eq_or_lt with rfl | hlt
  · simp
  · have hpos : 0 < 1 - u := sub_pos.mpr hlt
    have hlog : Real.log (1 / (1 - u)) ≤ 1 / (1 - u) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have heq : -((1 - u) * Real.log (1 - u)) = (1 - u) * Real.log (1 / (1 - u)) := by
      rw [one_div, Real.log_inv]; ring
    rw [heq]
    have h1 : (1 - u) * Real.log (1 / (1 - u)) ≤ (1 - u) * (1 / (1 - u) - 1) := by gcongr
    have h2 : (1 - u) * (1 / (1 - u) - 1) = u := by field_simp [hpos.ne']; ring
    have h3 : u ≤ Real.sqrt u := by
      have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu0
      have hle1 : Real.sqrt u ≤ 1 := by
        rw [Real.sqrt_le_one]; exact hu1
      nlinarith [Real.sqrt_nonneg u]
    linarith

private lemma neg_mul_log_subadd {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    -((u + v) * Real.log (u + v)) ≤ -(u * Real.log u) + -(v * Real.log v) := by
  rcases (add_nonneg hu hv).eq_or_lt with h0 | hpos
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    simp [hu0, hv0]
  · have hc := Real.convexOn_mul_log
    have h1 : (u / (u + v)) * (u + v) = u := div_mul_cancel₀ u hpos.ne'
    have h2 : (v / (u + v)) * (u + v) = v := div_mul_cancel₀ v hpos.ne'
    have hsum : u / (u + v) + v / (u + v) = 1 := by field_simp [hpos.ne']
    have hu_le := hc.2 (Set.mem_Ici.mpr hpos.le) (Set.mem_Ici.mpr le_rfl)
      (div_nonneg hu hpos.le) (div_nonneg hv hpos.le) hsum
    have hv_le := hc.2 (Set.mem_Ici.mpr hpos.le) (Set.mem_Ici.mpr le_rfl)
      (div_nonneg hv hpos.le) (div_nonneg hu hpos.le) (by linarith)
    simp only [smul_eq_mul, Real.log_zero, mul_zero, add_zero] at hu_le hv_le
    rw [h1] at hu_le
    rw [h2] at hv_le
    have hadd := add_le_add hu_le hv_le
    have hcomb : u / (u + v) * ((u + v) * Real.log (u + v)) +
        v / (u + v) * ((u + v) * Real.log (u + v)) = (u + v) * Real.log (u + v) := by
      rw [← add_mul, hsum, one_mul]
    linarith

private lemma abs_neg_mul_log_sub_le {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    |(-(a * Real.log a)) - (-(b * Real.log b))| ≤ 2 * Real.sqrt |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]
    exact this hb0 hb1 ha0 ha1 (le_of_not_ge hab)
  have hba0 : 0 ≤ b - a := sub_nonneg.mpr hab
  have hba1 : b - a ≤ 1 := by linarith
  have habs : |a - b| = b - a := by rw [abs_sub_comm, abs_of_nonneg hba0]
  rw [habs, abs_le]
  constructor
  · -- -(b log b) - (-(a log a)) ≤ 2 √(b - a)
    have hsub := neg_mul_log_subadd ha0 hba0
    rw [show a + (b - a) = b by ring] at hsub
    have hle := neg_mul_log_le_two_sqrt hba0
    linarith
  · -- -(a log a) - (-(b log b)) ≤ 2 √(b - a)
    -- Apply subadditivity to g(x) = -x log x? No: use b = a + (b - a) and 1 - a = (1 - b) + (b - a)
    -- Actually, g(a) - g(b) = (b log b - a log a). Since x ↦ x log x is convex, its slope on [a, b]
    -- is ≤ slope on [b, 1] = (0 - b log b)/(1 - b)? Better: for a ≤ b ≤ 1,
    -- b log b - a log a ≤ (b - a) * (log b + 1) ... wait, let's check sign!
    -- Even simpler: by convexity of f(x) = x log x on [0, 1]:
    -- f(b) - f(a) ≤ f(1) - f(1 - (b - a)) = - (1 - (b - a)) log (1 - (b - a))!
    -- Proof: (1 - (b - a)) + b = a + 1, so by convexity of f:
    -- f(b) + f(1 - (b - a)) ≤ f(a) + f(1) = f(a)!
    -- Wait: let's prove f(b) + f(1 - (b - a)) ≤ f(a) + f(1) directly from ConvexOn!
    have hconv : b * Real.log b + (1 - (b - a)) * Real.log (1 - (b - a)) ≤
        a * Real.log a + 1 * Real.log 1 := by
      rcases (sub_nonneg.mpr (show a ≤ 1 from ha1)).eq_or_lt with h1a | h1a
      · have : a = 1 := by linarith
        have : b = 1 := by linarith
        simp [‹a = 1›, ‹b = 1›]
      · let t : ℝ := (b - a) / (1 - a)
        have ht0 : 0 ≤ t := div_nonneg hba0 h1a.le
        have ht1 : t ≤ 1 := (div_le_one h1a).mpr (by linarith)
        have hb_eq : (1 - t) * a + t * 1 = b := by
          dsimp [t]; field_simp [h1a.ne']; ring
        have hc_eq : t * a + (1 - t) * 1 = 1 - (b - a) := by
          dsimp [t]; field_simp [h1a.ne']; ring
        have h1 := Real.convexOn_mul_log.2 (Set.mem_Ici.mpr ha0) (Set.mem_Ici.mpr zero_le_one)
          (sub_nonneg.mpr ht1) ht0 (by ring)
        have h2 := Real.convexOn_mul_log.2 (Set.mem_Ici.mpr ha0) (Set.mem_Ici.mpr zero_le_one)
          ht0 (sub_nonneg.mpr ht1) (by ring)
        simp only [smul_eq_mul] at h1 h2
        rw [hb_eq] at h1
        rw [hc_eq] at h2
        linarith
    simp only [Real.log_one, mul_zero, add_zero] at hconv
    have hle := neg_one_sub_mul_log_le hba0 hba1
    linarith

lemma abs_negPLogP_sub_le {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    |negPLogP a - negPLogP b| ≤ 4 * Real.sqrt |a - b| := by
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hnp (x : ℝ) (hx : 0 ≤ x) : negPLogP x = (-(x * Real.log x)) / Real.log 2 := by
    unfold negPLogP log2
    rcases hx.eq_or_lt with rfl | hpos
    · simp
    · rw [if_neg (not_le.mpr hpos)]; ring
  rw [hnp a ha0, hnp b hb0, ← sub_div, abs_div, abs_of_pos (by linarith : 0 < Real.log 2)]
  calc |-(a * Real.log a) - -(b * Real.log b)| / Real.log 2
      ≤ (2 * Real.sqrt |a - b|) / Real.log 2 := by
        gcongr; exact abs_neg_mul_log_sub_le ha0 ha1 hb0 hb1
    _ ≤ (2 * Real.sqrt |a - b|) / (1 / 2) := by
        gcongr
    _ = 4 * Real.sqrt |a - b| := by ring

theorem shannonEntropy_dist_le {α : Type*} [Fintype α] (P Q : ProbDist α) :
    |shannonEntropy P - shannonEntropy Q| ≤
      4 * (Fintype.card α : ℝ) * Real.sqrt (∑ a : α, |P.pmf a - Q.pmf a|) := by
  unfold shannonEntropy
  rw [← sum_sub_distrib]
  calc |∑ a : α, (negPLogP (P.pmf a) - negPLogP (Q.pmf a))|
      ≤ ∑ a : α, |negPLogP (P.pmf a) - negPLogP (Q.pmf a)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : α, (4 * Real.sqrt (∑ b : α, |P.pmf b - Q.pmf b|)) := by
        apply sum_le_sum
        intro a _
        have hp1 : P.pmf a ≤ 1 := by
          rw [← P.sum_one]
          exact single_le_sum (fun b _ => P.nonneg b) (mem_univ a)
        have hq1 : Q.pmf a ≤ 1 := by
          rw [← Q.sum_one]
          exact single_le_sum (fun b _ => Q.nonneg b) (mem_univ a)
        refine (abs_negPLogP_sub_le (P.nonneg a) hp1 (Q.nonneg a) hq1).trans ?_
        gcongr
        exact single_le_sum (f := fun b => |P.pmf b - Q.pmf b|) (fun b _ => abs_nonneg _) (mem_univ a)
    _ = 4 * (Fintype.card α : ℝ) * Real.sqrt (∑ b : α, |P.pmf b - Q.pmf b|) := by
        simp [sum_const, nsmul_eq_mul]; ring

theorem l1_map_le {α β : Type*} [Fintype α] [Fintype β] (f : α → β) (P Q : ProbDist α) :
    ∑ b : β, |(P.map f).pmf b - (Q.map f).pmf b| ≤ ∑ a : α, |P.pmf a - Q.pmf a| := by
  calc ∑ b : β, |(P.map f).pmf b - (Q.map f).pmf b|
      = ∑ b : β, |∑ a ∈ univ.filter (fun a => f a = b), (P.pmf a - Q.pmf a)| := by
        apply sum_congr rfl; intro b _
        simp [ProbDist.map, ← Finset.sum_filter, sum_sub_distrib]
    _ ≤ ∑ b : β, ∑ a ∈ univ.filter (fun a => f a = b), |P.pmf a - Q.pmf a| :=
        sum_le_sum fun b _ => abs_sum_le_sum_abs _ _
    _ = ∑ a : α, |P.pmf a - Q.pmf a| := by
        rw [← sum_fiberwise_of_maps_to (g := f) (t := univ) (fun _ _ => mem_univ _)]

/-! ### Exact rational grid and primitive-recursive $\log_2$ approximation -/

def tuples (D : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | N + 1 => (List.range (D + 1)).flatMap fun c => (tuples D N).map (c :: ·)

def grid (N D : ℕ) : List (List ℕ) :=
  (tuples D N).filter fun l => decide (l.sum = D)

lemma prim_tuples : Primrec₂ tuples := by
  have hD : Primrec (fun z : (ℕ × ℕ) × (ℕ × List (List ℕ)) => z.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hprev : Primrec (fun z : (ℕ × ℕ) × (ℕ × List (List ℕ)) => z.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hstep : Primrec₂ (fun (a : ℕ × ℕ) (p : ℕ × List (List ℕ)) =>
      (List.range (a.1 + 1)).flatMap fun c => p.2.map (c :: ·)) :=
    (Primrec.list_flatMap (Primrec.list_range.comp (Primrec.succ.comp hD))
      (Primrec.list_map (hprev.comp Primrec.fst)
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂).to₂
  have hrec : Primrec (fun p : ℕ × ℕ => tuples p.1 p.2) :=
    (Primrec.nat_rec' (Primrec.snd : Primrec (fun p : ℕ × ℕ => p.2))
      (Primrec.const ([[]] : List (List ℕ))) hstep).of_eq fun p => by
      rcases p with ⟨D, N⟩
      induction N with
      | zero => rfl
      | succ N ih => simp [tuples, ih]
  exact hrec.to₂

lemma prim_listSum : Primrec (List.sum : List ℕ → ℕ) := by
  have h := Primrec.list_foldr Primrec.id (Primrec.const 0)
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  exact h.of_eq fun l => by
    simp only [id_eq]
    induction l with
    | nil => rfl
    | cons a l ih => simp [List.foldr_cons, ih]

lemma prim_grid : Primrec₂ grid := by
  unfold grid
  exact (CertGadget.prim_filter (p := fun (z : ℕ × ℕ) (l : List ℕ) => l.sum = z.2)
    (prim_tuples.comp Primrec.snd Primrec.fst)
    (Primrec.eq.comp (prim_listSum.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))).to₂

lemma mem_tuples_iff (D N : ℕ) (l : List ℕ) :
    l ∈ tuples D N ↔ l.length = N ∧ ∀ x ∈ l, x ≤ D := by
  induction N generalizing l with
  | zero =>
    simp only [tuples, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | succ N ih =>
    simp only [tuples, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨c, hc, xs, hxs, rfl⟩
      obtain ⟨hlen, hle⟩ := (ih xs).mp hxs
      refine ⟨by simp [hlen], fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · exact hle x hx
    · rintro ⟨hlen, hle⟩
      cases l with
      | nil => simp at hlen
      | cons c xs =>
        refine ⟨c, by have := hle c (List.mem_cons_self ..); omega, xs, (ih xs).mpr ?_, rfl⟩
        exact ⟨by simpa using hlen, fun x hx => hle x (List.mem_cons_of_mem c hx)⟩

lemma mem_grid_iff (N D : ℕ) (l : List ℕ) :
    l ∈ grid N D ↔ l.length = N ∧ l.sum = D := by
  simp only [grid, List.mem_filter, decide_eq_true_eq, mem_tuples_iff]
  constructor
  · rintro ⟨⟨hlen, _⟩, hsum⟩; exact ⟨hlen, hsum⟩
  · rintro ⟨hlen, hsum⟩
    refine ⟨⟨hlen, fun x hx => ?_⟩, hsum⟩
    exact hsum ▸ List.le_sum_of_mem hx

lemma grid_exists {N : ℕ} (hN : 0 < N) {D : ℕ} (hD : 0 < D) (P : ProbDist (Fin N)) :
    ∃ l ∈ grid N D,
      ∑ j : Fin N, |P.pmf j - (l.getD j.val 0 : ℝ) / (D : ℝ)| ≤ 2 * (N : ℝ) / (D : ℝ) := by
  have hD' : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  let c : Fin N → ℕ := fun j =>
    if j.val + 1 < N then ⌊P.pmf j * D⌋₊
    else D - ∑ i ∈ univ.filter (fun i : Fin N => i.val + 1 < N), ⌊P.pmf i * D⌋₊
  have hsum_init : ∑ i ∈ univ.filter (fun i : Fin N => i.val + 1 < N), ⌊P.pmf i * D⌋₊ ≤ D := by
    have h1 : ((∑ i ∈ univ.filter (fun i : Fin N => i.val + 1 < N), ⌊P.pmf i * D⌋₊ : ℕ) : ℝ) ≤ D := by
      push_cast
      calc ∑ i ∈ univ.filter (fun i : Fin N => i.val + 1 < N), (⌊P.pmf i * D⌋₊ : ℝ)
          ≤ ∑ i ∈ univ.filter (fun i : Fin N => i.val + 1 < N), P.pmf i * D :=
            sum_le_sum fun i _ => Nat.floor_le (mul_nonneg (P.nonneg i) hD'.le)
        _ ≤ ∑ i : Fin N, P.pmf i * D :=
            sum_le_univ_sum_of_nonneg fun i => mul_nonneg (P.nonneg i) hD'.le
        _ = (∑ i : Fin N, P.pmf i) * D := (sum_mul ..).symm
        _ = D := by rw [P.sum_one, one_mul]
    exact_mod_cast h1
  let last : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
  have hfilt : univ.filter (fun i : Fin N => i.val + 1 < N) = univ.erase last := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_erase, ne_eq, Fin.ext_iff, last, and_true]
    have hi := i.isLt
    omega
  have hsum_c : ∑ j : Fin N, c j = D := by
    rw [← add_sum_erase _ _ (mem_univ last)]
    have hlast : ¬ (last.val + 1 < N) := by simp [last]; omega
    have herase : ∑ j ∈ univ.erase last, c j =
        ∑ i ∈ univ.filter (fun i : Fin N => i.val + 1 < N), ⌊P.pmf i * D⌋₊ := by
      rw [← hfilt]
      apply sum_congr rfl
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      simp [c, hi]
    rw [herase]
    simp only [c, hlast, ↓reduceIte]
    exact Nat.sub_add_cancel hsum_init
  let l : List ℕ := List.ofFn c
  have hl_mem : l ∈ grid N D := by
    rw [mem_grid_iff]
    refine ⟨List.length_ofFn, ?_⟩
    rw [List.sum_ofFn]
    exact hsum_c
  refine ⟨l, hl_mem, ?_⟩
  have hget (j : Fin N) : l.getD j.val 0 = c j := by
    simp [l, List.getD, j.isLt]
  simp_rw [hget]
  rw [← add_sum_erase _ _ (mem_univ last)]
  have herr_i : ∀ i ∈ univ.erase last, |P.pmf i - (c i : ℝ) / D| ≤ 1 / (D : ℝ) := by
    intro i hi
    have hlt : i.val + 1 < N := by
      have := (mem_filter.mp (hfilt.symm ▸ hi)).2
      exact this
    simp only [c, hlt, ↓reduceIte]
    have hfl1 : (⌊P.pmf i * D⌋₊ : ℝ) ≤ P.pmf i * D := Nat.floor_le (mul_nonneg (P.nonneg i) hD'.le)
    have hfl2 : P.pmf i * D < (⌊P.pmf i * D⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [abs_le]
    constructor
    · have : (⌊P.pmf i * D⌋₊ : ℝ) / D ≤ P.pmf i := (div_le_iff₀ hD').mpr hfl1
      linarith [show (0 : ℝ) < 1 / (D : ℝ) by positivity]
    · have : P.pmf i ≤ ((⌊P.pmf i * D⌋₊ : ℝ) + 1) / D := (le_div_iff₀ hD').mpr hfl2.le
      rw [add_div] at this
      linarith
  have hsum_diff : P.pmf last - (c last : ℝ) / D =
      -(∑ i ∈ univ.erase last, (P.pmf i - (c i : ℝ) / D)) := by
    have h1 : ∑ j : Fin N, (P.pmf j - (c j : ℝ) / D) = 0 := by
      rw [sum_sub_distrib, P.sum_one, ← sum_div, ← Nat.cast_sum, hsum_c, div_self hD'.ne', sub_self]
    rw [← add_sum_erase _ _ (mem_univ last)] at h1
    linarith
  have herr_last : |P.pmf last - (c last : ℝ) / D| ≤ ((univ.erase last).card : ℝ) / D := by
    rw [hsum_diff, abs_neg]
    calc |∑ i ∈ univ.erase last, (P.pmf i - (c i : ℝ) / D)|
        ≤ ∑ i ∈ univ.erase last, |P.pmf i - (c i : ℝ) / D| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ univ.erase last, (1 / (D : ℝ)) := sum_le_sum herr_i
      _ = ((univ.erase last).card : ℝ) / D := by simp [sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have herr_rest : ∑ i ∈ univ.erase last, |P.pmf i - (c i : ℝ) / D| ≤ ((univ.erase last).card : ℝ) / D :=
    (sum_le_sum herr_i).trans (by simp [sum_const, nsmul_eq_mul, div_eq_mul_inv])
  have hcard : ((univ.erase last).card : ℝ) ≤ N := by
    have : (univ.erase last).card ≤ N := (card_erase_le).trans (by simp)
    exact_mod_cast this
  calc |P.pmf last - (c last : ℝ) / D| + ∑ i ∈ univ.erase last, |P.pmf i - (c i : ℝ) / D|
      ≤ ((univ.erase last).card : ℝ) / D + ((univ.erase last).card : ℝ) / D := add_le_add herr_last herr_rest
    _ ≤ (N : ℝ) / D + (N : ℝ) / D := add_le_add (div_le_div_of_nonneg_right hcard hD'.le)
        (div_le_div_of_nonneg_right hcard hD'.le)
    _ = 2 * (N : ℝ) / D := by ring

/-- Exact integer floor approximation of $q \cdot \log_2(a / b)$ for $1 \le b \le a$. -/
def approxLog2 (a b q : ℕ) : ℕ :=
  ((List.range (q * (a + 1))).filter (fun t => decide (b ^ q * 2 ^ (t + 1) ≤ a ^ q))).length

lemma prim_approxLog2 : Primrec (fun z : (ℕ × ℕ) × ℕ => approxLog2 z.1.1 z.1.2 z.2) := by
  unfold approxLog2
  have ha : Primrec (fun z : (ℕ × ℕ) × ℕ => z.1.1) := Primrec.fst.comp Primrec.fst
  have hb : Primrec (fun z : (ℕ × ℕ) × ℕ => z.1.2) := Primrec.snd.comp Primrec.fst
  have hq : Primrec (fun z : (ℕ × ℕ) × ℕ => z.2) := Primrec.snd
  have hlim : Primrec (fun z : (ℕ × ℕ) × ℕ => z.2 * (z.1.1 + 1)) :=
    Primrec.nat_mul.comp hq (Primrec.succ.comp ha)
  have hp : PrimrecPred (fun x : ((ℕ × ℕ) × ℕ) × ℕ =>
      x.1.1.2 ^ x.1.2 * 2 ^ (x.2 + 1) ≤ x.1.1.1 ^ x.1.2) :=
    Primrec.nat_le.comp
      (Primrec.nat_mul.comp
        (CertRec.power.comp (hb.comp Primrec.fst) (hq.comp Primrec.fst))
        (CertRec.power.comp (Primrec.const 2) (Primrec.succ.comp Primrec.snd)))
      (CertRec.power.comp (ha.comp Primrec.fst) (hq.comp Primrec.fst))
  exact Primrec.list_length.comp
    (CertGadget.prim_filter (p := fun (z : (ℕ × ℕ) × ℕ) t => z.1.2 ^ z.2 * 2 ^ (t + 1) ≤ z.1.1 ^ z.2)
      (Primrec.list_range.comp hlim) hp)

lemma approxLog2_err {a b q : ℕ} (hb : 0 < b) (hba : b ≤ a) (hq : 0 < q) :
    |(approxLog2 a b q : ℝ) / (q : ℝ) - log2 ((a : ℝ) / (b : ℝ))| ≤ 1 / (q : ℝ) := by
  have ha : 0 < a := lt_of_lt_of_le hb hba
  have ha' : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let r : ℝ := (q : ℝ) * log2 ((a : ℝ) / (b : ℝ))
  have hr0 : 0 ≤ r := mul_nonneg hq'.le (div_nonneg (Real.log_nonneg (by
    rw [one_le_div hb']; exact_mod_cast hba)) hlog2_pos.le)
  have htest (t : ℕ) : b ^ q * 2 ^ t ≤ a ^ q ↔ (t : ℝ) ≤ r := by
    rw [← Nat.cast_le (α := ℝ)]
    push_cast
    rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    simp only [r, log2, Real.log_div ha'.ne' hb'.ne', mul_div_assoc', le_div_iff₀ hlog2_pos]
    constructor <;> intro h <;> linarith
  have hfl_le : ⌊r⌋₊ ≤ q * (a + 1) := by
    have h1 : log2 ((a : ℝ) / (b : ℝ)) ≤ (a : ℝ) := by
      have hdiv : (a : ℝ) / (b : ℝ) ≤ a := div_le_self ha'.le (by exact_mod_cast hb)
      unfold log2
      rw [div_le_iff₀ hlog2_pos]
      have hpow : (a : ℝ) < (2 : ℝ) ^ a := by exact_mod_cast Nat.lt_two_pow_self
      have hlt : Real.log (a : ℝ) < a * Real.log 2 := by
        rw [← Real.log_pow]; exact Real.log_lt_log ha' hpow
      have hle : Real.log ((a : ℝ) / (b : ℝ)) ≤ Real.log (a : ℝ) :=
        Real.log_le_log (by positivity) hdiv
      linarith
    have hr_le : r ≤ (q * (a + 1) : ℕ) := by
      push_cast
      nlinarith
    exact Nat.floor_le_of_le hr_le
  let L := (List.range (q * (a + 1))).filter (fun t => decide (b ^ q * 2 ^ (t + 1) ≤ a ^ q))
  have hfin : L.toFinset = Finset.range ⌊r⌋₊ := by
    ext t
    simp only [L, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
      Finset.mem_range, htest]
    rw [← Nat.le_floor_iff hr0]
    omega
  have hlen : approxLog2 a b q = ⌊r⌋₊ := by
    change L.length = _
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _), hfin, Finset.card_range]
  rw [hlen, abs_le]
  have h1 : (⌊r⌋₊ : ℝ) ≤ r := Nat.floor_le hr0
  have h2 : r < (⌊r⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one r
  constructor
  · have hle' : log2 ((a : ℝ) / (b : ℝ)) ≤ ((⌊r⌋₊ : ℝ) + 1) / q :=
      (le_div_iff₀ hq').mpr (by rw [mul_comm]; exact h2.le)
    rw [add_div] at hle'
    linarith
  · have hle' : (⌊r⌋₊ : ℝ) / q ≤ log2 ((a : ℝ) / (b : ℝ)) :=
      (div_le_iff₀ hq').mpr (by rw [mul_comm]; exact h1)
    linarith [show (0 : ℝ) < 1 / (q : ℝ) by positivity]

end EntropicConverse

open Lean in
run_cmd do
  for n in #[``EntropicConverse.jointEntVec, ``EntropicConverse.BoundedEntropic,
      ``EntropicConverse.AffineSet, ``EntropicConverse.abs_negPLogP_sub_le,
      ``EntropicConverse.shannonEntropy_dist_le, ``EntropicConverse.l1_map_le,
      ``EntropicConverse.prim_grid, ``EntropicConverse.grid_exists,
      ``EntropicConverse.prim_approxLog2, ``EntropicConverse.approxLog2_err] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
