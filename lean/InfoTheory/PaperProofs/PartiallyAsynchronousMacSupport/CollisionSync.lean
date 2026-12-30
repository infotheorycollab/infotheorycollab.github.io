import Lean.Util.CollectAxioms
import InfoTheory.Bridge.GaussianConverse
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CollapseConverse
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CollisionMI
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.ProfileBound
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! The zero-delay converse into the synchronous region for the collision MAC. -/

open Set Filter Module
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.PartiallyAsynchronousMac
open scoped BigOperators

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

private theorem compact_convexHull_of_compact {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set E} (hS : IsCompact S) :
    IsCompact (convexHull ℝ S) := by
  let D := fun n : ℕ => stdSimplex ℝ (Fin n) ×ˢ (univ : Set (Fin n)).pi (fun _ => S)
  let T := fun n : ℕ => fun p : (Fin n → ℝ) × (Fin n → E) => ∑ i, p.1 i • p.2 i
  have he : convexHull ℝ S = ⋃ n : Fin (finrank ℝ E + 2), T n '' D n := by
    ext x
    constructor
    · intro hx
      obtain ⟨ι, hι, z, w, hz, ha, hw, hw₁, hx'⟩ := eq_pos_convex_span_of_mem_convexHull hx
      letI := hι
      have hcard : Fintype.card ι < finrank ℝ E + 2 :=
        Nat.lt_succ_of_le (ha.card_le_finrank_succ.trans
          (Nat.add_le_add_right (Submodule.finrank_le _) 1))
      let e := (Fintype.equivFin ι).symm
      apply mem_iUnion.mpr
      refine ⟨⟨Fintype.card ι, hcard⟩, (w ∘ e, z ∘ e), ⟨⟨fun i => (hw (e i)).le, ?_⟩, ?_⟩, ?_⟩
      · exact (e.sum_comp w).trans hw₁
      · exact fun i _ => hz (mem_range_self (e i))
      · exact (e.sum_comp (fun i => w i • z i)).trans hx'
    · intro hx
      obtain ⟨n, ⟨p, hp, rfl⟩⟩ := mem_iUnion.mp hx
      exact (convex_convexHull ℝ S).sum_mem (fun i _ => hp.1.1 i) hp.1.2
        (fun i _ => subset_convexHull ℝ S (hp.2 i (mem_univ _)))
  rw [he]
  apply isCompact_iUnion
  intro n
  exact ((isCompact_stdSimplex _ _).prod (isCompact_univ_pi (fun _ => hS))).image
    (show Continuous (T n) by unfold T; fun_prop)

private theorem macSync_closed {X₁ X₂ Y : Type} [Fintype X₁] [Fintype X₂] [Fintype Y]
    [Nonempty X₁] [Nonempty X₂] [Nonempty Y] (W : MACChannel X₁ X₂ Y) :
    IsClosed (cSync W) := by
  let L := log2 (Fintype.card Y : ℝ)
  have hbox : cAsync W ⊆ Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L := by
    rintro ⟨r₁, r₂⟩ hr
    simp only [cAsync, mem_iUnion] at hr
    obtain ⟨p, q, h₁, h₂, hf₁, hf₂, _⟩ := hr
    exact ⟨⟨h₁, hf₁.trans (macF_S_le_log2_card W .s1 p q)⟩,
      ⟨h₂, hf₂.trans (macF_S_le_log2_card W .s2 p q)⟩⟩
  exact (compact_convexHull_of_compact
    ((isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (cAsync_isClosed W) hbox)).isClosed

private theorem collisionMac_rectangle {K : ℕ} (hK : 1 ≤ K) (p q : ProbDist (Fin (K + 1)))
    {r₁ r₂ : ℝ} (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂)
    (hf₁ : r₁ ≤ macF_S (collisionMac K) .s1 p q)
    (hf₂ : r₂ ≤ macF_S (collisionMac K) .s2 p q) :
    (r₁, r₂) ∈ cAsync (collisionMac K) := by
  simp only [cAsync, mem_iUnion]
  refine ⟨p, q, h₁, h₂, hf₁, hf₂, ?_⟩
  change r₁ + r₂ ≤ macF_S (collisionMac K) .s12 p q
  rw [(collisionMac_MI_bounds hK p q).2.2]
  exact add_le_add hf₁ hf₂

/-- A pair below the averaged phase bounds is a convex combination of points in
    the corresponding product-law rectangles. -/
private theorem collisionMac_average_mem_cSync {K n : ℕ} (hK : 1 ≤ K) (hn : 0 < n)
    (p q : Fin n → ProbDist (Fin (K + 1))) {r₁ r₂ : ℝ} (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂)
    (hf₁ : r₁ ≤ (1 / (n : ℝ)) * ∑ j, macF_S (collisionMac K) .s1 (p j) (q j))
    (hf₂ : r₂ ≤ (1 / (n : ℝ)) * ∑ j, macF_S (collisionMac K) .s2 (p j) (q j)) :
    (r₁, r₂) ∈ cSync (collisionMac K) := by
  have hscale {r A : ℝ} (hr : 0 ≤ r) (hA : r ≤ A) : ∃ u ∈ Icc (0 : ℝ) 1, u * A = r := by
    rcases (hr.trans hA).eq_or_lt with hzero | hpos
    · refine ⟨0, by simp, ?_⟩
      linarith
    · refine ⟨r / A, ⟨div_nonneg hr hpos.le, (div_le_one hpos).mpr hA⟩, ?_⟩
      exact div_mul_cancel₀ _ hpos.ne'
  obtain ⟨u₁, hu₁, he₁⟩ := hscale h₁ hf₁
  obtain ⟨u₂, hu₂, he₂⟩ := hscale h₂ hf₂
  let x : Fin n → ℝ × ℝ := fun j =>
    (u₁ * macF_S (collisionMac K) .s1 (p j) (q j),
      u₂ * macF_S (collisionMac K) .s2 (p j) (q j))
  have hx : ∀ j, x j ∈ cAsync (collisionMac K) := by
    intro j
    have hg₁ := macF_S_nonneg (collisionMac K) .s1 (p j) (q j)
    have hg₂ := macF_S_nonneg (collisionMac K) .s2 (p j) (q j)
    exact collisionMac_rectangle hK (p j) (q j) (mul_nonneg hu₁.1 hg₁) (mul_nonneg hu₂.1 hg₂)
      (mul_le_of_le_one_left hg₁ hu₁.2) (mul_le_of_le_one_left hg₂ hu₂.2)
  have hnorm : (∑ _ : Fin n, (1 / (n : ℝ))) = 1 := by
    simp [nsmul_eq_mul, (Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne']
  have havg := (convex_convexHull ℝ (cAsync (collisionMac K))).sum_mem
    (t := Finset.univ) (w := fun _ : Fin n => 1 / (n : ℝ)) (z := x)
    (fun _ _ => by positivity) hnorm (fun j _ => subset_convexHull ℝ _ (hx j))
  have heq : (∑ j : Fin n, (1 / (n : ℝ)) • x j) = (r₁, r₂) := by
    apply Prod.ext
    · simp only [Prod.fst_sum, x, Prod.smul_fst, smul_eq_mul, ← mul_assoc, ← Finset.mul_sum]
      rw [mul_comm (1 / (n : ℝ)) u₁, mul_assoc, he₁]
    · simp only [Prod.snd_sum, x, Prod.smul_snd, smul_eq_mul, ← mul_assoc, ← Finset.mul_sum]
      rw [mul_comm (1 / (n : ℝ)) u₂, mul_assoc, he₂]
  rwa [heq] at havg

/-- The zero-delay code converse yields containment in the synchronous region. -/
theorem collisionMac_capacity_subset_sync {K : ℕ} (hK : 1 ≤ K) (α : ℝ) :
    partAsyncMacCapacityRegion (collisionMac K) α ⊆ cSync (collisionMac K) := by
  let W := collisionMac K
  apply closure_minimal _ (macSync_closed W)
  rintro ⟨r₁, r₂⟩ ⟨hr₁, hr₂, hach⟩
  rw [← (macSync_closed W).closure_eq, Metric.mem_closure_iff]
  intro δ hδ
  let ε := min (1 / 2) (δ / (4 * (r₁ + r₂ + 1)))
  have hden : 0 < 4 * (r₁ + r₂ + 1) := by positivity
  have hε : 0 < ε := lt_min (by norm_num) (div_pos hδ hden)
  have hεhalf : ε ≤ 1 / 2 := min_le_left _ _
  have hεmul : ε * (4 * (r₁ + r₂ + 1)) ≤ δ :=
    (le_div_iff₀ hden).mp (min_le_right _ _)
  obtain ⟨N, hN, hcode⟩ := hach ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (max (N : ℝ) (8 / δ))
  have hnN : N ≤ n := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hn).le
  have hnpos : 0 < n := by omega
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hnpos
  have hnδ : 8 < (n : ℝ) * δ :=
    (div_lt_iff₀ hδ).mp (lt_of_le_of_lt (le_max_right _ _) hn)
  obtain ⟨enc₁, enc₂, dec, herr⟩ := hcode n hnN
  let d := min (Nat.floor (α * (n : ℝ))) (n - 1)
  let M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * r₁)))
  let M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * r₂)))
  have hd : d < n := Nat.lt_of_le_of_lt (min_le_right _ _) (by omega)
  have hM₁ : 0 < M₁ := Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_left _ _)
  have hM₂ : 0 < M₂ := Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_left _ _)
  let p := phaseMarginal hM₁ enc₁
  let q := phaseMarginal hM₂ enc₂
  have hphase (S : SubsetId) :
      (1 - ε) * rateSum S (log2 (M₁ : ℝ)) (log2 (M₂ : ℝ)) - 1 ≤
        ∑ j : Fin n, macF_S W S (p j) (q j) := by
    have h := lemma2_phase_converse W hd hM₁ hM₂ enc₁ enc₂ dec
      0 0 (Nat.zero_le d) (Nat.zero_le d) ε (herr 0 0 (Nat.zero_le d) (Nat.zero_le d)) S
    refine h.trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
    congr 2
    apply Fin.ext
    simp [Nat.mod_eq_of_lt j.isLt]
  have hround (r : ℝ) :
      (n : ℝ) * r - 1 ≤ log2 ((max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * r))) : ℕ) : ℝ) := by
    unfold log2
    exact (le_div_iff₀ (Real.log_pos one_lt_two)).mpr (log_max_one_floor_rpow_two_ge n r)
  have hclip (r l : ℝ) (f : Fin n → ℝ) (hrsum : r ≤ r₁ + r₂)
      (hround' : (n : ℝ) * r - 1 ≤ l) (hfn : ∀ j, 0 ≤ f j)
      (hphase' : (1 - ε) * l - 1 ≤ ∑ j, f j) :
      max 0 (r - δ / 2) ≤ (1 / (n : ℝ)) * ∑ j, f j := by
    apply max_le (mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => hfn j))
    have herr' : ε * r ≤ δ / 4 := by
      have hmul := mul_le_mul_of_nonneg_left hrsum hε.le
      nlinarith only [hεmul, hmul, hε.le]
    have hfloor := mul_le_mul_of_nonneg_left hround' (show 0 ≤ 1 - ε by linarith)
    have hbudget := mul_le_mul_of_nonneg_left herr' hn'.le
    rw [one_div_mul_eq_div, le_div_iff₀ hn']
    nlinarith only [hphase', hfloor, hbudget, hε.le, hnδ]
  let r₁' := max 0 (r₁ - δ / 2)
  let r₂' := max 0 (r₂ - δ / 2)
  refine ⟨(r₁', r₂'), collisionMac_average_mem_cSync hK hnpos p q
    (le_max_left _ _) (le_max_left _ _) ?_ ?_, ?_⟩
  · exact hclip r₁ _ _ (by linarith) (hround r₁)
      (fun j => macF_S_nonneg W .s1 (p j) (q j)) (hphase .s1)
  · exact hclip r₂ _ _ (by linarith) (hround r₂)
      (fun j => macF_S_nonneg W .s2 (p j) (q j)) (hphase .s2)
  · rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    have hdist (r : ℝ) (hr : 0 ≤ r) : |r - max 0 (r - δ / 2)| < δ := by
      rw [abs_lt]
      constructor
      · have hle : max 0 (r - δ / 2) ≤ r := max_le hr (by linarith)
        linarith
      · have hle := le_max_right 0 (r - δ / 2)
        linarith
    exact ⟨hdist r₁ hr₁, hdist r₂ hr₂⟩

open Lean in
run_cmd do
  let decl := ``collisionMac_capacity_subset_sync
  let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
