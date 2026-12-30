import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.VertexFisher
import Mathlib.Algebra.Order.Chebyshev

/-!
# Theorem 4(2): adjacent-layer vertex dominance for symmetric channels
-/

open scoped BigOperators ENNReal NNReal Matrix
open Set Filter Topology

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

variable {d : ℕ} {E : ℝ}

/-- `z_s = s (k - s)`. -/
noncomputable def zs (k s : ℕ) : ℝ := (s : ℝ) * ((k : ℝ) - s)

/-- Three-point concavity of `ψ` as a function of `z`, in exact factored form. -/
lemma chord_identity {k E r s w : ℝ} (hr : k + (E - 1) * r ≠ 0) (hs : k + (E - 1) * s ≠ 0)
    (hw : k + (E - 1) * w ≠ 0) :
    s * (k - s) / (k + (E - 1) * s) * (w * (k - w) - r * (k - r)) +
      w * (k - w) / (k + (E - 1) * w) * (r * (k - r) - s * (k - s)) -
      r * (k - r) / (k + (E - 1) * r) * (w * (k - w) - s * (k - s)) =
    (E - 1) * (w - s) * ((r - s) * (r - w)) * ((k - r) * (k - s) * (k - w) + E * (r * s * w)) /
      ((k + (E - 1) * r) * (k + (E - 1) * s) * (k + (E - 1) * w)) := by
  generalize hu : k + (E - 1) * r = u at *
  generalize hv : k + (E - 1) * s = v at *
  generalize hx : k + (E - 1) * w = x at *
  field_simp
  rw [← hu, ← hv, ← hx]
  ring

/-- All integer layers lie below the chord through two adjacent layers. -/
lemma chord_le {k r s : ℕ} (hE : 1 < E) (hk : 1 ≤ k) (hr : r ≤ k) (hs : s + 1 ≤ k) :
    layerScore k r E * (zs k (s + 1) - zs k s) ≤
      layerScore k s E * (zs k (s + 1) - zs k r) + layerScore k (s + 1) E * (zs k r - zs k s) := by
  have hkr : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hδ : 0 < E - 1 := by linarith
  have hrk : (r:ℝ) ≤ k := by exact_mod_cast hr
  have hsk : (s:ℝ) + 1 ≤ k := by exact_mod_cast hs
  have hr0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
  have hs0 : (0:ℝ) ≤ s := Nat.cast_nonneg s
  have p1 : 0 < (k:ℝ) + (E - 1) * r := by positivity
  have p2 : 0 < (k:ℝ) + (E - 1) * s := by positivity
  have p3 : 0 < (k:ℝ) + (E - 1) * ((s:ℝ) + 1) := by positivity
  have h := chord_identity (k := (k:ℝ)) (E := E) (r := r) (s := s) (w := (s:ℝ) + 1) p1.ne' p2.ne' p3.ne'
  have hint : 0 ≤ ((r:ℝ) - s) * ((r:ℝ) - (s + 1)) := by
    rcases le_or_gt r s with h1 | h1
    · have : (r:ℝ) ≤ s := by exact_mod_cast h1
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have : (s:ℝ) + 1 ≤ r := by exact_mod_cast h1
      exact mul_nonneg (by linarith) (by linarith)
  have hrhs : 0 ≤ (E - 1) * ((s:ℝ) + 1 - s) * (((r:ℝ) - s) * (r - (s + 1))) *
      (((k:ℝ) - r) * (k - s) * (k - (s + 1)) + E * (r * s * (s + 1))) /
      (((k:ℝ) + (E - 1) * r) * (k + (E - 1) * s) * (k + (E - 1) * (s + 1))) := by
    refine div_nonneg (mul_nonneg (mul_nonneg (by linarith) hint) (add_nonneg ?_ (by positivity))) (by positivity)
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  rw [← h] at hrhs
  simp only [layerScore, zs]
  push_cast
  linarith

lemma zs_le_mid {k r : ℕ} (hr : r ≤ k) : zs k r ≤ zs k (k / 2) := by
  have h : 0 ≤ (((k / 2 : ℕ) : ℝ) - r) * ((k:ℝ) - ((k / 2 : ℕ) : ℝ) - r) := by
    rcases le_or_gt r (k / 2) with h1 | h1
    · have h2 : (r:ℝ) ≤ ((k / 2 : ℕ) : ℝ) := by exact_mod_cast h1
      have h3 : ((k / 2 : ℕ) : ℝ) + ((k / 2 : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : k / 2 + k / 2 ≤ k)
      exact mul_nonneg (by linarith) (by linarith)
    · have h2 : ((k / 2 : ℕ) : ℝ) + 1 ≤ r := by exact_mod_cast h1
      have h3 : (k:ℝ) ≤ ((k / 2 : ℕ) : ℝ) + ((k / 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : k ≤ k / 2 + k / 2 + 1)
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  unfold zs; nlinarith

lemma zs_lt_succ {k s : ℕ} (hs : s + 1 ≤ k / 2) : zs k s < zs k (s + 1) := by
  have h3 : ((s : ℝ) + 1) + (s + 1) ≤ k := by exact_mod_cast (by omega : (s + 1) + (s + 1) ≤ k)
  unfold zs; push_cast; nlinarith

/-- Any mixture of layers is dominated, in the `(z, ψ)` plane, by a point on an adjacent chord. -/
theorem exists_adjacent {k : ℕ} (hk : 2 ≤ k) (hE : 1 < E) (w : ℕ → ℝ) (hw : ∀ s, 0 ≤ w s)
    (hw1 : ∑ s ∈ Finset.range (k + 1), w s = 1) :
    ∃ s, s + 1 ≤ k / 2 ∧ ∃ t ∈ Set.Icc (0:ℝ) 1,
      ∑ r ∈ Finset.range (k + 1), w r * zs k r = (1 - t) * zs k s + t * zs k (s + 1) ∧
      ∑ r ∈ Finset.range (k + 1), w r * layerScore k r E ≤
        (1 - t) * layerScore k s E + t * layerScore k (s + 1) E := by
  classical
  set zb := ∑ r ∈ Finset.range (k + 1), w r * zs k r
  have hz0 : ∀ r ≤ k, 0 ≤ zs k r := fun r hr => by
    have : (r:ℝ) ≤ k := by exact_mod_cast hr
    exact mul_nonneg (Nat.cast_nonneg r) (by linarith)
  have hzb0 : 0 ≤ zb := Finset.sum_nonneg fun r hr => mul_nonneg (hw r) (hz0 r (by simpa [Nat.lt_succ_iff] using hr))
  have hzb1 : zb ≤ zs k (k / 2) := by
    calc zb ≤ ∑ r ∈ Finset.range (k + 1), w r * zs k (k / 2) := Finset.sum_le_sum fun r hr =>
          mul_le_mul_of_nonneg_left (zs_le_mid (by simpa [Nat.lt_succ_iff] using hr)) (hw r)
      _ = _ := by rw [← Finset.sum_mul, hw1, one_mul]
  have hex : ∃ m, 1 ≤ m ∧ zb ≤ zs k m := ⟨k / 2, by omega, hzb1⟩
  set m := Nat.find hex
  obtain ⟨hm1, hm2⟩ := Nat.find_spec hex
  have hmK : m ≤ k / 2 := Nat.find_min' hex ⟨by omega, hzb1⟩
  obtain ⟨s, hs⟩ : ∃ s, m = s + 1 := ⟨m - 1, by omega⟩
  have hs1 : s + 1 ≤ k / 2 := hs ▸ hmK
  have hlow : zs k s ≤ zb := by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h; simpa [zs] using hzb0
    · have := Nat.find_min hex (m := s) (by omega)
      push Not at this
      exact (this h).le
  have hup : zb ≤ zs k (s + 1) := hs ▸ hm2
  have hlt := zs_lt_succ hs1
  set D := zs k (s + 1) - zs k s
  have hD : 0 < D := sub_pos.mpr hlt
  refine ⟨s, hs1, (zb - zs k s) / D, ⟨div_nonneg (by linarith) hD.le, (div_le_one hD).mpr (by simp only [D]; linarith)⟩, ?_, ?_⟩
  · field_simp; simp only [D]; ring
  · have hsum := Finset.sum_le_sum fun r (hr : r ∈ Finset.range (k + 1)) =>
      mul_le_mul_of_nonneg_left (chord_le hE (by omega : 1 ≤ k) (by simpa [Nat.lt_succ_iff] using hr)
        (by omega : s + 1 ≤ k)) (hw r)
    have e1 : ∑ r ∈ Finset.range (k + 1), w r * (layerScore k r E * (zs k (s + 1) - zs k s)) =
        (∑ r ∈ Finset.range (k + 1), w r * layerScore k r E) * D := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ => by simp only [D]; ring
    have e2 : ∑ r ∈ Finset.range (k + 1), w r * (layerScore k s E * (zs k (s + 1) - zs k r) +
        layerScore k (s + 1) E * (zs k r - zs k s)) =
        layerScore k s E * (zs k (s + 1) - zb) + layerScore k (s + 1) E * (zb - zs k s) := by
      have e3 : ∀ r, w r * (layerScore k s E * (zs k (s + 1) - zs k r) +
          layerScore k (s + 1) E * (zs k r - zs k s)) =
          w r * (layerScore k s E * zs k (s + 1) - layerScore k (s + 1) E * zs k s) +
          (w r * zs k r) * (layerScore k (s + 1) E - layerScore k s E) := fun r => by ring
      simp only [e3]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hw1]
      simp only [zb]; ring
    rw [e1, e2, ← le_div_iff₀ hD] at hsum
    refine hsum.trans (le_of_eq ?_)
    field_simp; simp only [D]; ring

/-- The direct-sum mixture `(1 - t) Q_s ⊕ t Q_{s+1}` of adjacent uniform layers. -/
noncomputable def twoLayer {k s : ℕ} (hsk : s + 1 ≤ k) (hE : 1 < E) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    StairDesign k E :=
  mixD (layerD (by omega : 1 ≤ k) (by omega : s ≤ k) hE) (layerD (by omega : 1 ≤ k) hsk hE) t ht

lemma layerWeight_layerW {k s r : ℕ} (hk : 1 ≤ k) (hsk : s ≤ k) (hE : 1 < E) :
    layerWeight k r E (layerW k s E) = if r = s then 1 else 0 := by
  split_ifs with h
  · rw [h]; exact layerWeight_face_self hk hsk (layerW_mem hk hsk hE) (layerW_off s)
  · exact layerWeight_of_face (layerW_off s) h

lemma twoLayer_weight {k s : ℕ} (hsk : s + 1 ≤ k) (hE : 1 < E) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (r : ℕ) :
    layerWeight k r E (twoLayer hsk hE t ht).1 =
      (1 - t) * (if r = s then 1 else 0) + t * (if r = s + 1 then 1 else 0) := by
  rw [← layerWeight_layerW (by omega : 1 ≤ k) (by omega : s ≤ k) hE,
    ← layerWeight_layerW (by omega : 1 ≤ k) hsk hE]
  exact layerWeight_mix _ _ _ _

lemma twoLayer_sum {k s : ℕ} (hsk : s + 1 ≤ k) (hE : 1 < E) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (f : ℕ → ℝ) :
    ∑ r ∈ Finset.range (k + 1), layerWeight k r E (twoLayer hsk hE t ht).1 * f r =
      (1 - t) * f s + t * f (s + 1) := by
  simp only [twoLayer_weight, add_mul, mul_assoc]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  congr 2
  · simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' _ s, if_pos (Finset.mem_range.mpr (by omega))]
  · simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' _ (s + 1), if_pos (Finset.mem_range.mpr (by omega))]

lemma mixD_sym {k : ℕ} {μ ν : StairDesign k E} (hμ : SymWeights μ.1) (hν : SymWeights ν.1) (t : ℝ)
    (ht : t ∈ Set.Icc (0:ℝ) 1) : SymWeights (mixD μ ν t ht).1 := fun π S => by
  show (1 - t) * μ.1 _ + t * ν.1 _ = (1 - t) * μ.1 _ + t * ν.1 _
  rw [hμ, hν]

lemma twoLayer_sym {k s : ℕ} (hsk : s + 1 ≤ k) (hE : 1 < E) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    SymWeights (twoLayer hsk hE t ht).1 := mixD_sym (layerW_sym s) (layerW_sym (s + 1)) t ht

/-- Loewner comparison of invariant vertex precisions through the two scalars `ψ̄` and `z̄`. -/
theorem precision_le_of_scalars (hd : 2 ≤ d) (hE : 1 < E) {μ ν : Finset (Fin (d + 1)) → ℝ}
    (hμ : SymWeights μ) (hν : SymWeights ν) {zμ zν sμ sν : ℝ}
    (h1 : ∑ s ∈ Finset.range (d + 2), layerWeight (d + 1) s E μ * zs (d + 1) s = zμ)
    (h2 : ∑ s ∈ Finset.range (d + 2), layerWeight (d + 1) s E ν * zs (d + 1) s = zν)
    (h3 : ∑ s ∈ Finset.range (d + 2), layerWeight (d + 1) s E μ * layerScore (d + 1) s E = sμ)
    (h4 : ∑ s ∈ Finset.range (d + 2), layerWeight (d + 1) s E ν * layerScore (d + 1) s E = sν)
    (hz : zμ ≤ zν) (hs : (zν - zμ) / d ≤ (E + 1) * (sν - sμ)) (j : Fin (d + 1)) :
    (vertexPrecision d E ν j - vertexPrecision d E μ j).PosSemidef := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hEpos : 0 < E := by linarith
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · have := (vertexPrecision_isSymm d E ν j).sub (vertexPrecision_isSymm d E μ j)
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact this
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub,
    perm_invariant_quad hd (fun π r c => vertexPrecision_perm hν j π r c),
    perm_invariant_quad hd (fun π r c => vertexPrecision_perm hμ j π r c),
    trace_vertex_sym_eq (by omega) hE hν, trace_vertex_sym_eq (by omega) hE hμ,
    total_vertex_sym hE hν, total_vertex_sym hE hμ]
  have ez : ∀ ρ : Finset (Fin (d + 1)) → ℝ, ∑ s ∈ Finset.range (d + 2), layerWeight (d + 1) s E ρ *
      ((s : ℝ) * ((d + 1 : ℝ) - s)) = ∑ s ∈ Finset.range (d + 2), layerWeight (d + 1) s E ρ * zs (d + 1) s := by
    intro ρ; refine Finset.sum_congr rfl fun s _ => ?_; unfold zs; push_cast; ring
  rw [ez, ez, h1, h2, h3, h4]
  set X := ∑ r, x r
  set N := ∑ r, x r ^ 2
  have hcs : 0 ≤ N - X ^ 2 / d := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d))) (f := x)
    rw [Finset.card_univ, Fintype.card_fin] at this
    rw [sub_nonneg, div_le_iff₀ (by linarith)]
    linarith
  have hEd : 0 < (E + d) / E := by positivity
  have key : ((E + d) * (1 + 1 / E) * sν - (E + d) / E * zν / d) / (d - 1) * (N - X ^ 2 / d) +
        (E + d) / E * zν / d ^ 2 * X ^ 2 -
      (((E + d) * (1 + 1 / E) * sμ - (E + d) / E * zμ / d) / (d - 1) * (N - X ^ 2 / d) +
        (E + d) / E * zμ / d ^ 2 * X ^ 2) =
      (E + d) / E * (((E + 1) * (sν - sμ) - (zν - zμ) / d) / (d - 1) * (N - X ^ 2 / d) +
        (zν - zμ) / d ^ 2 * X ^ 2) := by
    have : (1:ℝ) + 1 / E = (E + 1) / E := by field_simp
    rw [this]; ring
  rw [key]
  refine mul_nonneg hEd.le (add_nonneg (mul_nonneg (div_nonneg (by linarith) (by linarith)) hcs) ?_)
  exact mul_nonneg (div_nonneg (by linarith) (by positivity)) (sq_nonneg _)

/-- Adjacent-layer dominance for permutation-invariant staircase designs. -/
theorem design_adjacent_dominance (hd : 2 ≤ d) (hE : 1 < E) (μ : StairDesign (d + 1) E) (hsym : SymWeights μ.1) :
    ∃ (s : ℕ) (hs : 1 ≤ s ∧ s ≤ (d + 1) / 2) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1),
      (s = (d + 1) / 2 → t = 0) ∧ ∀ j,
      (vertexPrecision d E (twoLayer (by omega : s + 1 ≤ d + 1) hE t ht).1 j - vertexPrecision d E μ.1 j).PosSemidef := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hwnn : ∀ s, 0 ≤ layerWeight (d + 1) s E μ.1 := fun s =>
    Finset.sum_nonneg fun S _ => mul_nonneg (μ.2.1 S) (add_nonneg zero_le_one
      (div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))
  obtain ⟨s, hs, t, ht, hz, hψ⟩ := exists_adjacent (by omega : 2 ≤ d + 1) hE
    (fun s => layerWeight (d + 1) s E μ.1) hwnn (sum_layerWeight_eq_one (by omega) μ.2)
  rcases Nat.eq_zero_or_pos s with h0 | hpos
  · subst h0
    have hz0 : zs (d + 1) 0 = 0 := by simp [zs]
    have hz1 : zs (d + 1) (0 + 1) = d := by simp [zs]
    have hs0 : layerScore (d + 1) 0 E = 0 := by simp [layerScore]
    have hs1 : layerScore (d + 1) (0 + 1) E = d / (E + d) := layerScore_one (by omega) hE
    rw [hz0, hz1, mul_zero, zero_add] at hz
    rw [hs0, hs1, mul_zero, zero_add] at hψ
    refine ⟨1, ⟨le_rfl, by omega⟩, 0, ⟨le_rfl, zero_le_one⟩, fun _ => rfl, fun j => ?_⟩
    refine precision_le_of_scalars hd hE hsym (twoLayer_sym _ hE 0 _) hz
      ((twoLayer_sum (by omega : 1 + 1 ≤ d + 1) hE 0 _ _).trans rfl) rfl
      ((twoLayer_sum (by omega : 1 + 1 ≤ d + 1) hE 0 _ _).trans rfl) ?_ ?_ j
    · have : zs (d + 1) 1 = d := hz1
      rw [this]; nlinarith [ht.2]
    · have h1 : zs (d + 1) 1 = d := hz1
      have h2 : layerScore (d + 1) 1 E = d / (E + d) := hs1
      rw [h1, h2]
      have hEd : 0 < E + (d:ℝ) := by linarith
      have h3 : 1 ≤ (E + 1) * (d / (E + d)) := by
        rw [← mul_div_assoc, one_le_div hEd]; nlinarith
      have h4 : (1 - 0) * (d:ℝ) + 0 * zs (d + 1) (1 + 1) - t * d = d * (1 - t) := by ring
      rw [h4, mul_div_cancel_left₀ _ (by linarith)]
      have h5 : (E + 1) * (d / (E + d)) * (1 - t) ≤ (E + 1) * ((1 - 0) * (d / (E + d)) +
          0 * layerScore (d + 1) (1 + 1) E - ∑ s ∈ Finset.range (d + 2), layerWeight (d + 1) s E μ.1 * layerScore (d + 1) s E) := by
        have : (E + 1) * (d / (E + d)) * (1 - t) = (E + 1) * (d / (E + d) - t * (d / (E + d))) := by ring
        rw [this]
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        linarith
      refine le_trans ?_ h5
      nlinarith [ht.2]
  · refine ⟨s, ⟨hpos, by omega⟩, t, ht, fun h => by omega, fun j => ?_⟩
    refine precision_le_of_scalars hd hE hsym (twoLayer_sym _ hE t ht) hz
      (twoLayer_sum (by omega : s + 1 ≤ d + 1) hE t ht _) rfl
      (twoLayer_sum (by omega : s + 1 ≤ d + 1) hE t ht _) le_rfl ?_ j
    rw [sub_self, zero_div]
    exact mul_nonneg (by linarith) (sub_nonneg.mpr hψ)

lemma patChan_of_epsLDP {k m : ℕ} {ε : ℝ} {Q : DMC (Fin k) (Fin m)} (hQ : IsEpsLDP ε Q) :
    ∃ (ℓ : Fin m → Fin k → ℝ) (a : Fin m → ℝ), (∀ y x, 0 < ℓ y x) ∧ PatChan ℓ a Q :=
  usedPositive_pat (epsLDP_usedPositive hQ)

/-- Lemma 2(1), Fisher form at a vertex: `I_j(Q) ⪯ I_j(Q_μ)`. -/
theorem vertexFisher_refine {ε : ℝ} (hε : 0 < ε) {m : ℕ} (Q : DMC (Fin (d + 1)) (Fin m))
    (hQ : IsEpsLDP ε Q) (j : Fin (d + 1)) :
    (vertexFisher (stairCh (Real.one_lt_exp_iff.mpr hε) (refine2 (by omega) hε Q hQ)) j -
      vertexFisher Q j).PosSemidef := by
  obtain ⟨ℓ, a, hℓ, hp⟩ := patChan_of_epsLDP hQ
  have hE := Real.one_lt_exp_iff.mpr hε
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    ((vertexFisher_isHermitian j).sub (vertexFisher_isHermitian j)) fun x => ?_
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, vertexFisher_quad (stair_pos hE) (stair_pat hE _),
    vertexFisher_quad hℓ hp, ← fisherQuadForm_eq (stair_pos hE) (stair_pat hE _), ← fisherQuadForm_eq hℓ hp,
    sub_nonneg]
  exact bernoulliRefinement_fisher_dpi (by omega) (output_pos (by omega) Q) hε hQ (vertex j).pmf (vertex j).nonneg _

/-- **Theorem 4(2).** Every symmetric `ε`-LDP channel `Q` on `k = d + 1 ≥ 3` symbols is
Fisher-dominated at every vertex by an adjacent two-layer mixture `Q' = (1-t)Q_s ⊕ tQ_{s+1}` with
`1 ≤ s ≤ ⌊k/2⌋` and `t = 0` when `s = ⌊k/2⌋`. Consequently every covariance-monotone Gaussian loss `L`
satisfies `L(I_j(Q')⁻¹) ≤ L(I_j(Q)⁻¹)` at every vertex. -/
theorem symmetric_adjacent_dominance (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) {m : ℕ}
    (Q : DMC (Fin (d + 1)) (Fin m)) (hQ : IsEpsLDP ε Q) (hsym : IsSymmetricChannel Q) :
    ∃ (s : ℕ) (hs : 1 ≤ s ∧ s ≤ (d + 1) / 2) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1),
      (s = (d + 1) / 2 → t = 0) ∧
      (∀ j, (vertexFisher (stairCh (Real.one_lt_exp_iff.mpr hε)
        (twoLayer (by omega : s + 1 ≤ d + 1) (Real.one_lt_exp_iff.mpr hε) t ht)) j - vertexFisher Q j).PosSemidef) ∧
      (Identifying Q → ∀ L : Matrix (Fin d) (Fin d) ℝ → ℝ≥0∞,
        (∀ S S' : Matrix (Fin d) (Fin d) ℝ, S.PosDef → S'.PosDef → (S' - S).PosSemidef → L S ≤ L S') →
        ∀ j, L (vertexFisher (stairCh (Real.one_lt_exp_iff.mpr hε)
          (twoLayer (by omega : s + 1 ≤ d + 1) (Real.one_lt_exp_iff.mpr hε) t ht)) j)⁻¹ ≤ L (vertexFisher Q j)⁻¹) := by
  have hE := Real.one_lt_exp_iff.mpr hε
  obtain ⟨s, hs, t, ht, h1, h2⟩ := design_adjacent_dominance hd hE (refine2 (by omega) hε Q hQ)
    fun π S => bernoulliRefinement_equivariant (by omega) ε hsym π S
  have h3 : ∀ j, (vertexFisher (stairCh hE (twoLayer (by omega : s + 1 ≤ d + 1) hE t ht)) j -
      vertexFisher Q j).PosSemidef := by
    intro j
    have h4 := (h2 j).smul (scaleFactor_pos (by omega : 2 ≤ d + 1) hE).le
    rw [smul_sub, ← vertexFisher_stair (by omega) hE, ← vertexFisher_stair (by omega) hE] at h4
    have h5 := h4.add (vertexFisher_refine hε Q hQ j)
    rwa [sub_add_sub_cancel] at h5
  refine ⟨s, hs, t, ht, h1, h3, fun hid L hL j => ?_⟩
  obtain ⟨ℓ, a, hℓ, hp⟩ := patChan_of_epsLDP hQ
  have hpd := vertexFisher_posDef hℓ hp hid j
  have hpd' : (vertexFisher (stairCh hE (twoLayer (by omega : s + 1 ≤ d + 1) hE t ht)) j).PosDef := by
    have := hpd.add_posSemidef (h3 j)
    rwa [add_sub_cancel] at this
  exact hL _ _ hpd'.inv hpd.inv (inv_sub_inv_posSemidef hpd hpd' (h3 j))

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
