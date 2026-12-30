import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.BernoulliDepartures
import Lean.Util.CollectAxioms

/-! Continuity of each atom of the actual slotted ALOHA transition. -/

open Filter
open scoped Topology ENNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

private def shiftedArrivalAtom (A : PMF ℕ) (b x : ℕ) : ℝ≥0∞ :=
  if b ≤ x then A (x-b) else 0

private theorem shifted_arrival_atom_sum (A : PMF ℕ) (b x : ℕ) :
    (∑' a : ℕ, A a * (if x = b+a then 1 else 0 : ℝ≥0∞)) = shiftedArrivalAtom A b x := by
  by_cases h : b ≤ x
  · rw [tsum_eq_single (x-b)]
    · have he : x = b+(x-b) := by omega
      simp only [ite_eq_left he,shiftedArrivalAtom,ite_eq_left h,mul_one]
    · intro a ha
      have he : x ≠ b+a := by omega
      simp [he]
  · rw [shiftedArrivalAtom, ite_eq_right h]
    exact tsum_eq_zero_iff.mpr fun a => by
      have he : x ≠ b+a := by omega
      simp [he]

private theorem shifted_arrival_pair_atom (A2 A3 : PMF ℕ) (u v x y : ℕ) :
    (A2.bind fun a => A3.bind fun b => PMF.pure (u+a,v+b)) (x,y) =
      shiftedArrivalAtom A2 u x * shiftedArrivalAtom A3 v y := by
  simp only [PMF.bind_apply, PMF.pure_apply, Prod.mk.injEq]
  calc
    _ = ∑' a : ℕ, A2 a * (if x = u+a then shiftedArrivalAtom A3 v y else 0) := by
      apply tsum_congr
      intro a
      by_cases ha : x = u+a
      · simp only [ha, eq_self, true_and, ite_true]
        exact congrArg (A2 a * ·) (shifted_arrival_atom_sum A3 v y)
      · simp [ha]
    _ = (∑' a : ℕ, A2 a * (if x = u+a then 1 else 0 : ℝ≥0∞)) *
        shiftedArrivalAtom A3 v y := by
      rw [← ENNReal.tsum_mul_right]
      apply tsum_congr
      intro a
      split_ifs <;> simp
    _ = _ := by rw [shifted_arrival_atom_sum]

private theorem slot_atom_formula (P : Params3) (A2 A3 : PMF ℕ) (q z : ℕ × ℕ) :
    (alohaAccessBitSlotLaw P A2 A3 q z).toReal =
      ∑ d : Fin 3, (alohaDepartureLaw P q d).toReal *
        ((shiftedArrivalAtom A2 (q.1 - if d = 1 then 1 else 0) z.1).toReal *
          (shiftedArrivalAtom A3 (q.2 - if d = 2 then 1 else 0) z.2).toReal) := by
  rw [aloha_access_bit_slot_eq]
  unfold alohaSlotLaw
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum
      (fun d _ => ENNReal.mul_ne_top ((alohaDepartureLaw P q).apply_ne_top d) (PMF.apply_ne_top _ _))]
  apply Finset.sum_congr rfl
  intro d _
  rw [ENNReal.toReal_mul]
  congr 1
  change ((A2.bind fun a => A3.bind fun b =>
    PMF.pure ((q.1 - if d = 1 then 1 else 0)+a, (q.2 - if d = 2 then 1 else 0)+b)) (z.1,z.2)).toReal = _
  rw [shifted_arrival_pair_atom, ENNReal.toReal_mul]

private theorem departure_atom_formula (P : Params3) (q : ℕ × ℕ) (d : Fin 3) :
    (alohaDepartureLaw P q d).toReal =
      max (if d = 0 then 1 - (alohaDepartureProb2 P q + alohaDepartureProb3 P q)
        else if d = 1 then alohaDepartureProb2 P q else alohaDepartureProb3 P q) 0 := by
  rw [alohaDepartureLaw, PMF.ofFintype_apply]
  rfl

set_option maxHeartbeats 800000 in
/-- Every one-slot atom is continuous in the three attempt probabilities
and in the individual atoms of the two independent arrival laws. -/
theorem aloha_slot_atoms_tendsto {ι : Type*} {F : Filter ι}
    (P : ι → Params3) (P₀ : Params3) (A2 A3 : ι → PMF ℕ) (A2₀ A3₀ : PMF ℕ)
    (h1 : Tendsto (fun i => (P i).p1) F (𝓝 P₀.p1))
    (h2 : Tendsto (fun i => (P i).p2) F (𝓝 P₀.p2))
    (h3 : Tendsto (fun i => (P i).p3) F (𝓝 P₀.p3))
    (ha2 : ∀ n, Tendsto (fun i => (A2 i n).toReal) F (𝓝 (A2₀ n).toReal))
    (ha3 : ∀ n, Tendsto (fun i => (A3 i n).toReal) F (𝓝 (A3₀ n).toReal)) (q z : ℕ × ℕ) :
    Tendsto (fun i => (alohaAccessBitSlotLaw (P i) (A2 i) (A3 i) q z).toReal)
      F (𝓝 (alohaAccessBitSlotLaw P₀ A2₀ A3₀ q z).toReal) := by
  have hq1 : Tendsto (fun i => (P i).q1) F (𝓝 P₀.q1) :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  have hd2 : Tendsto (fun i => alohaDepartureProb2 (P i) q) F (𝓝 (alohaDepartureProb2 P₀ q)) := by
    unfold alohaDepartureProb2 Params3.r2 Params3.s2
    split_ifs <;> first
    | exact tendsto_const_nhds
    | exact hq1.mul h2
    | exact (hq1.mul h2).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h3)
  have hd3 : Tendsto (fun i => alohaDepartureProb3 (P i) q) F (𝓝 (alohaDepartureProb3 P₀ q)) := by
    unfold alohaDepartureProb3 Params3.r3 Params3.s3
    split_ifs <;> first
    | exact tendsto_const_nhds
    | exact hq1.mul h3
    | exact (hq1.mul h3).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h2)
  have hd (d : Fin 3) :
      Tendsto (fun i => (alohaDepartureLaw (P i) q d).toReal) F (𝓝 (alohaDepartureLaw P₀ q d).toReal) := by
    by_cases hd0 : d = 0
    · simpa only [departure_atom_formula, ite_eq_left hd0] using
        (((tendsto_const_nhds (x := (1 : ℝ))).sub (hd2.add hd3)).max
          (tendsto_const_nhds (x := (0 : ℝ))))
    · by_cases hd1 : d = 1
      · simpa only [departure_atom_formula, ite_eq_right hd0, ite_eq_left hd1] using
          (hd2.max (tendsto_const_nhds (x := (0 : ℝ))))
      · simpa only [departure_atom_formula, ite_eq_right hd0, ite_eq_right hd1] using
          (hd3.max (tendsto_const_nhds (x := (0 : ℝ))))
  have ha (A : ι → PMF ℕ) (A₀ : PMF ℕ)
      (h : ∀ n, Tendsto (fun i => (A i n).toReal) F (𝓝 (A₀ n).toReal)) (b x : ℕ) :
      Tendsto (fun i => (shiftedArrivalAtom (A i) b x).toReal) F
        (𝓝 (shiftedArrivalAtom A₀ b x).toReal) := by
    by_cases hb : b ≤ x
    · simpa only [shiftedArrivalAtom, ite_eq_left hb] using h (x-b)
    · simpa only [shiftedArrivalAtom, ite_eq_right hb, ENNReal.toReal_zero] using
        (tendsto_const_nhds (x := (0 : ℝ)) (f := F))
  have hterm (d : Fin 3) := (hd d).mul
    ((ha A2 A2₀ ha2 (q.1 - if d = 1 then 1 else 0) z.1).mul
      (ha A3 A3₀ ha3 (q.2 - if d = 2 then 1 else 0) z.2))
  simp only [slot_atom_formula, Fin.sum_univ_three]
  exact ((hterm 0).add (hterm 1)).add (hterm 2)

open Lean Elab Command in
run_cmd do
  let n := ``aloha_slot_atoms_tendsto
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
