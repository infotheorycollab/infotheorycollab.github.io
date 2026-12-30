import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ForecastReveal

/-! The expected cost of a prefix with two or more reveals is bounded
by the sum of ordered pair probabilities. A single reveal is charged
its own conditional binary deficit. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset InfoTheory.Bridge InfoTheory.Known.Operational
noncomputable section

variable {n : ℕ} {P : ProbDist (Words (n+1))} {d : ℝ} {u : ℕ → ℝ}

def revealProxy (d : ℝ) (u : ℕ → ℝ) (m : Words n) :=
  deficit d + (∑ i : Fin n, inclusion {i} m*deficit (u (n-i.val))) +
    ∑ i : Fin n, ∑ j : Fin n, bothRevealed i j m

lemma proxy_average (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) (d : ℝ) (u : ℕ → ℝ) :
    av (revealLaw t ht hu n) (revealProxy d u) ≤
      deficit d + t*(∑ i : Fin n, deficit (u (n-i.val)))+(n:ℝ)^2*t^2 := by
  let P := revealLaw t ht hu n
  have he (i : Fin n) : av P (fun m => inclusion {i} m*deficit (u (n-i.val))) =
      t*deficit (u (n-i.val)) := by
    have hs (c : ℝ) : av P (fun m => inclusion {i} m*c) = av P (inclusion {i})*c := by
      simp only [av,sum_mul,mul_assoc]
    simp [hs,P,reveal_probability]
  unfold revealProxy
  rw [av_add,av_add,av_const,av_sum _ (fun i m => inclusion {i} m*deficit (u (n-i.val)))]
  unfold P at he
  simp only [he,mul_sum]
  apply add_le_add le_rfl
  rw [av_sum _ (fun i m => ∑ j, bothRevealed i j m)]
  calc
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, t^2 := by
      refine sum_le_sum fun i _ => ?_
      rw [av_sum _ (fun j => bothRevealed i j)]
      exact sum_le_sum fun j _ => both_probability t ht hu i j
    _ = _ := by simp [pow_two]; ring

lemma deficit_sign {z a : ℝ} (hz : |z| ≤ a) (ha : a ≤ 1) : deficit z ≤ deficit a := by
  have he : deficit z = deficit |z| := by
    rcases le_total 0 z with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,show -z = (-1:ℝ)^1*z by ring,deficit_phase]
  rw [he]
  exact profile_bec.mono ⟨abs_nonneg _,hz.trans ha⟩ ⟨(abs_nonneg _).trans hz,ha⟩ hz

lemma deficit_signal {a x m : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1)
    (hm : 0 ≤ m) (h : |x| ≤ a*m) : deficit (x/m) ≤ deficit a := by
  apply deficit_sign _ hu
  rcases hm.eq_or_lt with h0|hp
  · simp [← h0,ha]
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact h

variable (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1)
local notation "E" => erasureDmc t ht hu

lemma proxy_bound (h : WindowControl P d u) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hv : ∀ k, 0 ≤ u k ∧ u k ≤ 1) (x m : Words n) :
    deficit (signAt E P (revealed m x)/massAt E P (revealed m x)) ≤ revealProxy d u m := by
  have hn (i : Fin n) : 0 ≤ inclusion {i} m*deficit (u (n-i.val)) :=
    mul_nonneg (by unfold inclusion; split <;> norm_num) (profile_bec.nonneg _)
  have hs := sum_nonneg (s := univ) (fun i _ => hn i)
  have hb (i : Fin n) := sum_nonneg (s := univ) (fun j _ => both_nonneg i j m)
  have h2 := sum_nonneg (s := univ) (fun i _ => hb i)
  unfold revealProxy
  by_cases h0 : keptMask m = ∅
  · exact ((deficit_signal hd hd' (mass_pos E P _) (signal_empty t ht hu h x m h0)).trans
      (le_add_of_nonneg_right hs)).trans (le_add_of_nonneg_right h2)
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr h0
  by_cases h1 : keptMask m = {i}
  · have hh := single_le_sum (fun j _ => hn j) (mem_univ i)
    rw [show inclusion {i} m = 1 by simp [inclusion,h1],one_mul] at hh
    exact (((deficit_signal (hv _).1 (hv _).2 (mass_pos E P _)
      (signal_single t ht hu h x m i h1)).trans hh).trans
      (le_add_of_nonneg_left (profile_bec.nonneg d))).trans (le_add_of_nonneg_right h2)
  have hx : ∃ j ∈ keptMask m, j ≠ i := by
    by_contra! h'
    exact h1 (Subset.antisymm (fun j hj => mem_singleton.mpr (h' j hj)) (singleton_subset_iff.mpr hi))
  obtain ⟨j,hj,hji⟩ := hx
  have hh := single_le_sum (fun k _ => both_nonneg i k m) (mem_univ j)
  rw [show bothRevealed i j m = 1 by
    simp [bothRevealed,hji.symm,inclusion,Finset.insert_subset_iff,hi,hj]] at hh
  have hu' := hh.trans (single_le_sum (fun k _ => hb k) (mem_univ i))
  have ha := (deficit_signal zero_le_one le_rfl (mass_pos E P (revealed m x))
    (by rw [one_mul]; exact sign_at_bound E P _)).trans profile_bec.one
  exact (ha.trans hu').trans (le_add_of_nonneg_left (add_nonneg (profile_bec.nonneg d) hs))

end
run_cmd do
  for result in #[``proxy_average, ``deficit_sign, ``deficit_signal, ``proxy_bound] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
