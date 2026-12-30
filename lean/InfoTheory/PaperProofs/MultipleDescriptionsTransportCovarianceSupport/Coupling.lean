import InfoTheory.PaperProofs.MdBinaryTransportCovariance

/-! Exact binary transport with prescribed side-pair law and arbitrary source bias. -/

namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance

/-- Attainable Hamming sums. The four variables are the masses with X = 1,
in lexicographic side-pair order. The X = 0 masses are their complements in r. -/
def couplingCosts (r00 r01 r10 r11 π : ℝ) : Set ℝ :=
  {d | ∃ u v w z : ℝ, u ∈ Set.Icc 0 r00 ∧ v ∈ Set.Icc 0 r01 ∧
      w ∈ Set.Icc 0 r10 ∧ z ∈ Set.Icc 0 r11 ∧ u + v + w + z = π ∧
      d = (u + v + (r10 - w) + (r11 - z)) + (u + w + (r01 - v) + (r11 - z))}

/-- Lemma 1. The three affine lower bounds are jointly sharp for every bias. -/
theorem exact_binary_transport (r00 r01 r10 r11 π : ℝ)
    (ha : 0 ≤ r00) (hb : 0 ≤ r01) (hc : 0 ≤ r10) (hd : 0 ≤ r11)
    (hs : r00 + r01 + r10 + r11 = 1) (hπ : 0 ≤ π) (hπ' : π ≤ 1) :
    IsLeast (couplingCosts r00 r01 r10 r11 π)
      (max (1 - r00 - r11) (max (r00 - r11 - 1 + 2 * π) (r11 - r00 + 1 - 2 * π))) := by
  constructor
  · by_cases h : π ≤ r11
    · refine ⟨0, 0, 0, π, ⟨le_rfl, ha⟩, ⟨le_rfl, hb⟩, ⟨le_rfl, hc⟩,
        ⟨hπ, h⟩, by ring, ?_⟩
      rw [max_eq_right (by linarith : r00 - r11 - 1 + 2 * π ≤ r11 - r00 + 1 - 2 * π),
          max_eq_right (by linarith)]
      linarith
    by_cases h' : 1 - r00 ≤ π
    · refine ⟨π - (1 - r00), r01, r10, r11, ⟨by linarith, by linarith⟩,
        ⟨hb, le_rfl⟩, ⟨hc, le_rfl⟩, ⟨hd, le_rfl⟩, by linarith, ?_⟩
      rw [max_eq_left (by linarith : r11 - r00 + 1 - 2 * π ≤ r00 - r11 - 1 + 2 * π),
          max_eq_right (by linarith)]
      linarith
    have he : max (1 - r00 - r11)
        (max (r00 - r11 - 1 + 2 * π) (r11 - r00 + 1 - 2 * π)) = 1 - r00 - r11 :=
      max_eq_left (max_le (by linarith) (by linarith))
    rw [he]
    by_cases hv : π - r11 ≤ r01
    · exact ⟨0, π - r11, 0, r11, ⟨le_rfl, ha⟩, ⟨by linarith, hv⟩, ⟨le_rfl, hc⟩,
        ⟨hd, le_rfl⟩, by ring, by linarith⟩
    · exact ⟨0, r01, π - r11 - r01, r11, ⟨le_rfl, ha⟩, ⟨hb, le_rfl⟩,
        ⟨by linarith, by linarith⟩, ⟨hd, le_rfl⟩, by ring, by linarith⟩
  · rintro d ⟨u,v,w,z,⟨hu,hu'⟩,⟨hv,hv'⟩,⟨hw,hw'⟩,⟨hz,hz'⟩,hm,he⟩
    exact max_le (by linarith) (max_le (by linarith) (by linarith))

run_cmd do
  for result in [``couplingCosts, ``exact_binary_transport] do
    let extra := (← Lean.collectAxioms result).filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance
