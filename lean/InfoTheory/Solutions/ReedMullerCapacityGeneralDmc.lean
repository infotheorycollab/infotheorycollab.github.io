import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.CapacityAchievability

namespace InfoTheory.Solutions.ReedMullerCapacityGeneralDmc

open InfoTheory.Problems.ReedMullerCapacityGeneralDmc
open InfoTheory.PaperProofs.ReedMullerGeneralDmc

/-- Plain binary Reed–Muller codes attain every rate below the uniform-input
mutual information of a finite binary-input DMC. -/
theorem proof : InfoTheory.Problems.ReedMullerCapacityGeneralDmc.Statement := by
  intro k W R ε _ hR hRI hε
  obtain ⟨m₀, _, hAchievable⟩ := reed_muller_uniform_input_achievability W hR hRI hε
  refine ⟨m₀, fun m hm => ?_⟩
  obtain ⟨r, dec, hr, hRate, hError⟩ := hAchievable m hm
  refine ⟨r, rmCodeFinset m r, fun y => (dec y).val, hr, mem_rmCodeFinset_iff, ?_, ?_⟩
  · simpa only [Nat.cast_pow, Nat.cast_ofNat] using hRate
  · rw [rmBlockError_eq_decoderRisk]
    exact hError

end InfoTheory.Solutions.ReedMullerCapacityGeneralDmc
