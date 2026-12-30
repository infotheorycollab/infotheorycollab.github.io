import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.ConverseLimsup

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
open Real Set Filter Topology
open scoped Classical BigOperators




variable {s : ℕ} (D : ℕ → Instance s)

/-- Even permitting a different order for each fully covered message,
a fixed rate excess leaves only an exponentially small covered fraction. -/
theorem covered_fraction {p : ℝ} (hp : p ∈ Ioo (0:ℝ) (1/2)) (h : Growth D)
    (hs : ∀ j : Fin s, Tendsto (fun n => log ((D n).P.ell j) / (D n).m) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ M K : ℕ, 0 < M → depth p s + η ≤ bitRate (D n) M →
      represents (D n) p K →
      (K:ℝ) / M ≤ exp (-(η/2)*(lengthNat (D n)*log 2)) := by
  have he : 0 < η/4 := by positivity
  filter_upwards [eventual_converse D hp h he,
    (small_local D h hs).eventually (gt_mem_nhds he),
    (grows D h).eventually (eventually_gt_atTop 0)] with n hn hl hg
  intro M K hM hr hc
  by_cases hk : K = 0
  · rw [hk,Nat.cast_zero,zero_div]; exact (exp_pos _).le
  have hK := Nat.pos_of_ne_zero hk
  have h' : bitRate (D n) K - bitRate (D n) M ≤ -(η/2) := by
    linarith [hn _ hK hc]
  have hp' := mul_pos hg ln2
  rw [← log_le_iff_le_exp (by positivity),log_div (by positivity) (by positivity),
    ← div_le_iff₀ hp',sub_div]
  exact h'


open Lean in
run_cmd do
  for n in #[``covered_fraction] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
end
