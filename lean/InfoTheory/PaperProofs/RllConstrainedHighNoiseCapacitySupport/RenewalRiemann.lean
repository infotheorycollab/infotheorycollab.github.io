import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalWindow
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ShortWindow

/-! The renewal profile is antitone up to the end of the last cell.
Consequently the one-sided Riemann sum misses at most one endpoint. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset Set
noncomputable section

variable {F : ℝ → ℝ} {J : ℝ}

lemma renewal_anti (N : ℕ) : AntitoneOn (renewalProfile N) (Icc (0:ℝ) 2) := by
  intro x hx y hy he
  have hp : 0 < 2*(N:ℝ)+1 := by positivity
  have h₁ (a b : ℝ) (h : a ≤ b) :
      1-b+b/(2*N+1) ≤ 1-a+a/(2*N+1) := by
    have hc : (b-a)/(2*N+1) ≤ b-a :=
      div_le_self (sub_nonneg.mpr h) (by simp)
    rw [sub_div] at hc
    linarith
  have h₂ (a b : ℝ) (h : a ≤ b) (hu : b ≤ 2) :
      (2-b)^2/(2*N+1) ≤ (2-a)^2/(2*N+1) :=
    div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by linarith) (by linarith) _) hp.le
  unfold renewalProfile
  split_ifs with h g g
  · exact h₁ x y he
  · linarith
  · exact (h₂ 1 y (by linarith) hy.2).trans
      ((show ((2:ℝ)-1)^2/(2*N+1) = 1-1+1/(2*N+1) by ring).trans_le (h₁ x 1 g))
  exact h₂ x y he hy.2

lemma renewal_riemann (hF : ShortProfile F J) (n L : ℕ) (hl : 0 < L) :
    let w := ∑ i ∈ range (2*L), F (profileAt n L (i+1))
    |w - L*renewalJ F (n+1)| ≤ 1 := by
  intro w
  have hp : (0:ℝ) < L := by positivity
  let g := fun x => F (renewalProfile (n+1) x)
  let f := fun x : ℝ => g (x/L)
  have hb (x : ℝ) (hx : x ∈ Icc (0:ℝ) (0+↑(2*L:ℕ))) :
      x/L ∈ Icc (0:ℝ) 2 :=
    ⟨div_nonneg hx.1 hp.le,(div_le_iff₀ hp).mpr (by simpa using hx.2)⟩
  have hm : AntitoneOn f (Icc (0:ℝ) (0+↑(2*L:ℕ))) := by
    intro x hx y hy he
    obtain ⟨hx1,hx2⟩ := hb _ hx
    obtain ⟨hy1,hy2⟩ := hb _ hy
    exact hF.mono (renewal_profile_mem _ hy1 hy2) (renewal_profile_mem _ hx1 hx2)
      (renewal_anti _ ⟨hx1,hx2⟩ ⟨hy1,hy2⟩ (div_le_div_of_nonneg_right he hp.le))
  have hi : (∫ x in (0:ℝ)..0+↑(2*L:ℕ), f x) = L*renewalJ F (n+1) := by
    unfold f
    rw [intervalIntegral.integral_comp_div g hp.ne',zero_div,zero_add,Nat.cast_mul,
      Nat.cast_ofNat,mul_div_cancel_right₀ _ hp.ne',smul_eq_mul]
    rfl
  have he : ∑ i ∈ range (2*L), f (0+↑(i+1:ℕ)) = w := by
    refine sum_congr rfl fun i hi' => ?_
    have hs : (↑(i+1:ℕ):ℝ)/L ≤ 2 :=
      (div_le_iff₀ hp).mpr (by exact_mod_cast (show i+1 ≤ 2*L from mem_range.mp hi'))
    rw [profileAt,min_eq_right hs,zero_add]
  have h1 := hm.integral_le_sum
  have h2 := hm.sum_le_integral
  rw [he,hi] at h2
  rw [hi] at h1
  have hs := sum_range_succ' (fun i : ℕ => f (0+i)) (2*L)
  rw [sum_range_succ,he] at hs
  have h0 : f (0+↑(0:ℕ)) = F 1 := by simp [f,g,renewalProfile]
  rw [h0] at hs
  have hn : 0 ≤ f (0+↑(2*L:ℕ)) := hF.nonneg _
  rw [abs_le]
  constructor <;> linarith only [hn,h1,h2,hs,hF.one]

end
run_cmd do
  for result in #[``renewal_anti, ``renewal_riemann] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
