module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Squeeze
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds
open Filter Topology
variable {Q N S : ℕ → ℕ} {α : ℝ} {c : ℕ}
variable (F : ℕ → Type*) [∀ i, Field (F i)] [∀ i, Fintype (F i)]

theorem limit_from_construction (hc : 0 < c) (hq : Tendsto Q atTop atTop)
    (hs : Tendsto (fun i => (S i:ℝ)/(Q i * (Q i:ℝ))) atTop (𝓝 0))
    (hn : Tendsto (fun i => (N i:ℝ)/(Q i * (Q i:ℝ))) atTop (𝓝 (1/(c:ℝ))))
    (ha : 0 < α) (ha' : α ≤ 1/2)
    (hw : ∀ᶠ i in atTop, ∀ k, Q i+1 ≤ k → 2*k ≤ N i →
      ∃ m : ℕ, m*Q i ≤ k+S i+2*Q i ∧ Attains (F i) (Q i) (k-1) (N i) (k-c*(m*m))) :
    Tendsto (fun i => (maximum (F i) (Q i) ⌊α*N i⌋₊ (N i):ℝ)/N i) atTop
      (𝓝 (α*(1-α))) := by
  let K := fun i => ⌊α*N i⌋₊
  obtain ⟨hq',hs',hn'⟩ := ratios hc hq hs hn
  have hk : Tendsto (fun i => (K i:ℝ)/N i) atTop (𝓝 α) :=
    (tendsto_nat_floor_mul_div_atTop ha.le).comp hn'
  have hu := (hk.mul (tendsto_const_nhds (x := (1:ℝ)) |>.sub hk)).add (hq'.const_mul 2)
  rw [mul_zero,add_zero] at hu
  have hlow := hk.sub ((((hk.add hs').add (hq'.const_mul 2)).pow 2).mul (hn.const_mul (c:ℝ)))
  rw [mul_zero,add_zero,add_zero, mul_one_div,div_self (by positivity : (c:ℝ) ≠ 0),mul_one,
    show α-α^2 = α*(1-α) by ring] at hlow
  have hEv : ∀ᶠ i in atTop,
      (K i:ℝ)/N i - ((K i:ℝ)/N i + (S i:ℝ)/N i + 2*((Q i:ℝ)/N i))^2 *
        (c*((N i:ℝ)/(Q i*(Q i:ℝ)))) ≤ (maximum (F i) (Q i) (K i) (N i):ℝ)/N i ∧
      (maximum (F i) (Q i) (K i) (N i):ℝ)/N i ≤
        (K i:ℝ)/N i * (1-(K i:ℝ)/N i) + 2*((Q i:ℝ)/N i) := by
    filter_upwards [hw, hq.eventually (eventually_ge_atTop 3),
      hq'.eventually_lt hk ha] with i hi hqi hlt
    have hk1 : Q i+1 ≤ K i := by
      by_contra! he
      exact hlt.not_ge (div_le_div_of_nonneg_right
        (by exact_mod_cast (show K i ≤ Q i by omega)) (by positivity))
    have hk2 : 2*K i ≤ N i := by
      have hfloor : (K i:ℝ) ≤ α*N i := Nat.floor_le (by positivity)
      have hmul := mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg (α := ℝ) (N i))
      exact_mod_cast (show (2:ℝ)*K i ≤ N i by linarith)
    obtain ⟨m,hm,hA⟩ := hi (K i) hk1 hk2
    exact squeeze_at hqi hk1 hk2 hm hA
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hu
    (hEv.mono fun _ h => h.1) (hEv.mono fun _ h => h.2)

theorem full_limit (hq : Tendsto Q atTop atTop)
    (hfield : ∀ i, ∃ p r : ℕ, p.Prime ∧ CharP (F i) p ∧ Q i = p^r ∧
      Fintype.card (F i) = Q i * Q i)
    (hs : Tendsto (fun i => (S i:ℝ)/(Q i * (Q i:ℝ))) atTop (𝓝 0))
    (hl : ∀ i, N i+S i = Q i*Q i+1)
    (ha : 0 < α) (ha' : α ≤ 1/2) :
    Tendsto (fun i => (maximum (F i) (Q i) ⌊α*N i⌋₊ (N i):ℝ)/N i) atTop
      (𝓝 (α*(1-α))) := by
  have hn := scale_limit (c := 1) Nat.zero_lt_one hq hs 1 (N := N) (by simpa using hl)
  apply limit_from_construction F Nat.zero_lt_one hq hs hn ha ha'
  filter_upwards [hq.eventually (eventually_ge_atTop 8),
    hs.eventually (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))] with i hqi hsi
  have hp : 0 < Q i := by omega
  have hsi' : 4*S i ≤ Q i * Q i := by
    rw [div_lt_iff₀ (by positivity)] at hsi
    exact_mod_cast (show (4:ℝ)*S i ≤ Q i*(Q i:ℝ) by linarith)
  obtain ⟨p,r,hp',hchar,he,hc⟩ := hfield i
  have : Fact p.Prime := ⟨hp'⟩
  intro k hk hn'
  have hi := hl i
  rw [he] at hqi hc hi hsi' hk ⊢
  simp only [one_mul]
  exact near_full hc hqi hi hsi' hk hn'
end InfoTheory.PaperProofs.MaximalHermitianHullMds
