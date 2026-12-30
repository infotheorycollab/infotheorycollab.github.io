import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.CosetRates
import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.BookRates

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

open MultiReceiverWiretapXorEve.Shearer Known.Operational
namespace Nested
variable {G : Type} [Fintype G] [AddCommGroup G]

lemma cost_zero (ν : ProbDist G) :
    Frontier.cost ν (diracDist 0) = shannonEntropy ν := by
  have h : (ν.prod (diracDist (0:G))).map (fun z => z.2+z.1) = ν := by
    apply probDist_eq_of_pmf
    intro x
    simp only [ProbDist.map,ProbDist.prod,diracDist,Fintype.sum_prod_type]
    have he (y : G) : (∑ z : G, if z+y=x then ν.pmf y * (if z=0 then 1 else 0) else 0)
        = if y=x then ν.pmf y else 0 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro z _ hz
        simp [hz]
      simp
    simp only [he]
    simp
  rw [Frontier.cost,H,h]

lemma entropy_zero (G : Type) [Fintype G] [AddCommGroup G] :
    shannonEntropy (diracDist (0:G)) = 0 := by
  apply Finset.sum_eq_zero
  intro x _
  by_cases h : x = 0 <;> simp [diracDist,h,negPLogP,log2]

variable (F : Type) [Field F] [Fintype F] [Module F G]

include F in
theorem km_point (ν : ProbDist G) :
    Region ν (shannonEntropy ν) (log2 (Fintype.card G)+shannonEntropy ν)
      (log2 (Fintype.card G)) := by
  have h := (nested F ν (diracDist 0)).full
  rwa [cost_zero,entropy_zero,sub_zero] at h

include F in
theorem raw_point (ν : ProbDist G) :
    Region ν (log2 (Fintype.card G)) (log2 (Fintype.card G)) (log2 (Fintype.card G)) := by
  have hm := entropy_le_cost ν ProbDist.uniform
  rw [shannonEntropy_uniform] at hm
  have hx : Frontier.cost ν ProbDist.uniform = log2 (Fintype.card G) :=
    le_antisymm (shannonEntropy_le_log2_card _) hm
  have h := (nested F ν ProbDist.uniform).full
  rwa [hx,shannonEntropy_uniform,sub_self,add_zero] at h

include F in
theorem decode_trim (ν : ProbDist G) {c : ℝ} (hc : 0 ≤ c)
    (hc' : c ≤ log2 (Fintype.card G) - shannonEntropy ν) :
    Region ν 0 c c := by
  intro ε he
  filter_upwards [short_book F ν (diracDist 0) he,eventual_product 1 he] with n hn hn'
  obtain ⟨C,hs,hk,_,hx⟩ := hn
  rw [cost_zero,entropy_zero,add_zero] at hx
  rw [entropy_zero,mul_zero,Real.rpow_zero] at hk
  letI : Subsingleton C.K := Fintype.card_le_one_iff_subsingleton.mp (by exact_mod_cast hk)
  let M := ⌈(2:ℝ)^(n*(c-ε))⌉₊
  have hm : M ≤ Fintype.card C.X := Nat.ceil_le.mpr
    ((Real.rpow_le_rpow_of_exponent_le one_le_two
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hc' ε) (Nat.cast_nonneg _))).trans hx)
  letI : NeZero M := ⟨(Nat.ceil_pos.mpr (by positivity : 0 < (2:ℝ)^(n*(c-ε)))).ne'⟩
  let i : Fin M ↪ C.X := (Fin.castLEEmb hm).trans (Fintype.equivFin C.X).symm.toEmbedding
  let B := C.restrict i
  letI : Subsingleton B.K := inferInstanceAs (Subsingleton C.K)
  refine ⟨B.forward,hs,?_,?_,?_⟩
  · change (Fintype.card Unit:ℝ) ≤ _
    rw [Fintype.card_unit,Nat.cast_one]
    exact Real.one_le_rpow one_le_two (by positivity)
  · change (Fintype.card (Fin M):ℝ) ≤ _
    rw [Fintype.card_fin]
    have h₁ : (M:ℝ) < (2:ℝ)^(n*(c-ε))+1 := Nat.ceil_lt_add_one (by positivity)
    have h₂ : (2:ℝ)^(n*(c-ε)) ≤ 2^(n*c) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    have h₃ : (2:ℝ)^(n*c+1) ≤ 2^(n*(c+ε)) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    rw [Real.rpow_add zero_lt_two,Real.rpow_one] at h₃
    linarith [Real.one_le_rpow (x:=(2:ℝ)) one_le_two (show 0 ≤ n*c by positivity)]
  change _ ≤ (Fintype.card (Fin M):ℝ)
  rw [Fintype.card_fin]
  exact Nat.le_ceil _

include F in
theorem decode_forward (ν : ProbDist G) :
    let c := log2 (Fintype.card G) - shannonEntropy ν
    Region ν 0 c c :=
  decode_trim F ν (sub_nonneg.mpr (shannonEntropy_le_log2_card ν)) le_rfl
end Nested

open Lean in
run_cmd do
  for n in #[``Nested.km_point, ``Nested.raw_point, ``Nested.decode_forward] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
