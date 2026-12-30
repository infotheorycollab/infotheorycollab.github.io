import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.ExactPack
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Floors
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset
open scoped Classical

open InfoTheory.Problems.NetworkCodingCapacityDecidability
open InfoTheory.PaperProofs.NetworkCodingCapacityWellPosed
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
variable {V K t M b k m : ℕ} {N : MultiSourceDAG V K}

abbrev Inputs (K M : ℕ) := Fin K → Fin M
abbrev Wire (V K t M : ℕ) := Inputs K M → Fin V → Fin V → Fin (2^t)

/-- Only inputs in S need be decoded. Causality holds on the entire product. -/
structure Reliable (N : MultiSourceDAG V K) (F : Wire V K t M) (S : Finset (Inputs K M)) : Prop where
  dead : ∀ x u v, ¬ (u.val < v.val ∧ N.adj u v = true) → (F x u v).val = 0
  causal : ∀ x y u, (∀ w, F x w u = F y w u) →
    (∀ i, N.src i = u → x i = y i) → ∀ v, F x u v = F y u v
  recover : ∀ x ∈ S, ∀ y ∈ S, ∀ v i, N.dem v i = true →
    (∀ w, F x w v = F y w v) → (∀ j, N.src j = v → x j = y j) → x i = y i

theorem reliable_half {R : ℝ} (h : IsAsympAchievable N R) :
    ∃ L : ℕ, 0 < L ∧ ∀ t : ℕ, L ≤ t →
      ∃ (F : Wire V K t (msgCount t R)) (S : Finset (Inputs K (msgCount t R))),
        Reliable N F S ∧ msgCount t R ^ K ≤ 2 * S.card := by
  obtain ⟨L,hL,hh⟩ := h.2 (1/2) (by norm_num)
  refine ⟨L,hL,fun t ht => ?_⟩
  obtain ⟨F,D,ha,hb,hl,he⟩ := hh t ht
  let M := Nat.max 1 (Nat.floor ((2:ℝ)^((t:ℝ)*R)))
  let bad := Finset.univ.filter (fun x : Fin K → Fin M =>
    ∃ (v : Fin V) (i : Fin K), N.dem v i = true ∧ D v i (fun w => F x w v) x ≠ x i)
  have ok (x : Inputs K M) (hx : x ∈ badᶜ) (v i) (hd : N.dem v i = true) :
      D v i (fun w => F x w v) x = x i := by
    by_contra hn
    exact (mem_compl.mp hx) (mem_filter.mpr ⟨mem_univ _,v,i,hd,hn⟩)
  refine ⟨F,badᶜ,⟨ha,hb,?_⟩,?_⟩
  · intro x hx y hy v i hd hi hs
    rw [← ok x hx v i hd,← ok y hy v i hd,funext hi]
    exact hl _ _ _ _ _ hs
  have hm : 0 < M := msg_pos t R
  try dsimp only at he
  have he' : (bad.card:ℝ) / ((M^K:ℕ):ℝ) ≤ 1/2 := by
    first | exact he | (unfold bad; convert he using 1 <;> congr 6)
  have hc : 2 * bad.card ≤ M^K := by
    have := (div_le_iff₀ (by positivity : (0:ℝ) < ((M^K:ℕ):ℝ))).mp he'
    exact_mod_cast (show (2:ℝ)*bad.card ≤ ((M^K:ℕ):ℝ) by linarith)
  have hs := Finset.card_add_card_compl bad
  rw [show Fintype.card (Fin K → Fin M) = M^K by simp] at hs
  change M^K ≤ 2 * (badᶜ).card
  omega

theorem slope_bound {x y c : ℝ} (L : ℕ)
    (h : ∀ t : ℕ, L ≤ t → t*x ≤ t*y + c) : x ≤ y := by
  by_contra! hlt
  obtain ⟨k,hk⟩ := exists_nat_gt (c/(x-y))
  have hle : (k:ℝ) ≤ (↑(k+L):ℝ) := by exact_mod_cast Nat.le_add_right k L
  have hh := (div_lt_iff₀ (sub_pos.mpr hlt)).mp (hk.trans_le hle)
  linarith [h (k+L) (Nat.le_add_left _ _)]

open Lean in
run_cmd do
  for n in #[``Inputs, ``Wire, ``Reliable, ``reliable_half, ``slope_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
