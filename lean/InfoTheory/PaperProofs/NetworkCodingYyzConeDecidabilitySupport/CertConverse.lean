import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertFano
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Cert
open Set Filter Topology InfoTheory.Problems.NetworkCodingCapacityDecidability
open InfoTheory.PaperProofs.NetworkCodingCapacityWellPosed
open scoped Classical
variable {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]
variable {V K t M n B : ℕ}

/-- The exact code, alphabet and error predicate used by the frozen network model. -/
abbrev CodeAt (net : MultiSourceDAG V K) (R ε : ℝ) (t : ℕ) : Prop :=
      let M : ℕ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((t : ℝ) * R)))
      ∃ (edgeVal : (Fin K → Fin M) → Fin V → Fin V → Fin (2 ^ t))
        (dec : ∀ (v : Fin V) (i : Fin K), (Fin V → Fin (2 ^ t)) → (Fin K → Fin M) → Fin M),
        (∀ msg u v, ¬ (u.1 < v.1 ∧ net.adj u v = true) → (edgeVal msg u v).1 = 0) ∧
        (∀ msg₁ msg₂ u,
          (∀ w : Fin V, edgeVal msg₁ w u = edgeVal msg₂ w u) →
          (∀ i : Fin K, net.src i = u → msg₁ i = msg₂ i) →
          ∀ v : Fin V, edgeVal msg₁ u v = edgeVal msg₂ u v) ∧
        (∀ v i inc msg₁ msg₂,
          (∀ j : Fin K, net.src j = v → msg₁ j = msg₂ j) →
          dec v i inc msg₁ = dec v i inc msg₂) ∧
        let errCount : ℕ :=
          (Finset.univ.filter (fun msg : Fin K → Fin M =>
            ∃ (v : Fin V) (i : Fin K), net.dem v i = true ∧
              dec v i (fun w : Fin V => edgeVal msg w v) msg ≠ msg i)).card
        (errCount : ℝ) / ((M ^ K : ℕ) : ℝ) ≤ ε

theorem frequent_hit {net : MultiSourceDAG V K} {r R : ℝ} (hr : r < R) (hR : 0 ≤ R)
    (hcodes : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ t ≥ N, CodeAt net R ε t) : Hit net r := by
  let ε := min (1/2:ℝ) ((R-r)/(2*(R+1)))
  have hp : 0 < ε := lt_min (by norm_num) (div_pos (sub_pos.mpr hr) (by positivity))
  have hε : ε ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hgap : 0 < (1-ε)*R - r := by
    have e := (le_div_iff₀ (by positivity : 0 < 2*(R+1))).mp
      (show ε ≤ (R-r)/(2*(R+1)) from min_le_right ..)
    linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (2/((1-ε)*R-r))
  obtain ⟨t,hk',hc⟩ := hcodes ε hp (k+1)
  have ht : 0 < t := by omega
  have hb : 2 < t*((1-ε)*R-r) :=
    (div_lt_iff₀ hgap).mp (hk.trans_le (by exact_mod_cast (show k ≤ t by omega)))
  let M : ℕ := Nat.max 1 (Nat.floor ((2 : ℝ)^((t:ℝ)*R)))
  have hm : 0 < M := size_pos t R
  letI : NeZero M := ⟨hm.ne'⟩
  obtain ⟨F,d,ha,hb',hd,he⟩ := hc
  refine ⟨t,M,ht,hm,F,⟨ha,hb'⟩,?_⟩
  rintro ⟨⟨v,i⟩,hv⟩
  let p := fun x : Msg K M => ∃ u j, net.dem u j = true ∧
    d u j (fun w => F x w u) x ≠ x j
  let g := fun y : View V K t M => d v i y.1 y.2
  have step (x : Msg K M) (hx : g (view net F v x) ≠ x i) : p x := by
    refine ⟨v,i,hv,?_⟩
    have e : g (view net F v x) = d v i (fun w => F x w v) x :=
      hd v i _ (restrictMsg net v x) x fun j hj => by simp [restrictMsg,hj]
    rwa [← e]
  refine lt_of_lt_of_le ?_ (fano (M := M) i (view net F v) g p step he)
  have e := mul_le_mul_of_nonneg_left (size_lower t R) (sub_nonneg.mpr hε)
  change (t:ℝ)*r < (1-ε)*log2 (size t R) - 1
  linarith

lemma converse {net : MultiSourceDAG V K} {r : ℝ} (h : r < dagAsympCapacity net) :
    Hit net r := by
  obtain ⟨R,hR,hr⟩ : ∃ R, IsAsympAchievable net R ∧ r < R := by
    by_contra! e
    exact h.not_ge (csSup_le ⟨0,zero_achievable net⟩ fun x hx => e x hx)
  obtain ⟨hR,hcodes⟩ := hR
  apply frequent_hit hr hR
  intro ε hε N
  obtain ⟨k,_,hk⟩ := hcodes ε hε
  exact ⟨max N k,le_max_left ..,hk _ (le_max_right ..)⟩

open Lean in
run_cmd do
  for n in #[``CodeAt, ``frequent_hit, ``converse] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Cert
end
