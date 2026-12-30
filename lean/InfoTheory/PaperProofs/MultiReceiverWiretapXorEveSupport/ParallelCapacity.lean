import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.ParallelBlock
import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.Leakage
import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.ContinuityPrefix
import InfoTheory.Bridge.WiretapCoding
import InfoTheory.Bridge.WynerZiv
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Parallel
open InfoTheory.Bridge Continuity
variable {X Y Z M S : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype M] [Fintype S]

variable {K n : ℕ} {A B C : Fin K → Type} [∀ j, Fintype (A j)] [∀ j, Fintype (B j)]
  [∀ j, Fintype (C j)]


def eve (q : ProbDist S) (V : S → ∀ j, DMC (A j) (B j)) :=
  tag q fun s => parallel (V s)

def proj (q : ProbDist S) (V : S → ∀ j, DMC (A j) (B j)) (j : Fin K) :=
  tag q fun s => V s j

def bob (W : ∀ j, DMC (A j) (C j)) (j : Fin K) := lift (W j) (fun x : ∀ j, A j => x j)

lemma eve_leakage (P : ProbDist M) (T : ∀ j, DMC M (Fin n → A j))
    (q : ProbDist S) (V : S → ∀ j, DMC (A j) (B j)) :
    mutualInfo ((dmcComp (encode T) ((eve q V).power n)).joint P) ≤
    ∑ j, mutualInfo ((dmcComp (T j) ((proj q V j).power n)).joint P) := by
  simp only [eve,proj,tag_power,pass_eve]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin K)))]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (leakage_subadd P _ _ fun _ _ => rfl) ((iidDist q n).nonneg s)

lemma project_eve (q : ProbDist S) (V : S → ∀ j, DMC (A j) (B j)) (j : Fin K) :
    dmcComp (eve q V) (det fun z => (z.1,z.2 j)) =
      lift (proj q V j) (fun x : ∀ j, A j => x j) := by
  classical
  apply ext; intro x z; rcases z with ⟨s,b⟩
  change (∑ z : S × (∀ j, B j), q.pmf z.1 * (parallel (V z.1)).trans x z.2 *
    (det (fun z : S × (∀ j, B j) => (z.1,z.2 j))).trans z (s,b)) = q.pmf s * (V s j).trans (x j) b
  rw [Fintype.sum_prod_type,Finset.sum_eq_single s]
  · simp only [mul_assoc,← Finset.mul_sum]
    congr 1
    have h := congrArg (fun D : DMC (∀ j, A j) (B j) => D.trans x b)
      (bundle_proj (fun i => lift (V s i) (fun x : ∀ j, A j => x i)) j)
    simpa [parallel,det,dmcComp,lift] using h
  · intro t _ ht; simp [det,ht]
  · simp

def rate (P : ProbDist M) (T : DMC M X) (W : DMC X Y) :=
  mutualInfo ((dmcComp T W).joint P)

def single (W : DMC X Y) (E : DMC X Z) :=
  sSup {r : ℝ | ∃ (U : Type) (u : Fintype U) (P : ProbDist U) (T : DMC U X),
    r = rate P T W - rate P T E}

/-- The standard wiretap tensorization bound (Csiszár–Körner converse). -/
def CK : Prop := ∀ {X Y Z M : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype M]
    (W : DMC X Y) (E : DMC X Z) (n : ℕ) (P : ProbDist M) (T : DMC M (Fin n → X)),
    rate P T (W.power n) - rate P T (E.power n) ≤ n * single W E

/-- Single-user coding theorem in information form, after Fano's inequality. -/
def Coding : Prop := ∀ {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [Nonempty X]
    (W : DMC X Y) (E : DMC X Z) (R : ℝ), 0 ≤ R → R < single W E →
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    let m := max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)))
    letI : NeZero m := ⟨by dsimp [m];omega⟩
    ∃ T : DMC (Fin m) (Fin n → X),
      n * (R - ε) ≤ rate ProbDist.uniform T (W.power n) ∧
      rate ProbDist.uniform T (E.power n) ≤ n * ε

variable [NeZero K] [∀ j, Nonempty (A j)]
variable (W : ∀ j, DMC (A j) (C j)) (q : ProbDist S) (V : S → ∀ j, DMC (A j) (B j))

set_option maxHeartbeats 1000000 in
lemma upper (ck : CK) (p : Prefix (∀ j, A j)) (j : Fin K) :
    blockScore (bob W) (eve q V) p ≤ single (W j) (proj q V j) := by
  let T := condChannelOfJoint p.law
  let P := p.law.fst
  let f := fun x : ∀ j, A j => x j
  have h (D : Type) [Fintype D] (U : DMC (∀ j, A j) D) :
      blockInfo U p = rate P T (U.power p.n) := by
    unfold blockInfo rate
    rw [← transmit_joint, show T.joint P = p.law from disintegrate _]
  have hl (D : Type) [Fintype D] (U : DMC (A j) D) :
      rate P T ((lift U f).power p.n) = rate P (dmcComp T ((det f).power p.n)) (U.power p.n) := by
    rw [← det_comp,dmcComp_power,rate,rate,assoc]
  have hd := det_info P (dmcComp T ((eve q V).power p.n))
    (fun z i => ((z i).1,(z i).2 j))
  rw [← det_power (fun z : S × (∀ i, B i) => (z.1,z.2 j)),assoc,← dmcComp_power,project_eve] at hd
  unfold blockScore
  apply (div_le_iff₀ (by exact_mod_cast p.hn : (0:ℝ) < p.n)).mpr
  refine le_trans (sub_le_sub (Finset.inf'_le _ (Finset.mem_univ j)) le_rfl) ?_
  rw [h,h,bob,mul_comm]
  change rate P T ((lift (W j) f).power _) - _ ≤ _
  rw [hl]
  have hu := ck (W j) (proj q V j) p.n P (dmcComp T ((det f).power p.n))
  rw [← hl _ (proj q V j)] at hu
  exact le_trans (sub_le_sub_left hd _) hu

lemma unit_zero (P : ProbDist (Unit × Y)) : mutualInfo P = 0 := by
  apply (mutualInfo_eq_zero_iff_indep _).mpr
  have h : P.fst.pmf () = 1 := by simpa using P.fst.sum_one
  apply law_ext; rintro ⟨⟨⟩,y⟩
  simp [ProbDist.prod,h,ProbDist.snd]

lemma trivial_prefix [Nonempty X] (U : ∀ j, DMC X (C j)) (E : DMC X Z) :
    ∃ p, blockScore U E p = 0 := by
  let p : Prefix X := ⟨1,by decide,Unit,ProbDist.uniform⟩
  refine ⟨p,?_⟩
  have hz (Y : Type) [Fintype Y] (F : DMC X Y) : blockInfo F p = 0 := unit_zero _
  simp [blockScore,hz]

lemma lower_block (ck : CK) (P : ProbDist M) (T : ∀ j, DMC M (Fin n → A j)) (hn : 0 < n)
    (R ε : ℝ) (hr : ∀ j, n * (R - ε) ≤ rate P (T j) ((W j).power n))
    (he : ∀ j, rate P (T j) ((proj q V j).power n) ≤ n * ε) :
    R - ε - K * ε ≤ capacity (bob W) (eve q V) := by
  let p : Prefix (∀ j, A j) := ⟨n,hn,M,(encode T).joint P⟩
  have hb : BddAbove (Set.range (blockScore (bob W) (eve q V))) := by
    refine ⟨single (W 0) (proj q V 0),?_⟩
    rintro _ ⟨r,rfl⟩; exact upper W q V ck r 0
  refine le_trans ?_ (le_csSup hb (Set.mem_range_self p))
  have hl : n * (R - ε) ≤ Finset.univ.inf' Finset.univ_nonempty
      (fun j => blockInfo (bob W j) p) := by
    apply Finset.le_inf'
    intro j _
    change _ ≤ mutualInfo (transmitted _ ((encode T).joint P))
    rw [transmit_joint,bob,pass_receiver]
    exact hr j
  have hu : blockInfo (eve q V) p ≤ K * (n * ε) := by
    change mutualInfo (transmitted _ ((encode T).joint P)) ≤ _
    rw [transmit_joint]
    refine le_trans (eve_leakage P T q V) ?_
    simpa [rate] using (Finset.sum_le_sum (s := Finset.univ) fun j _ => he j)
  apply (le_div_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).mpr
  exact le_trans (by ring_nf; exact le_rfl) (sub_le_sub hl hu)

theorem parallel_capacity (ck : CK) (code : Coding) :
    capacity (bob W) (eve q V) = Finset.univ.inf' Finset.univ_nonempty
      (fun j => single (W j) (proj q V j)) := by
  let c := Finset.univ.inf' Finset.univ_nonempty (fun j => single (W j) (proj q V j))
  obtain ⟨p,hp⟩ := trivial_prefix (bob W) (eve q V)
  have hu : ∀ r, blockScore (bob W) (eve q V) r ≤ c := fun r =>
    Finset.le_inf' _ _ fun j _ => upper W q V ck r j
  have hb : BddAbove (Set.range (blockScore (bob W) (eve q V))) := by
    refine ⟨c,?_⟩; rintro _ ⟨r,rfl⟩; exact hu r
  have h0 : 0 ≤ capacity (bob W) (eve q V) := hp ▸ le_csSup hb (Set.mem_range_self p)
  apply le_antisymm
  · apply csSup_le ⟨_,Set.mem_range_self p⟩
    rintro _ ⟨r,rfl⟩; exact hu r
  change c ≤ _
  by_contra! h
  obtain ⟨R,hR,hc⟩ := exists_between h
  let ε := (R - capacity (bob W) (eve q V)) / (K + 2 : ℝ)
  have he : 0 < ε := div_pos (sub_pos.mpr hR) (by positivity)
  have ha (j : Fin K) := code (W j) (proj q V j) R (h0.trans hR.le)
    (hc.trans_le (Finset.inf'_le _ (Finset.mem_univ j))) ε he
  choose N hN using ha
  let m := Finset.univ.sup N + 1
  have hm : ∀ j, m ≥ N j := fun j =>
    Nat.le_succ_of_le (Finset.le_sup (f := N) (Finset.mem_univ j))
  choose T hT hE using fun j => hN j m (hm j)
  have hl := lower_block W q V ck _ T (Nat.succ_pos _) R ε hT hE
  have hi : ε * (K + 2 : ℝ) = R - capacity (bob W) (eve q V) :=
    div_mul_cancel₀ _ (by positivity)
  nlinarith


lemma post_block [Nonempty X] (E : DMC X Y) (f : Y → Z) (p : Prefix X) :
    blockInfo (dmcComp E (det f)) p ≤ blockInfo E p := by
  unfold blockInfo
  conv => lhs; arg 1; arg 2; rw [← disintegrate p.law]
  conv => rhs; arg 1; arg 2; rw [← disintegrate p.law]
  rw [transmit_joint,transmit_joint,dmcComp_power,det_power,← assoc]
  exact det_info _ _ _

theorem capacity_relabel [Nonempty X] (U : ∀ j, DMC X (C j)) (E : DMC X Y)
    (F : DMC X Z) (f : Y → Z) (g : Z → Y)
    (hf : dmcComp E (det f) = F) (hg : dmcComp F (det g) = E) :
    capacity U E = capacity U F := by
  have h (p : Prefix X) : blockInfo E p = blockInfo F p := by
    have hl := post_block F g p
    have hu := post_block E f p
    rw [hg] at hl; rw [hf] at hu
    exact le_antisymm hl hu
  have he : blockScore U E = blockScore U F := by
    funext p; rw [blockScore,blockScore,h]
  rw [capacity,capacity,he]

open Lean in
run_cmd do
  for n in #[``eve_leakage, ``project_eve, ``upper, ``unit_zero, ``trivial_prefix, ``lower_block, ``parallel_capacity, ``post_block, ``capacity_relabel] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Parallel
end
