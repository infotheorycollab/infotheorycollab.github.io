import InfoTheory.PaperProofs.StationarySecretKeySupport.Inputs

open InfoTheory InfoTheory.Bridge
noncomputable section
namespace InfoTheory.PaperProofs.StationarySecretKey


/-! A single size N suffices for all auxiliary alphabets of a given choice.
Embed every alphabet, extend the maps off the image, and check both the
one-step balance equation and each conditional entropy under the embedding. -/

variable {X Y U V Ω Ω' : Type} {N : ℕ}

structure Pad (X : Type) (N : ℕ) where
  enc : X → Fin N
  dec : Fin N → X
  undo : ∀ x, dec (enc x) = x

def padOf [Fintype X] [Nonempty X] (h : Fintype.card X ≤ N) : Pad X N := by
  let f := Fin.castLE h ∘ Fintype.equivFin X
  have a : Function.Injective f := (Fin.castLE_injective h).comp (Fintype.equivFin X).injective
  exact ⟨f,Function.invFun f,Function.leftInverse_invFun a⟩

theorem Pad.inj (s : Pad X N) : Function.Injective s.enc :=
  Function.LeftInverse.injective s.undo

variable {J : Source} {T : Type} (D : Scheme J T)
structure Pads (D : Scheme J T) (N : ℕ) where
  s : Pad (Fin D.s) N
  e : Pad (Fin D.e) N
  r : Pad (Fin D.r) N
  f : Pad (Fin D.f) N
  t : Pad T N

theorem pads_exist [Fintype T] : ∃ N > 0, Nonempty (Pads D N) := by
  obtain ⟨v⟩ := pd_inhabited D.init
  have : Nonempty (Fin D.s) := ⟨v.1 J.ref⟩
  have : Nonempty (Fin D.e) := ⟨v.2⟩
  have : Nonempty (Fin D.r) := pd_inhabited (D.coins J.ref)
  have : Nonempty (Fin D.f) := ⟨D.send J.ref (v.1 J.ref)⟩
  have : Nonempty T := ⟨D.readout (v.1 J.ref)⟩
  let n := D.s+D.e+D.r+D.f+Fintype.card T+1
  refine ⟨n,by unfold n; omega,⟨⟨padOf ?_,padOf ?_,padOf ?_,padOf ?_,padOf ?_⟩⟩⟩ <;>
    simp only [n,Fintype.card_fin] <;> omega

variable (P : Pads D N)

def liftInit (x : Initial D) : Vec J N × Fin N := (P.s.enc ∘ x.1, P.e.enc x.2)
def liftCoins (x : Vec J D.r) : Vec J N := P.r.enc ∘ x
def liftDraw (w : Initial D × (Letter J × Vec J D.r)) :=
  (liftInit D P w.1, w.2.1, liftCoins D P w.2.2)

def padded : Scheme J (Fin N) where
  s := N
  e := N
  r := N
  f := N
  init := D.init.map (liftInit D P)
  coins i := (D.coins i).map P.r.enc
  send i x := P.f.enc (D.send i (P.s.dec x))
  readout x := P.t.enc (D.readout (P.s.dec x))
  next i x a c f := P.s.enc (D.next i (P.s.dec x) a (P.r.dec c) (P.f.dec ∘ f))
  retain e z f := P.e.enc (D.retain (P.e.dec e) z (P.f.dec ∘ f))

theorem lift_law : (law (machine D)).map (liftDraw D P) = law (machine (padded D P)) := by
  have u : Function.Injective (liftInit D P) := by
    intro a b h
    simp only [liftInit,Prod.mk.injEq,funext_iff,Function.comp_apply,P.s.inj.eq_iff,
      P.e.inj.eq_iff] at h
    exact Prod.ext (funext h.1) h.2
  have g : Function.Injective (liftDraw D P) := by
    intro a b h
    simp only [liftDraw,Prod.mk.injEq,u.eq_iff,liftCoins,funext_iff,
      Function.comp_apply,P.r.inj.eq_iff] at h
    exact Prod.ext h.1 (Prod.ext h.2.1 (funext h.2.2))
  apply injection_law _ _ _ g
  intro w
  change (D.init.map (liftInit D P)).pmf (liftInit D P w.1) *
    (J.P.pmf w.2.1 * ∏ i, ((D.coins i).map P.r.enc).pmf (P.r.enc (w.2.2 i))) = _
  simp only [map_inj_mass _ _ u,map_inj_mass _ _ P.r.inj]
  rfl

theorem packets_lift (x : Vec J D.s) :
    packet (padded D P) (P.s.enc ∘ x) = P.f.enc ∘ packet D x := by
  funext i
  simp [packet,padded,P.s.undo]

theorem states_lift (w : Initial D × (Letter J × Vec J D.r)) :
    newS (machine (padded D P)) (liftDraw D P w) = P.s.enc ∘ newS (machine D) w := by
  funext i
  simp only [newS,machine,liftDraw,liftInit,liftCoins,packets_lift]
  have g : P.f.dec ∘ (P.f.enc ∘ packet D w.1.1) = packet D w.1.1 := by
    funext j
    exact P.f.undo _
  simp [padded,P.s.undo,P.r.undo,g]

theorem remember_lift (w : Initial D × (Letter J × Vec J D.r)) :
    newE (machine (padded D P)) (liftDraw D P w) = P.e.enc (newE (machine D) w) := by
  change P.e.enc (D.retain (P.e.dec (P.e.enc w.1.2)) w.2.1.2
    (P.f.dec ∘ packet (padded D P) (P.s.enc ∘ w.1.1))) =
    P.e.enc (D.retain w.1.2 w.2.1.2 (packet D w.1.1))
  rw [packets_lift]
  have g : P.f.dec ∘ (P.f.enc ∘ packet D w.1.1) = packet D w.1.1 := by
    funext j
    exact P.f.undo _
  rw [P.e.undo,g]

theorem stationary_pad (h : Stationary (machine D)) : Stationary (machine (padded D P)) := by
  have g : (newS (machine (padded D P)) ⊙ newE (machine (padded D P))) ∘ liftDraw D P =
      liftInit D P ∘ (newS (machine D) ⊙ newE (machine D)) := by
    funext w
    exact Prod.ext (states_lift D P w) (remember_lift D P w)
  unfold Stationary at *
  erw [← lift_law,map_comp_eq,g,← map_comp_eq,h]
  rfl


theorem HC_recode [Fintype Ω] [Fintype Ω'] [Fintype X] [Fintype Y] [Fintype U] [Fintype V]
    {p : ProbDist Ω} {q : ProbDist Ω'} {a : Ω → X} {b : Ω → Y} {x : Ω' → U} {y : Ω' → V}
    {f : Ω → Ω'} (h : p.map f = q)
    (e : ∀ i j, x (f i) = x (f j) ↔ a i = a j)
    (g : ∀ i j, y (f i) = y (f j) ↔ b i = b j) :
    HC q x y = HC p a b := by
  rw [← h,← HC_transport]
  unfold HC
  congr 1
  · apply H_eq
    intro i j
    simp only [pair,Prod.mk.injEq,Function.comp_apply,e,g]
  · exact H_eq _ g

theorem emitted_lift (w : Initial D × (Letter J × Vec J D.r)) :
    symbol (machine (padded D P)) (liftDraw D P w) = P.t.enc (symbol (machine D) w) := by
  change P.t.enc (D.readout (P.s.dec (P.s.enc (w.1.1 J.ref)))) =
    P.t.enc (D.readout (w.1.1 J.ref))
  rw [P.s.undo]

theorem observed_lift (w : Initial D × (Letter J × Vec J D.r)) :
    publicView (machine (padded D P)) (liftDraw D P w) =
      (w.2.1.2, P.f.enc ∘ packet D w.1.1) := by
  exact Prod.ext rfl (packets_lift D P _)

theorem pad_init : D.init.map (liftInit D P) = (machine (padded D P)).init := rfl

theorem gain_pad [Fintype T] : gain (machine (padded D P)) = gain (machine D) := by
  unfold gain initialCost
  congr 1
  · apply HC_recode (lift_law D P)
    · intro i j
      unfold pair
      erw [states_lift D P i,states_lift D P j,emitted_lift D P i,emitted_lift D P j]
      change (P.s.enc ∘ newS (machine D) i,P.t.enc (symbol (machine D) i)) =
        (P.s.enc ∘ newS (machine D) j,P.t.enc (symbol (machine D) j)) ↔
        (newS (machine D) i,symbol (machine D) i) =
        (newS (machine D) j,symbol (machine D) j)
      simp only [Prod.mk.injEq,P.t.inj.eq_iff,funext_iff,Function.comp_apply,P.s.inj.eq_iff]
    · intro i j
      unfold pair
      erw [observed_lift D P i,observed_lift D P j]
      change ((i.2.1.2,P.f.enc ∘ packet D i.1.1),P.e.enc i.1.2) =
        ((j.2.1.2,P.f.enc ∘ packet D j.1.1),P.e.enc j.1.2) ↔
        ((i.2.1.2,packet D i.1.1),i.1.2) = ((j.2.1.2,packet D j.1.1),j.1.2)
      simp only [Prod.mk.injEq,P.e.inj.eq_iff,funext_iff,Function.comp_apply,P.f.inj.eq_iff]
  · apply HC_recode (pad_init D P)
    · intro i j
      change P.s.enc ∘ i.1 = P.s.enc ∘ j.1 ↔ i.1 = j.1
      simp only [funext_iff,Function.comp_apply,P.s.inj.eq_iff]
    · exact fun _ _ => P.e.inj.eq_iff

theorem value_pad [Fintype T] (i : Fin J.m) :
    valueAt (padded D P) i = valueAt D i := by
  rw [valueAt,valueAt,gain_pad]
  congr 1
  apply HC_recode (pad_init D P)
  · intro a b
    change P.t.enc (D.readout (P.s.dec (P.s.enc (a.1 J.ref)))) =
      P.t.enc (D.readout (P.s.dec (P.s.enc (b.1 J.ref)))) ↔
      D.readout (a.1 J.ref) = D.readout (b.1 J.ref)
    rw [P.s.undo,P.s.undo,P.t.inj.eq_iff]
  · exact fun _ _ => P.s.inj.eq_iff

run_cmd do
  for result in #[``Pad.inj,
      ``pads_exist,
      ``lift_law,
      ``packets_lift,
      ``states_lift,
      ``remember_lift,
      ``stationary_pad,
      ``HC_recode,
      ``emitted_lift,
      ``observed_lift,
      ``pad_init,
      ``gain_pad,
      ``value_pad] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.StationarySecretKey
