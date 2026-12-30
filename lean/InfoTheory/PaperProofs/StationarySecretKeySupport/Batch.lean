import InfoTheory.PaperProofs.StationarySecretKeySupport.Hardware

open InfoTheory InfoTheory.Bridge
noncomputable section
namespace InfoTheory.PaperProofs.StationarySecretKey

/-! Construct the periodic implementation for every finite protocol. -/
variable {J : Source} {n b : ℕ} (B : Block J n) (hn : 0 < n)

theorem law_batch (i : Phase B b) :
    ((snapshots B b).prod (machine (hardware B hn b)).fresh).map
      (slice (advance (machine (hardware B hn b)) ∘ seedDraw (fillBatch B hn)) i) =
      (snapshots B b).map (slice (fillBatch B hn) (finRotate _ i)) := by
  let f := fun d : Deck B b => fillPoint B hn (finRotate _ i,d)
  let h := fun r : Deck B b × Input B => freshDeck B i.val r.1 r.2
  let g := fun r : Snapshot B b × Input B => (trim B r.1,r.2)
  have t : slice (advance (machine (hardware B hn b)) ∘ seedDraw (fillBatch B hn)) i =
      (f ∘ h) ∘ g := by
    funext r
    exact advance_ok B hn (i,trim B r.1) r.2
  rw [t]
  change ((snapshots B b).prod (innovation B)).map ((f ∘ h) ∘ g) =
    (snapshots B b).map (f ∘ trim B)
  rw [← map_comp_eq,← map_comp_eq,← map_comp_eq]
  unfold g h
  rw [push_fresh,trim_law,replace_law]

theorem eve_move (i : Phase B b) (w : Snapshot B b) (u : Input B) :
    newE (machine (hardware B hn b)) (fillBatch B hn (i,w),u) =
      wireTag B (movePoint B (i,trim B w) u) :=
  congrArg Prod.snd (advance_ok B hn (i,trim B w) u)

theorem batch_recover (i : Phase B b) (hi : i ≠ Fin.last _) :
    Knows (slice (newE (machine (hardware B hn b)) ∘ seedDraw (fillBatch B hn)) i)
      (slice ((publicView (machine (hardware B hn b)) ⊙ startE) ∘ seedDraw (fillBatch B hn)) i) := by
  rintro ⟨w,u⟩ ⟨v,z⟩ e
  change newE _ (fillBatch B hn (i,w),u) = newE _ (fillBatch B hn (i,v),z) at e
  erw [eve_move B hn,eve_move B hn,wire_tag] at e
  have t := e.2
  simp only [movePoint,rotate_step B i hi] at t
  obtain ⟨g,d,f⟩ := (wire_step B _ _ _ _ _ (before_last B i hi)).mp t
  change ((u.1.2,packet (hardware B hn b) (fillPoint B hn (i,trim B w)).1),
      wireTag B (i,trim B w)) =
    ((z.1.2,packet (hardware B hn b) (fillPoint B hn (i,trim B v)).1),wireTag B (i,trim B v))
  rw [packet_ok,packet_ok]
  exact Prod.ext (Prod.ext d ((box_eq B _ _ _).mpr f)) ((wire_tag B _ _).mpr ⟨rfl,g⟩)

def batchCycle (b : ℕ) : Cycle (machine (hardware B hn b)) (Phase B b) (Snapshot B b) where
  p := snapshots B b
  fill := fillBatch B hn
  shift := finRotate _
  last := Fin.last _
  init := rfl
  step := law_batch B hn
  before := fun x y h => ((wire_tag B (embed B x) (embed B y)).mp h).1
  after := by
    rintro ⟨i,w,u⟩ ⟨j,v,z⟩ e
    change newE (machine (hardware B hn b)) (fillBatch B hn (i,w),u) =
      newE (machine (hardware B hn b)) (fillBatch B hn (j,v),z) at e
    erw [eve_move B hn,eve_move B hn,wire_tag] at e
    exact (finRotate _).injective e.1
  recover := batch_recover B hn
  reset := by
    rintro ⟨w,u⟩ ⟨v,z⟩
    let i : Phase B b := Fin.last _
    have e := congrArg Prod.fst (advance_ok B hn (i,trim B w) u)
    have g := congrArg Prod.fst (advance_ok B hn (i,trim B v) z)
    refine e.trans (Eq.trans ?_ g.symm)
    funext a
    apply (local_tag B hn a _ _).mpr
    refine ⟨rfl,?_⟩
    simp only [movePoint,i,rotate_last,Fin.val_zero]
    exact local_empty B hn _ _ _
  quiet := by
    intro i hi w v
    rw [fillBatch,fillBatch,emit_ok,emit_ok]
    simp [rawOutput,embed,hi]

theorem batch_emission :
    emitted (batchCycle B hn b) = liftPast (copies b (estimate B J.ref)) := by
  funext w a
  let i : Phase B b := Fin.last _
  change (machine (hardware B hn b)).emit (fillPoint B hn (i,trim B w)).1 a = _
  rw [emit_ok]
  simp only [rawOutput,i,↓reduceIte,outs,trim,estimate_same]
  rfl

theorem batch_safe :
    Knows (liftPast (liftPast (copies b (eve B)) ⊙ Prod.snd) ⊙ Prod.snd)
      (oldView (batchCycle B hn b)) := by
  rintro ⟨w,u⟩ ⟨v,z⟩ e
  simp only [pair,liftPast,Function.comp_apply,Prod.mk.injEq] at e
  obtain ⟨⟨g,d⟩,rfl⟩ := e
  let i : Phase B b := Fin.last _
  change ((u.1.2,packet (hardware B hn b) (fillPoint B hn (i,trim B w)).1),
      wireTag B (i,trim B w)) =
    ((u.1.2,packet (hardware B hn b) (fillPoint B hn (i,trim B v)).1),wireTag B (i,trim B v))
  rw [packet_ok,packet_ok]
  refine Prod.ext (Prod.ext rfl ((box_eq B _ _ _).mpr ?_))
    ((wire_tag B _ _).mpr ⟨rfl,wire_safe B w v g d⟩)
  apply talk_agree
  intro t h
  simp [i] at h
  omega

theorem implement_batch (J : Source) : BatchImplementation J := by
  intro n hn B b _
  refine ⟨hardware B hn b,batchCycle B hn b,rfl,batch_emission B hn,batch_safe B hn,?_⟩
  intro i _
  constructor
  · intro x y e
    exact ((local_tag B hn i (embed B x) (embed B y)).mp e).1
  · intro w v e
    let t : Phase B b := Fin.last _
    have h := ((local_tag B hn i (t,trim B w) (t,trim B v)).mp e).2
    have d := local_reads B hn i h
    funext a
    have t' := congrFun d a
    simp only [outs,trim,estimate_same] at t'
    exact t'

run_cmd do
  for result in #[``law_batch,
      ``eve_move,
      ``batch_recover,
      ``batch_emission,
      ``batch_safe,
      ``implement_batch] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.StationarySecretKey
