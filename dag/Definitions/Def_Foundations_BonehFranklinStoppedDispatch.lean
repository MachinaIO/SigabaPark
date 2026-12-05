import Definitions.Def_Foundations_BonehFranklinWirePorts

/-! All three stopped ports communicate through an encoded private table.
The controller reads the answer, reserved marker and new table from each
machine's output. No scalar mask is reconstructed by the controller. -/
namespace Foundations.BonehFranklin.StoppedDispatch
open SigabaNeo Cslib IndexedSimulator
open ROM (Word)
open scoped ENNReal
structure Registers where
  native : IBE.GameState
  table : Word
  stopped : Bool
  schemeLog : List Word
  publicLog : List Word
def pack (P : CP) (s : IndexedSimulator.State P) : Registers :=
  ⟨s.native,IndexedCacheTape.wire P s.cache,s.stopped,s.schemeLog,s.publicLog⟩
noncomputable def unpack (w : Word) : Word × Bool × Word :=
  let fields := decodeTuple 3 w
  (fields.getD 0 [],fields.getD 1 []=[true],fields.getD 2 [])
private theorem unpack_out (v : Word) (b : Bool) (tab : Word) : unpack (encodeTuple [v,[b],tab])=(v,b,tab) := by
  rw [unpack,show decodeTuple 3 (encodeTuple [v,[b],tab])=[v,[b],tab] from decodeTuple_encodeTuple [v,[b],tab]]
  cases b <;> rfl

noncomputable def hashEnd (s : Registers) (q w : Word) : Word × Registers :=
  let (v,_,tab) := unpack w
  (v,{s with table:=tab,publicLog:=q::s.publicLog})
noncomputable def keyEnd (s : Registers) (q w : Word) : Word × Registers :=
  let (v,mark,tab) := unpack w
  (v,{s with table:=tab,stopped:=mark,schemeLog:=q::s.schemeLog,native:=if mark then s.native else {s.native with keyed:=s.native.keyed++[q]}})
noncomputable def encEnd (s : Registers) (chosen i j w : Word) : Word × Registers :=
  let (v,mark,tab) := unpack w
  (v,{s with table:=tab,stopped:=!mark,schemeLog:=chosen::s.schemeLog,native:=if mark then {s.native with challenged:=true,targets:=[i,j]} else s.native})
noncomputable def ports (P : CP) (p : IBE.Params) (C : Components) (d : Ticket) (idx t : ℕ)
    (b : Bool) (q : Fin 3 × Word) (s : Registers) : PMF (Word × Registers) :=
  if s.stopped then PMF.pure ([],s)
  else if q.1=2 then
    if IBE.IsId p q.2 then (WirePorts.lookup P d idx t true q.2 s.table).map (hashEnd s q.2)
    else PMF.pure ([],{s with publicLog:=q.2::s.publicLog})
  else if q.1=0 then
    if IBE.IsId p q.2 ∧ q.2∉s.native.targets then (WirePorts.lookup P d idx t false q.2 s.table).map (keyEnd s q.2)
    else PMF.pure ([],s)
  else match IBE.parsePrivate q.2 with
    | some (i,m,j,n) =>
      if s.native.challenged=false ∧ IBE.IsId p i ∧ IBE.IsId p j ∧ IBE.IsMsg p m ∧ IBE.IsMsg p n ∧
          m.length=n.length ∧ i∉s.native.keyed ∧ j∉s.native.keyed then
        let chosen := if b then j else i
        (WirePorts.challenge P C d idx t chosen s.table (if b then n else m)).map (encEnd s chosen i j)
      else PMF.pure ([],s)
    | none => PMF.pure ([],s)

theorem local_law (P : CP) (p : IBE.Params) (C : Components) (a β ρ z : Fin P.val.q)
    (idx t : ℕ) (b : Bool) (q : Fin 3 × Word) (s : IndexedSimulator.State P) :
    let d := ticket P a β ρ z
    (BoundedPorts.ports P p d (extraction P d) (body d C) (BoundedPorts.draw P idx t) b q s).map (Prod.map id (pack P))=
      ports P p C d idx t b q (pack P s) := by
  dsimp only
  by_cases stopped : s.stopped=true
  · simp [ports,BoundedPorts.ports,pack,stopped]
  have live : s.stopped=false := Bool.eq_false_iff.mpr stopped
  simp only [ports,BoundedPorts.ports,pack,live,Bool.false_eq_true,ite_false]
  by_cases pub : q.1=2
  · simp only [pub,ite_true]
    by_cases legal : IBE.IsId p q.2
    · simp only [ite_eq_left legal,BoundedPorts.draw,WirePorts.lookup_run,PMF.map_comp]
      congr 1;funext v
      simp [Function.comp_def,hashEnd,WirePorts.rendered,unpack_out,pack,record,live,NativeLookup.result]
    · simp [legal,record,pack,live]
  simp only [pub,ite_false]
  by_cases key : q.1=0
  · simp only [key,ite_true]
    by_cases legal : IBE.IsId p q.2 ∧ q.2∉s.native.targets
    · simp only [ite_eq_left legal,BoundedPorts.draw,WirePorts.lookup_run,PMF.map_comp]
      congr 1;funext v
      cases h : (IndexedCacheTape.update P idx q.2 s.cache v).1 <;>
        simp [Function.comp_def,WirePorts.rendered,keyEnd,record,pack,unpack_out,h,
          IndexedCacheTape.entry,NativeLookup.result,live]
    · simp [legal,pack,live]
  simp only [key,ite_false]
  cases parse : IBE.parsePrivate q.2 with
  | none => simp [pack,live]
  | some data =>
    rcases data with ⟨i,m,j,n⟩
    by_cases valid : s.native.challenged=false ∧ IBE.IsId p i ∧ IBE.IsId p j ∧ IBE.IsMsg p m ∧ IBE.IsMsg p n ∧
          m.length=n.length ∧ i∉s.native.keyed ∧ j∉s.native.keyed
    · simp only [ite_eq_left valid,BoundedPorts.draw,WirePorts.challenge_run,PMF.bind_map,PMF.map_bind]
      congr 1;funext v
      cases h : (IndexedCacheTape.update P idx (if b then j else i) s.cache v).1 <;>
        simp [h,pack,record,ChallengePort.out,PMF.map_comp,encEnd,unpack_out,live,Function.comp_def]
    · simp [valid,pack,live]

theorem adaptive (P : CP) (p : IBE.Params) (C : Components) (a β ρ z : Fin P.val.q)
    (idx t : ℕ) (b : Bool) (A : Machine 3) :
    let d := ticket P a β ρ z
    BLSOnlineLoss.Dominates ((BLSBoundedReduction.keep t)^A.time)
      ((experiment P p C d idx b A).map (Prod.map id (pack P)))
      (A.runWith (ports P p C d idx t b) (encodeTuple [IBE.paramsWord p,d.masterTwist]) (pack P {})) := by
  let d := ticket P a β ρ z
  have h := BLSOnlineLoss.map (BoundedPorts.adaptive P p C d A idx t b) (Prod.map id (pack P))
  have eq := ProbOracleComp.runWith_map_state _ _ (pack P) (local_law P p C a β ρ z idx t b)
    (A.machine.runOracle A.time (encodeTuple [IBE.paramsWord p,d.masterTwist])) {}
  dsimp only
  change BLSOnlineLoss.Dominates _ _ (ProbOracleComp.runWith _ _ _)
  rw [←eq]
  exact h
end Foundations.BonehFranklin.StoppedDispatch
