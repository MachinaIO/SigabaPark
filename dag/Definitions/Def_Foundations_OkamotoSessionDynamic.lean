import Definitions.Def_Foundations_SigmaOrRawOpening
namespace Foundations.OkamotoSessionDynamic
open SigabaNeo Cslib IDHostCircuit ShamirRoot SigmaActiveFiveGame
open SigmaOrRawIndex (Args domain rest state bank index)
noncomputable def supplied := (root domain).atField 1
noncomputable def first (i : Args) := IDHostPacket.pair i.N (supplied.gate i) (rest i)
theorem law (i : Args) (b : Bool) (s : SigmaActiveFiveGame.Bank) (q : W)
    (fit : (encodeTuple [b::SigmaActiveFiveGame.pack s,q]).length ≤ i.N) :
    (first i).M.run (encodeTuple [b::SigmaActiveFiveGame.pack s,q])=
      PMF.pure (encodeTuple [q,encodeTuple [unary (min i.T s.length),b::SigmaActiveFiveGame.pack s]]) := by
  let raw := encodeTuple [b::SigmaActiveFiveGame.pack s,q]
  let x : domain.D i := ⟨raw,fit⟩
  have es : state.value i x=b::SigmaActiveFiveGame.pack s := by
    rw [state,value_at];exact nth_tuple .. |>.trans (by rfl)
  have eb : bank.value i x=SigmaActiveFiveGame.pack s := congrArg List.tail es
  have hbank := bank.fits i x
  rw [eb] at hbank
  have bk : (bank.gate i).M.run raw=PMF.pure (pack s) := (bank.run i x).trans (congrArg PMF.pure eb)
  have ei : (index i).M.run raw=PMF.pure (unary (min i.T s.length)) := by
    refine (followed (bank.gate i) (SigmaOrRawCount.stage (bank.gate i).bound i.T) raw _ bk).trans ?_
    simpa [pack] using SigmaOrRawCount.law (bank.gate i).bound i.T (s.map tag) hbank
  have rq : (supplied.gate i).M.run raw=PMF.pure q := (supplied.run i x).trans (congrArg PMF.pure (by rw [supplied,value_at];exact (nth_tuple ..).trans (by rfl)))
  have st : (state.gate i).M.run raw=PMF.pure (b::pack s) := (state.run i x).trans (congrArg PMF.pure es)
  have rr := IDHostPacket.pair_run i.N (index i) (state.gate i) raw fit
  rw [ei,PMF.pure_bind,st,PMF.pure_map] at rr
  have ff := IDHostPacket.pair_run i.N (supplied.gate i) (rest i) raw fit
  change (rest i).M.run raw=_ at rr
  rw [rq,PMF.pure_bind,rr,PMF.pure_map] at ff
  exact ff
open SigmaOrRawFields (fields flatten)
noncomputable def prepare (i : SigmaOrRawIndex.Args) (M : SigabaNeo.Machine) :=
  SigmaOrRawCall.invoke (first i) M
noncomputable def machine (i : SigmaOrRawIndex.Args) (M : SigabaNeo.Machine) :=
  let a := prepare i M
  let f := fields.gate a.bound
  (seq a (seq f (SigmaOrRawOpen.stage f.bound i.T))).M
theorem run (i : SigmaOrRawIndex.Args) (M : SigabaNeo.Machine) (b : Bool) (s : Bank) (q : W)
    (cap : (encodeTuple [b::pack s,q]).length ≤ i.N) (bounded : s.length ≤ i.T)
    (D : PMF (W × W)) (commit : M.run q=D.map (fun z => encodeTuple [z.1,z.2])) :
    (machine i M).run (encodeTuple [b::pack s,q])=
      D.map (fun z => SigmaOrRawOpen.reply i.T b s z.1 z.2) := by
  let req := encodeTuple [b::pack s,q]
  let idx := unary s.length
  let arg := encodeTuple [q,encodeTuple [idx,b::pack s]]
  let pre := first i
  let stage := prepare i M
  let f := fields.gate stage.bound
  have bef := law i b s q cap
  rw [Nat.min_eq_right bounded] at bef
  change pre.M.run req=PMF.pure arg at bef
  let msg := fun z : W × W => encodeTuple [encodeTuple [z.1,z.2],encodeTuple [idx,b::pack s]]
  let mid := fun z : W × W => encodeTuple [idx,b::pack s,z.1,z.2]
  have hp : stage.M.run req=D.map msg :=
    SigmaOrRawCall.pre pre M req q (encodeTuple [idx,b::pack s]) D (fun z => encodeTuple [z.1,z.2]) bef commit
  exact SigmaOrRawCall.post stage f (SigmaOrRawOpen.stage f.bound i.T) req D msg mid
    (fun z => SigmaOrRawOpen.reply i.T b s z.1 z.2) hp
    (fun z bound => flatten stage.bound idx (b::pack s) z.1 z.2 bound)
    (fun z bound => SigmaOrRawOpen.law f.bound i.T b s z.1 z.2 bound)
end Foundations.OkamotoSessionDynamic
