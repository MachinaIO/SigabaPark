import Definitions.Def_Foundations_SigmaOrRawCall

set_option maxHeartbeats 60000
namespace Foundations.SigmaOrRawOpening
open SigabaNeo Cslib IDHostCircuit ShamirRoot SigmaActiveFiveGame SigmaOrRawFields
noncomputable def prepare (i : SigmaOrRawIndex.Args) (M : SigabaNeo.Machine) :=
  SigmaOrRawCall.invoke (SigmaOrRawIndex.first i) M
noncomputable def machine (i : SigmaOrRawIndex.Args) (M : SigabaNeo.Machine) :=
  let a := prepare i M
  let f := fields.gate a.bound
  (seq a (seq f (SigmaOrRawOpen.stage f.bound i.T))).M
theorem run (i : SigmaOrRawIndex.Args) (M : SigabaNeo.Machine) (b : Bool) (s : Bank) (q : W)
    (cap : (encodeTuple [b::pack s,q]).length ≤ i.N) (bounded : s.length ≤ i.T)
    (D : PMF (W × W)) (commit : M.run i.rq=D.map (fun z => encodeTuple [z.1,z.2])) :
    (machine i M).run (encodeTuple [b::pack s,q])=
      D.map (fun z => SigmaOrRawOpen.reply i.T b s z.1 z.2) := by
  let req := encodeTuple [b::pack s,q]
  let idx := unary s.length
  let arg := encodeTuple [i.rq,encodeTuple [idx,b::pack s]]
  let pre := SigmaOrRawIndex.first i
  let stage := prepare i M
  let f := fields.gate stage.bound
  have bef := SigmaOrRawIndex.law i b s q cap
  rw [Nat.min_eq_right bounded] at bef
  change pre.M.run req=PMF.pure arg at bef
  let msg := fun z : W × W => encodeTuple [encodeTuple [z.1,z.2],encodeTuple [idx,b::pack s]]
  let mid := fun z : W × W => encodeTuple [idx,b::pack s,z.1,z.2]
  have hp : stage.M.run req=D.map msg :=
    SigmaOrRawCall.pre pre M req i.rq (encodeTuple [idx,b::pack s]) D (fun z => encodeTuple [z.1,z.2]) bef commit
  exact SigmaOrRawCall.post stage f (SigmaOrRawOpen.stage f.bound i.T) req D msg mid
    (fun z => SigmaOrRawOpen.reply i.T b s z.1 z.2) hp
    (fun z bound => flatten stage.bound idx (b::pack s) z.1 z.2 bound)
    (fun z bound => SigmaOrRawOpen.law f.bound i.T b s z.1 z.2 bound)
end Foundations.SigmaOrRawOpening
