import Definitions.Def_Foundations_ROMSignature
import Definitions.Def_Foundations_ROMKDFSingle

/-! # Guessing the FDH forgery coordinate in the shared ROM

Boneh–Shoup Theorem 13.3, (13.3). Retain the chronological public query history
at the moment of the forgery, before the challenger calls verification. Its first
occurrence names the programmed query for a previously hashed message. Index
`log.length` represents the additional verification query for a new message.
For a Q-query budget, the exact guessing factor is Q+1. -/

namespace Foundations.FDHROMSlot
open SigabaNeo ROM
open scoped ENNReal

noncomputable def experiment (h : ROM.Params) (p : Signature.Params)
    (i : ROMSignature.Implementation) (A : Machine 2) : PMF (Signature.Outcome × List Word) :=
  (ROMSignature.keyGen h p i empty).bind fun keys => do
    let r ← runAdversary h A (ops := 1) (σ := Table) (fun q s =>
      if Signature.IsMsg p q.2 then
        (ROMSignature.sign h p i keys.1.2 q.2 s.2).map fun t => (t.1,s.1 ++ [(q.2,t.1)],t.2)
      else PMF.pure ([],s)) (encodeTuple [Signature.paramsWord p,keys.1.1]) ([],keys.2)
    let log := r.2.2.publicLog.reverse
    match decodeArgs 2 r.1 with
    | some [m,sg] => return ((some (m,sg),r.2.1,(← ROMSignature.verify h p i keys.1.1 m sg r.2.2).1),log)
    | _ => return ((none,r.2.1,[]),log)

theorem marginal (h : ROM.Params) (p : Signature.Params) (i : ROMSignature.Implementation)
    (A : Machine 2) :
    (experiment h p i A).map Prod.fst = ROMSignature.forgeExp h p i none A := by
  unfold experiment ROMSignature.forgeExp
  simp only [Option.all_none,and_true,PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext keys
  change PMF.map _ (PMF.bind _ _) = PMF.bind _ _
  rw [PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext r
  split <;> simp_all [PMF.map_bind]

def slot (r : Signature.Outcome × List Word) : ℕ :=
  match r.1.1 with
  | some (m,_) => r.2.idxOf m
  | none => r.2.length

theorem slot_le (r : Signature.Outcome × List Word) : slot r ≤ r.2.length := by
  unfold slot
  split <;> simp [List.idxOf_le_length]

end Foundations.FDHROMSlot
