import Definitions.Def_Foundations_ROM
import Definitions.Def_Foundations_Signcryption

/-! # Shared random-oracle signcryption experiments

Boneh–Shoup v0.6, Attack Games 13.5, 13.6 and 13.8 and Theorems 13.10–13.11,
pp. 554–564. A single ROM table persists across sender and receiver key generation,
all signcryption and unsigncryption calls, public queries, and final forgery checking.
Selection in the forward-secrecy CCA game also returns the sender's secret key.
Channel numbers below the public hash channel follow the standard-model primitive.
The cost counts both key generations and one encryption and decryption, charging each
description once. -/

namespace Foundations.ROMSigncryption
open SigabaNeo ROM Signcryption

abbrev Implementation := ROM.Impl Signcryption.sig
variable (h : ROM.Params) (p : Signcryption.Params) (i : Implementation)

noncomputable def gen : Game (Word × Word) := do
  let keys ← i.run h Alg.keyGen (paramsWord p) []
  return (keys.getD 0 [],keys.getD 1 [])

noncomputable def encrypt (skS idS pkR idR m : Word) :=
  i.out1 h Alg.enc (paramsWord p) [skS,idS,pkR,idR,m]

noncomputable def decrypt (pkS idS skR idR c : Word) :=
  i.out1 h Alg.dec (paramsWord p) [pkS,idS,skR,idR,c]

def Correct : Prop := ∀ ids idr m, IsId p ids → IsId p idr → IsMsg p m →
  ∀ ks ∈ (gen h p i empty).support, ∀ kr ∈ (gen h p i ks.2).support,
  ∀ c ∈ (encrypt h p i ks.1.2 ids kr.1.1 idr m kr.2).support,
  ∀ r ∈ (decrypt h p i ks.1.1 ids kr.1.2 idr c.1 c.2).support, r.1 = m

noncomputable def handler (cca forward b : Bool) :
    Fin 5 × Word → StateT (GameState × ROM.State) PMF Word := fun q st =>
  let s := st.1
  if q.1 = selectOp then
    match s.ids, decodeArgs 2 q.2 with
    | none, some [idS, idR] =>
      if IsId p idS ∧ IsId p idR ∧ idS ≠ idR then
        (gen h p i st.2).bind fun S => (gen h p i S.2).map fun R =>
          let kS := S.1
          let kR := R.1
          (encodeTuple (if forward then [kS.1,kR.1,kS.2] else [kS.1,kR.1]),
            { s with ids := some (idS, idR), keyS := kS, keyR := kR }, R.2)
      else PMF.pure ([], st)
    | _, _ => PMF.pure ([], st)
  else
    match s.ids with
    | none => PMF.pure ([], st)
    | some (idS, idR) =>
      if q.1 = srEncOp then
        let m? : Option (List Bool) :=
          if cca then
            match decodeArgs 2 q.2 with
            | some [m₀, m₁] =>
              if IsMsg p m₀ ∧ IsMsg p m₁ ∧ m₀.length = m₁.length then
                some (if b then m₁ else m₀)
              else none
            | _ => none
          else if IsMsg p q.2 then some q.2 else none
        match m? with
        | some m =>
          (encrypt h p i s.keyS.2 idS s.keyR.1 idR m st.2).map fun c =>
            (c.1, { s with srCts := s.srCts ++ [c.1] }, c.2)
        | none => PMF.pure ([], st)
      else if q.1 = srDecOp then
        if cca = true ∧ q.2 ∉ s.srCts then
          (decrypt h p i s.keyS.1 idS s.keyR.2 idR q.2 st.2).map fun m => (decAnswer p m.1, s, m.2)
        else PMF.pure ([], st)
      else if q.1 = xyEncOp then
        match decodeArgs 4 q.2 with
        | some [idX, idY, pkY, m] =>
          if (idX = idS ∨ idX = idR) ∧ IsId p idY ∧ (idX, idY) ≠ (idS, idR) ∧ IsMsg p m then
            (encrypt h p i (if idX = idS then s.keyS.2 else s.keyR.2) idX pkY idY m st.2).map
              fun c => (c.1, s, c.2)
          else PMF.pure ([], st)
        | _ => PMF.pure ([], st)
      else
        match decodeArgs 4 q.2 with
        | some [idX, idY, pkX, c] =>
          if (idY = idS ∨ idY = idR) ∧ IsId p idX ∧ (idX, idY) ≠ (idS, idR) then
            (decrypt h p i pkX idX (if idY = idS then s.keyS.2 else s.keyR.2) idY c st.2).map
              fun m => (decAnswer p m.1, s, m.2)
          else PMF.pure ([], st)
        | _ => PMF.pure ([], st)

noncomputable def ciExp (A : Machine 5) : PMF CIOutcome := do
  let (c,s,r) ← runAdversary h A (ops := 4)
    (fun q => handler h p i false false false (ciChannel q.1,q.2)) (paramsWord p) ({},empty)
  match s.ids with
  | none => return (c,s,[])
  | some (idS,idR) =>
    let m ← decrypt h p i s.keyS.1 idS s.keyR.2 idR c r
    return (c,s,m.1)

noncomputable def ccaExp (forward b : Bool) (A : Machine 6) :=
  runAdversary h A (ops := 5) (handler h p i true forward b) (paramsWord p) ({},empty)

def Integrity := ∀ A, WinBits p.secBits A.cost (prob (ciExp h p i A) (CIWins p))
def Confidential (forward : Bool) := ∀ A, IndistBits p.secBits A.cost
  (outputsOne (ccaExp h p i forward false A)) (outputsOne (ccaExp h p i forward true A))

def cost := (i.machine Alg.keyGen).time + i.cost [Alg.keyGen,Alg.enc,Alg.dec]

def lift (forward : Bool) : ROM.Lift (Foundations.Signcryption p) where
  oracle _ := h
  prop j p i := if (Fin.val (n := 3) j) = 0 then Correct h p i else if (Fin.val (n := 3) j) = 1 then Integrity h p i
    else Confidential h p i forward
  cost _ := cost

end Foundations.ROMSigncryption
