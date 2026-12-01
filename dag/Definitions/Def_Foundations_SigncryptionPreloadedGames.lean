import Definitions.Def_Foundations_SigncryptionAdaptiveSelection
import Definitions.Def_Foundations_DHROMChallengeInversion

/-! # Generated-key and native DH instances of chosen-identity preloading
The challenger may sample both key pairs before any public hash call or
identity selection. The integrity game still runs its genuine final
decryption, and the two CCA games disclose the appropriate key fields. -/
namespace Foundations.SigncryptionPreloadedGames
open SigabaNeo Cslib ROM Signcryption SigncryptionAdaptiveSelection

noncomputable def run {n : ℕ} (h : ROM.Params) (p : Signcryption.Params) (i : ROMSigncryption.Implementation)
    (channel : Fin n → Fin 5) (cca forward bit : Bool) (A : Machine (n+1)) (keys : Pair) :=
  preload (ordinary h p i channel cca forward bit) p channel forward keys
    (A.machine.runOracle A.time (paramsWord p)) ({},empty)

noncomputable def ci (h : ROM.Params) (p : Signcryption.Params) (i : ROMSigncryption.Implementation)
    (A : Machine 5) (keys : Pair) : PMF CIOutcome := do
  let (c,s,r) ← run h p i ciChannel false false false A keys
  match s.ids with
  | none => return (c,s,[])
  | some (a,b) =>
    let m ← ROMSigncryption.decrypt h p i s.keyS.1 a s.keyR.2 b c r
    return (c,s,m.1)

theorem games (h : ROM.Params) (p : Signcryption.Params) (i : ROMSigncryption.Implementation) (kg : PMF Key)
    (law : ∀ s,ROMSigncryption.gen h p i s=kg.map (fun x => (x,s))) :
    (∀ A,(pairs kg).bind (ci h p i A)=ROMSigncryption.ciExp h p i A) ∧
    (∀ forward bit A,(pairs kg).bind (run h p i id true forward bit A)=ROMSigncryption.ccaExp h p i forward bit A) := by
  constructor
  · intro A
    have e := exchange h p i kg law ciChannel false false false
      (A.machine.runOracle A.time (paramsWord p)) ({},empty)
    change ((pairs kg).bind (run h p i ciChannel false false false A))=_ at e
    unfold ci ROMSigncryption.ciExp
    change (pairs kg).bind (fun k => (run h p i ciChannel false false false A k).bind _) = _
    rw [←PMF.bind_bind,e]
    rfl
  · intro forward bit A
    exact exchange h p i kg law id true forward bit (A.machine.runOracle A.time (paramsWord p)) ({},empty)

noncomputable def closedKeys (p : Signcryption.Params) (M : Machine) :=
  (M.run (encodeTuple [paramsWord p])).map fun w =>
    let xs := decodeTuple (Signcryption.sig Alg.keyGen).outputs.length w
    (xs.getD 0 [],xs.getD 1 [])

theorem closed (h : ROM.Params) (p : Signcryption.Params) (i : ROMSigncryption.Implementation) (M : Machine)
    (keyGen : i.machine Alg.keyGen=ReceiverDHReduction.machine M) (s : State) :
    ROMSigncryption.gen h p i s=(closedKeys p M).map (fun x => (x,s)) := by
  unfold ROMSigncryption.gen ROM.Impl.run closedKeys
  simp only [keyGen,ReceiverDHReduction.machine_law,LamportR.runWith_closed,PMF.map_comp]
  change ((M.run _).map _).bind _=_
  rw [PMF.bind_map,←PMF.bind_pure_comp]
  rfl

theorem nativeGames (h : ROM.Params) (p : Signcryption.Params) (i : ROMSigncryption.Implementation) (M : Machine)
    (keyGen : i.machine Alg.keyGen=ReceiverDHReduction.machine M) :
    (∀ A,(pairs (closedKeys p M)).bind (ci h p i A)=ROMSigncryption.ciExp h p i A) ∧
    (∀ forward bit A,(pairs (closedKeys p M)).bind (run h p i id true forward bit A)=ROMSigncryption.ccaExp h p i forward bit A) := by
  exact games h p i _ (closed h p i M keyGen)
end Foundations.SigncryptionPreloadedGames
