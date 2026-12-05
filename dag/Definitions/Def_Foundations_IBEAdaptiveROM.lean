import Definitions.Def_Foundations_ROM
import Definitions.Def_Foundations_IBE
/-! # The adaptive IBE challenger for equation (15.27)
The public hash, key generation, and encryption share a single lazy table.
Freshness uses external identities. Hash outputs of the fixed configured
width must belong to the underlying IBE identity space. -/
namespace Foundations.IBEAdaptiveROM
open SigabaNeo Cslib ROM
structure Domain (p : IBE.Params) where
  rom : ROM.Params
  valid : ∀ d : Word,d.length=rom.outLen → IBE.IsId p d
variable (p : IBE.Params) (D : Domain p) (impl : SigabaNeo.Impl IBE.sig)
abbrev State := IBE.GameState × ROM.State
noncomputable def key (keys : Word × Word) (id : Word) (s : State) : PMF (Word × State) :=
  (hash D.rom false id s.2).bind fun r =>
    (IBE.keyGen p impl keys.2 r.1).map fun sk => (sk,{s.1 with keyed := s.1.keyed ++ [id]},r.2)
noncomputable def challenge (keys : Word × Word) (id m : Word) (s : State) : PMF (Word × State) :=
  (hash D.rom false id s.2).bind fun r =>
    (IBE.enc p impl keys.1 r.1 m).map fun ct => (ct,{s.1 with targets := [id], challenged := true},r.2)
noncomputable def handler (keys : Word × Word) (b : Bool) : Fin 2 × Word → StateT State PMF Word := fun q s =>
  if q.1=IBE.keyOp then
    if q.2.length≤D.rom.maxInput ∧ q.2 ∉ s.1.targets then key p D impl keys q.2 s else PMF.pure ([],s)
  else match IBE.parseSS q.2 with
    | some (i,x,_,y) =>
      if s.1.challenged=false ∧ i.length≤D.rom.maxInput ∧ i ∉ s.1.keyed ∧ IBE.IsMsg p x ∧ IBE.IsMsg p y ∧ x.length=y.length
      then challenge p D impl keys i (if b then y else x) s else PMF.pure ([],s)
    | none => PMF.pure ([],s)
noncomputable def experiment (b : Bool) (A : Machine 3) :=
  (IBE.setup p impl).bind fun keys =>
    runAdversary D.rom A (handler p D impl keys b) (encodeTuple [IBE.paramsWord p,keys.1]) ({},empty)
theorem key_hit (keys : Word × Word) (i d : Word) (s : State)
    (length : i.length≤D.rom.maxInput) (hit : s.2.table.lookup i=some d) :
    key p D impl keys i s = (IBE.keyGen p impl keys.2 d).map (fun sk => (sk,{s.1 with keyed := s.1.keyed ++ [i]},record false s.2 i)) := by
  rw [key,hash_hit _ _ _ _ _ length hit,PMF.pure_bind]
theorem challenge_hit (keys : Word × Word) (i d m : Word) (s : State)
    (length : i.length≤D.rom.maxInput) (hit : s.2.table.lookup i=some d) :
    challenge p D impl keys i m s = (IBE.enc p impl keys.1 d m).map (fun ct =>
      (ct,{s.1 with targets := [i], challenged := true},record false s.2 i)) := by
  rw [challenge,hash_hit _ _ _ _ _ length hit,PMF.pure_bind]
end Foundations.IBEAdaptiveROM
