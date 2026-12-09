import Definitions.Def_Foundations_RSARevealStrategyWire
import Definitions.Def_Foundations_RSARevealResidues
/-! # Matching the RSA reveal strategy to the native image and response tables
The ordered masks, blinders and public images used by the native client have
exactly the typed strategy's index order and residue arithmetic. -/
namespace Foundations.RSARevealWireTable
open SigabaNeo SigabaNeo.Lattices.Algo Cslib RevealInversion RSARevealResidues
open RSARevealAccepted (flags replies image)
abbrev W := List Bool
def hidden {N n : ℕ} (m : Fin N → Bool) (z : Fin N → ZMod n) (i : Fin N) : Option (ZMod n) :=
  if m i then none else some (z i)
theorem mapFlags {N : ℕ} {α : Type} (m : Fin N → Bool) (F : ℕ × Bool → α) :
    (flags (List.ofFn m)).map F=List.ofFn (fun i => F (i.val,m i)) := by
  apply List.ext_getElem (by simp [flags])
  intro i hi h
  simp [flags,List.getElem_zip]
theorem rowLaw {N n : ℕ} [NeZero n] (w : ℕ) (m : Fin N → Bool) (z : Fin N → ZMod n) :
    replies w (List.ofFn fun i=>(z i).val) (List.ofFn m)=
      List.ofFn (fun i=>RSARevealStrategyWire.row w (hidden m z i)) := by
  rw [replies,mapFlags];apply congrArg List.ofFn;funext i
  cases hm : m i <;> simp [hm,hidden,RSARevealStrategyWire.row,List.getD,i.isLt]
theorem images {N n : ℕ} [NeZero n] (w e : ℕ) (y : ZMod n) (m : Fin N → Bool) (z : Fin N → ZMod n) :
    (flags (List.ofFn m)).map (image w e n y.val (List.ofFn fun i=>(z i).val))=
      List.ofFn fun i=>toBits w (exposed e y z m i).val := by
  rw [mapFlags];apply congrArg List.ofFn;funext i
  have pow : ((z i)^e).val=(z i).val^e%n := by
    calc _ = (((((z i).val^e : ℕ) : ZMod n))).val := by rw [Nat.cast_pow,ZMod.natCast_zmod_val]
         _ = _ := ZMod.val_natCast ..
  cases h : m i <;> simp [image,h,exposed,List.getD,i.isLt,pow,ZMod.val_mul,Nat.mul_comm,Nat.mul_mod_mod,Nat.mod_mul_mod]
theorem execution {N n : ℕ} [NeZero n] (w e : ℕ) (hw : n≤2^w)
    (A : Strategy (Fin N) (ZMod n) (ZMod n)) (y : ZMod n) (m : Fin N → Bool) (z : Fin N → ZMod n) (t : ℕ) :
    let vals:=List.ofFn fun i=>(z i).val
    let ms:=List.ofFn m
    let ys:=exposed e y z m
    (flags ms).map (image w e n y.val vals)=List.ofFn (fun i=>toBits w (ys i).val) ∧
    ProbOracleComp.runWith (fun (q : Fin 1 × W) (_ : Unit)=>PMF.pure (RSARevealRuntime.get q.2 0 (replies w vals ms),()))
      (RSARevealStrategyWire.play w A ys t []) ()=PMF.pure
      (RSARevealStrategyWire.parseOutput w (run A ys (hidden m z) t []),()) := by
  dsimp only
  refine ⟨images ..,?_⟩
  rw [rowLaw]
  exact RSARevealStrategyWire.correct w hw A _ _ t []
end Foundations.RSARevealWireTable
