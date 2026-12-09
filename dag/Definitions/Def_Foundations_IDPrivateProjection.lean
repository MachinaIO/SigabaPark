import Definitions.Def_Foundations_IDPrivateBank
import Definitions.Def_Foundations_IDRepeatedHost

/-! # Private register representation of a reachable local verifier
A slot carries its opaque state after opening, including the empty word.
The projection preserves the raw verifier decision and records retirement. -/
namespace Foundations.IDPrivateProjection
open SigabaNeo Cslib IDHostCircuit IDPrivateBank
def register (s : ID.GameState) : W :=
  match s.verifiers with
  | [] => []
  | some (v,_) :: _ => live v
  | none :: _ => retired
def encode {r : ℕ} (s : IDRepeatedHost.Store r) := List.ofFn fun j => register (s j)
theorem update {r : ℕ} (s : IDRepeatedHost.Store r) (j : Fin r) (v : ID.GameState) :
    encode (Function.update s j v)=(encode s).set j (register v) := by
  apply List.ext_getElem
  · simp [encode]
  · intro k h₁ h₂
    have hk : k<r := by simpa [encode] using h₁
    by_cases h : k=j.val
    · subst k;simp [encode]
    · have neq : (⟨k,hk⟩ : Fin r)≠j := fun e => h (congrArg Fin.val e)
      simp [encode,List.getElem_set,neq,h,Ne.symm h]
theorem reset (s : ID.GameState) : register (IDRepeatedHost.beginSlot s)=register s := rfl
def report (a : W × ID.GameState) := (a.1,register a.2)
theorem open_fresh (p : ID.Params) (I : Impl ID.sig) (vk q : W) (s : ID.GameState)
    (phase : s.impersonating=true) (unused : s.verifiers=[]) (zero : s.attempts=0) :
    (IDRepeatedHost.single p I vk [] 4 q s).map report =
      (ID.verify1 p I vk q).map (fun a => (encodeTuple [[],a.1],live a.2)) := by
  simp (config:={decide:=true}) [IDRepeatedHost.single,ID.oracle,ID.mayOpenVerifier,ID.Attack.eavesdropping,
    ID.GameState.attemptPending,phase,unused,zero,PMF.map_comp,Function.comp_def,report,register,unary]
theorem open_used (p : ID.Params) (I : Impl ID.sig) (vk q : W) (s : ID.GameState)
    (phase : s.impersonating=true) (used : s.attempts=1) :
    (IDRepeatedHost.single p I vk [] 4 q s).map report=PMF.pure ([],register s) := by
  simp (config:={decide:=true}) [IDRepeatedHost.single,ID.oracle,ID.mayOpenVerifier,ID.Attack.eavesdropping,
    phase,used,report,PMF.pure_map]
theorem finish_live (p : ID.Params) (I : Impl ID.sig) (vk v z : W) (s : ID.GameState) (t : Bool)
    (pending : s.verifiers=[some (v,t)]) :
    (IDRepeatedHost.single p I vk [] 5 (encodeTuple [[],z]) s).map report =
      (ID.verify2 p I vk v z).map (fun b => (encBit (b==encBit true),retired)) := by
  have dec : decodeArgs 2 (encodeTuple [[],z])=some [[],z] := CPACipher.decodeArgs_encodeTuple [[],z]
  simp (config:={decide:=true}) [IDRepeatedHost.single,ID.oracle,dec,ID.decodeIndex,unary,pending,
    PMF.map_comp,Function.comp_def,report,register]
end Foundations.IDPrivateProjection
