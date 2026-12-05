import Definitions.Def_Foundations_FDHTDFGameBridge
import Definitions.Def_Foundations_SchnorrID_LawsVoid

/-! # Realizability of the signing hypothesis in the FDH game bridge
Native ROM machines have bounded output length on every oracle state. The
all-state signing identity permits an arbitrarily long inverse to be installed
at an admissible message, although the real hash table starts empty and only
stores outputs of the configured width. -/
namespace Foundations.FDHSigningReachability
open SigabaNeo Cslib ROM FDHNativeSigningJournal

theorem clock (h : ROM.Params) (p : Signature.Params) (i : ROMSignature.Implementation)
    (sk m : Word) (s : State) (r : Word × State)
    (hr : r∈(ROMSignature.sign h p i sk m s).support) :
    r.1.length ≤ (i.machine Signature.Alg.sign).time := by
  change r∈((i.run h Signature.Alg.sign (Signature.paramsWord p) [sk,m] s).bind _).support at hr
  obtain ⟨z,hz,hr⟩ := (PMF.mem_support_bind_iff ..).mp hr
  change r∈(PMF.pure _).support at hr
  rw [PMF.mem_support_pure_iff] at hr
  subst r
  obtain ⟨⟨out,t⟩,mem,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
  apply (SchnorrID.length_getD_decodeTuple_le _ _ _).trans
  exact (i.machine Signature.Alg.sign).machine.length_output_runOracle_le _ _ _ _ _ _ mem

theorem incompatible (h : ROM.Params) (p : Signature.Params) (i : ROMSignature.Implementation)
    (sk m : Word) (f inv : Word → Word) (valid : Signature.IsMsg p m)
    (room : m.length ≤ h.maxInput) (inverse : Function.LeftInverse inv f) :
    ¬ Signing h p i sk inv := by
  intro law
  let x : Word := List.replicate ((i.machine Signature.Alg.sign).time+1) true
  let s := program empty m (f x)
  have hit : s.table.lookup m=some (f x) := by simp [s,program]
  have eq := law m valid s
  rw [hash_hit h false m (f x) s room hit,PMF.pure_map] at eq
  have mem : (x,record false s m)∈(ROMSignature.sign h p i sk m s).support := by
    rw [eq,PMF.mem_support_pure_iff]
    simp [Prod.map,inverse x]
  have le := clock h p i sk m s _ mem
  simp [x] at le

/-- On any nonempty admissible message domain the method assumptions of the
generated-key FDH bridge are inconsistent for every key law. -/
theorem bridge (h : ROM.Params) (p : Signature.Params) (i : ROMSignature.Implementation)
    (kg : PMF (Word × Word)) (f inv : (Word × Word) → Word → Word)
    (messages : p.msgLens.Nonempty) (room : ∀ m,Signature.IsMsg p m → m.length≤h.maxInput) :
    ¬ (∀ k∈kg.support, Signing h p i k.2 (inv k) ∧ FDHNativeGeneratedGame.Verification h p i k.1 (f k) ∧
      (uniformWord h.outLen).map (f k)=uniformWord h.outLen ∧ Function.LeftInverse (inv k) (f k)) := by
  intro methods
  obtain ⟨k,hk⟩ := kg.support_nonempty
  obtain ⟨n,hn⟩ := messages
  let m : Word := List.replicate n false
  have ok : Signature.IsMsg p m := by simpa [m,Signature.IsMsg,HasLen] using hn
  have hkey := methods k hk
  exact incompatible h p i k.2 m (f k) (inv k) ok (room m ok) hkey.2.2.2 hkey.1
end Foundations.FDHSigningReachability
