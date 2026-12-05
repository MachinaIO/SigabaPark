import Definitions.Def_Foundations_RSARevealWireTable
/-! # Native interactive client at the semantic RSA strategy interface
Client correctness is specified for arbitrary public image vectors and any
reveal oracle. The sampled blinders and the particular challenge are absent
from this interface. Instantiating the oracle gives the exact final packet. -/
namespace Foundations.RSARevealTypedClient
open SigabaNeo SigabaNeo.Lattices.Algo Cslib RevealInversion RSARevealResidues
open RSARevealAccepted (flags replies image)
abbrev W := List Bool
def Implements {N n : ℕ} [NeZero n] (A : Machine 1) (w t : ℕ) (S : Strategy (Fin N) (ZMod n) (ZMod n)) :=
  ∀ (ys : Fin N → ZMod n) (O : Fin 1 × W → StateT Unit PMF W),
    A.runWith O (encodeTuple (List.ofFn fun i=>toBits w (ys i).val)) ()=
    ProbOracleComp.runWith O (RSARevealStrategyWire.play w S ys t []) ()
def residues {N n : ℕ} (zs : List ℕ) (i : Fin N) : ZMod n := (zs.getD i.val 0 : ℕ)
theorem restored {N n : ℕ} [NeZero n] (zs : List ℕ) (len : zs.length=N) (small : ∀ z∈zs,z<n) :
    (List.ofFn fun i:Fin N => (residues (n:=n) zs i).val)=zs := by
  apply List.ext_getElem (by simp [len])
  intro i hi hj
  have hv:=small zs[i] (List.getElem_mem hj)
  simp [residues,List.getD,List.getElem?_eq_getElem hj,ZMod.val_natCast_of_lt hv,Nat.mod_eq_of_lt hv]

theorem packet {N n : ℕ} [NeZero n] (A : Machine 1) (w t e : ℕ) (hw : n≤2^w)
    (S : Strategy (Fin N) (ZMod n) (ZMod n)) (law : Implements A w t S)
    (m : Fin N → Bool) (y : ZMod n) (zs : List ℕ) (len : zs.length=N) (small : ∀ z∈zs,z<n) :
    let z:=residues (N:=N) (n:=n) zs
    let ms:=List.ofFn m
    let pub:=encodeTuple ((flags ms).map (image w e n y.val zs))
    A.runWith (fun q (_ : Unit)=>PMF.pure (RSARevealRuntime.get q.2 0 (replies w zs ms),())) pub ()=
      PMF.pure (RSARevealStrategyWire.parseOutput w (run S (exposed e y z m) (RSARevealWireTable.hidden m z) t []),()) := by
  intro z ms pub
  have h:=RSARevealWireTable.execution w e hw S y m z t
  dsimp only at h
  have eq : (List.ofFn fun i=>(z i).val)=zs:=restored zs len small
  rw [eq] at h
  unfold pub
  rw [h.1,law]
  exact h.2
end Foundations.RSARevealTypedClient
