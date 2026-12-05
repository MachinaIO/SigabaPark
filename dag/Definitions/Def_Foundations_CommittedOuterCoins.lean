import Definitions.Def_Foundations_CommittedAuxTape
import Definitions.Def_Foundations_CommittedTerminal
/-! # Independent coin blocks of the real and simulated outer protocol

The first block prepares the public auxiliary group elements. The second
samples the nonce of the linear proof, or the simulator's response vector. -/
namespace Foundations.CommittedOuterCoins
open Cslib Probability.PMF SigmaCircuit CommittedCircuitVector CommittedCircuit
open SigmaCompose Crypto.Protocols.SigmaProtocol
variable {q n m : ℕ} [Fact q.Prime] {G V C : Type} [Fintype G] [AddCommGroup G]
  [Module (ZMod q) G] [AddCommGroup V] [Module (ZMod q) V] [DecidableEq G] [DecidableEq V]
variable (g : G) (ι : C ↪ ZMod q)
abbrev k (n m : ℕ) := n+1+m
abbrev R (q a : ℕ) := Fin a → ZMod q
def left {i j : ℕ} (x : R q (i+j)) : R q i := fun a => x (Fin.castAdd j a)
def right {i j : ℕ} (x : R q (i+j)) : R q j := fun a => x (Fin.natAdd i a)
def responseVector (x : R q (k n m)) : Extended q (n+1) m := (Fin.appendEquiv (n+1) m).symm x

def first (x : Assignment q n) (F : Gates q n m V) (w : R q ((1+m)+k n m)) :=
  let a := CommittedAuxTape.real g F x (left w)
  let r := responseVector (right w)
  ((a.1,equations g (formula F a.1) r),(extend (formula F a.1) a.2,r))
def reply (st : Extended q (n+1) m × Extended q (n+1) m) (c : C) := st.2+ι c • st.1

def simulated (F : Gates q n m V) (c : C) (w : R q ((1+(m+m))+k n m)) : Transcript q n m G V :=
  let a := CommittedAuxTape.dummy (q:=q) (m:=m) g (left w)
  let z := responseVector (right w)
  ((a,equations g (formula F a) z-ι c • target (formula F a)),z)

private theorem combine {a b : ℕ} {D : Type} (f : R q a → R q b → D) :
    (uniformOfFintype _).map (fun w => f (left w) (right w)) =
      (uniformOfFintype _).bind fun x => (uniformOfFintype _).map (f x) := by
  let e := (Fin.appendEquiv (α:=ZMod q) a b).symm
  change (uniformOfFintype _).map (Function.uncurry f ∘ e) = _
  rw [← PMF.map_comp,uniformOfFintype_map_equiv,←uniformOfFintype_prod]
  simp [PMF.map_bind,PMF.map_comp,Function.comp_def]

theorem real_law (hg : Function.Bijective (fun a : ZMod q => a • g)) (x : Assignment q n)
    (F : Gates q n m V) (c : C) :
    (uniformOfFintype _).map (fun w => ((first g x F w).1,reply ι (first g x F w).2 c)) =
      (CommittedCircuitVector.protocol ι g).view x F c := by
  let K := fun (a : Aux G m × Assignment q (n+1)) (r : Extended q (n+1) m) =>
    ((a.1,equations g (formula F a.1) r),r+ι c • extend (formula F a.1) a.2)
  change (uniformOfFintype _).map (fun w => K (CommittedAuxTape.real g F x (left w))
    (responseVector (right w))) = _
  rw [combine (fun a b => K (CommittedAuxTape.real g F x a) (responseVector b))]
  have h (a : R q (1+m)) :
      (uniformOfFintype _).map (fun b => K (CommittedAuxTape.real g F x a) (responseVector b)) =
      (uniformOfFintype _).map (K (CommittedAuxTape.real g F x a)) := by
    change (uniformOfFintype _).map (K _ ∘ (Fin.appendEquiv (α:=ZMod q) (n+1) m).symm) = _
    rw [←PMF.map_comp,uniformOfFintype_map_equiv]
  simp_rw [h]
  simp [SigmaCompose.Protocol.view,CommittedCircuitVector.protocol,SigmaAuxiliary.outer,CommittedCircuitVector.inner,
    SigmaCircuit.protocol,linear,PMF.map_bind,PMF.bind_map,PMF.map_comp,Function.comp_def,K,
    ←CommittedAuxTape.real_uniform g hg F x]

theorem sim_law (hg : Function.Bijective (fun a : ZMod q => a • g)) (F : Gates q n m V) (c : C) :
    (uniformOfFintype _).map (simulated g ι F c) = (CommittedCircuitVector.protocol ι g).sim F c := by
  let K := fun a (z : Extended q (n+1) m) => ((a,equations g (formula F a) z-ι c • target (formula F a)),z)
  change (uniformOfFintype _).map (fun w => K (CommittedAuxTape.dummy g (left w)) (responseVector (right w))) = _
  rw [combine (fun a b => K (CommittedAuxTape.dummy g a) (responseVector b))]
  have h (a : R q (1+(m+m))) :
      (uniformOfFintype _).map (fun b => K (CommittedAuxTape.dummy g a) (responseVector b)) =
      (uniformOfFintype _).map (K (CommittedAuxTape.dummy g a)) := by
    change (uniformOfFintype _).map (K _ ∘ (Fin.appendEquiv (α:=ZMod q) (n+1) m).symm) = _
    rw [←PMF.map_comp,uniformOfFintype_map_equiv]
  simp_rw [h]
  simp [CommittedCircuitVector.protocol,SigmaAuxiliary.outer,CommittedCircuitVector.inner,linearSimulate,
    PMF.map_bind,PMF.bind_map,PMF.map_comp,Function.comp_def,K,←CommittedAuxTape.dummy_uniform g hg F]

end Foundations.CommittedOuterCoins
