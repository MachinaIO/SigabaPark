import Definitions.Def_Foundations_SigncryptionGatePort
import Definitions.Def_Foundations_SigncryptionAEAdversary

/-! # Compiled adaptive admission before protected AE interactions
The same one-bit store controls every oracle channel, including after arbitrary
failed selections. A fresh client starts before its first successful selection. -/
namespace Foundations.SigncryptionGateMachine
open SigabaNeo Cslib ROM SigncryptionGatePort SigncryptionGateTape
variable {n : ℕ}
noncomputable def ports (always select : Fin n → Bool) (Q L : ℕ) :=
  fun j => port j (always j) (select j) Q L
noncomputable def machine (always select : Fin n → Bool) (L : ℕ) (A : Machine n) :=
  let H := ports always select A.time L
  InlineFwd.fwdMachine H A [] (∑ j,(H j).time) L
noncomputable def host {U : Type} (always select : Fin n → Bool) (L : ℕ)
    (O : Fin n × Word → StateT U PMF Word) (q : Fin n × Word) :=
  step O q.1 (always q.1) (select q.1) L q.2

theorem run {U : Type} (always select : Fin n → Bool) (L : ℕ) (A : Machine n)
    (O : Fin n × Word → StateT U PMF Word) (input : Word) (u : U) :
    (machine always select L A).runWith O input u =
      (A.runWith (host always select L O) input (false,u)).map (fun z => (z.1,z.2.2)) := by
  let H := ports always select A.time L
  apply InlineFwd.runWith_fwdMachine H A [] _ L O flag (fun _ => True) (host always select L O)
    (fun j => Finset.single_le_sum (fun a _ => Nat.zero_le ((H a).time)) (Finset.mem_univ j))
    (fun j q live hq _ => runs O j (always j) (select j) live A.time L q hq)
    _ false trivial rfl
  intro j q s v hq hs r hr
  refine ⟨trivial,?_⟩
  unfold host step at hr
  split at hr
  · obtain ⟨z,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    exact List.length_take_le ..
  · rw [PMF.mem_support_pure_iff] at hr
    simp [hr]

def ciSelect (j : Fin 5) := decide (j=0)
def ciOpen (j : Fin 5) := decide (j=0 ∨ j=Fin.last 4)
def ccaSelect (j : Fin 6) := decide (j=0)
def ccaOpen (j : Fin 6) := decide (j=0 ∨ j=Fin.last 5)

open SigncryptionAEPorts SigncryptionProtectedAE
theorem integrity (p : Cipher.Params) (E : SigabaNeo.Impl AE.sig) (M : Fin 5 → Machine) (D : Step 5)
    (S L : ℕ) (A : Machine 5) (input init : Word) (hi : init.length≤S) (cap : replyCap E≤L)
    (real : Realizes SigncryptionAEAdversary.ciRoute M D (machine ciOpen ciSelect L A).time S)
    (bounded : Bound D (machine ciOpen ciSelect L A).time S L) :
    AE.ciExp p E (SigncryptionAEPorts.machine SigncryptionAEAdversary.ciRoute M S L (machine ciOpen ciSelect L A) input init) =
      (uniformWord p.keyLen).bind fun k =>
      (A.runWith (host ciOpen ciSelect L (joint SigncryptionAEAdversary.ciRoute D (AE.ciOracle p E k))) input (false,init,[])).bind fun r =>
        if r.1∈r.2.2.2 then PMF.pure false else (AE.dec p E k r.1).map fun d => decide (AE.AcceptsMsg p d) := by
  rw [SigncryptionAEAdversary.ci _ _ _ _ _ _ _ _ _ hi cap real bounded]
  apply congrArg (PMF.bind _);funext k
  rw [run,PMF.bind_map];rfl

theorem confidentiality (p : Cipher.Params) (E : SigabaNeo.Impl AE.sig) (single bit : Bool)
    (M : Fin 6 → Machine) (D : Step 6) (S L : ℕ) (A : Machine 6) (input init : Word)
    (hi : init.length≤S) (cap : replyCap E≤L)
    (real : Realizes SigncryptionAEAdversary.ccaRoute M D (machine ccaOpen ccaSelect L A).time S)
    (bounded : Bound D (machine ccaOpen ccaSelect L A).time S L) :
    AE.ccaExp p E single bit (SigncryptionAEPorts.machine SigncryptionAEAdversary.ccaRoute M S L (machine ccaOpen ccaSelect L A) input init) =
      (uniformWord p.keyLen).bind fun k =>
      (A.runWith (host ccaOpen ccaSelect L (joint SigncryptionAEAdversary.ccaRoute D (AE.ccaOracle p E single bit k))) input (false,init,[])).map
        (fun r => (r.1,r.2.2.2)) := by
  rw [SigncryptionAEAdversary.cca _ _ _ _ _ _ _ _ _ _ _ hi cap real bounded]
  apply congrArg (PMF.bind _);funext k
  rw [run,PMF.map_comp];rfl
end Foundations.SigncryptionGateMachine
