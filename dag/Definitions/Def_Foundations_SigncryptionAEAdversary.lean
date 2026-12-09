import Definitions.Def_Foundations_SigncryptionAEPorts

/-! # Protected AE adversaries in the selected-identity ROM hybrid
The outer AE challenger samples the target key. Auxiliary native machines
share a private store across all remaining operations. -/
namespace Foundations.SigncryptionAEAdversary
open SigabaNeo Cslib ROM SigncryptionAEPorts SigncryptionProtectedAE

def ciRoute (j : Fin 5) : Option (Fin 1) := if j=1 then some 0 else none
def ccaRoute (j : Fin 6) : Option (Fin 2) := if j=1 then some 0 else if j=2 then some 1 else none

theorem ci (p : Cipher.Params) (E : SigabaNeo.Impl AE.sig) (M : Fin 5 → Machine) (D : Step 5)
    (S L : ℕ) (A : Machine 5) (input init : Word) (hi : init.length≤S) (cap : replyCap E≤L)
    (real : Realizes ciRoute M D A.time S) (bounded : Bound D A.time S L) :
    AE.ciExp p E (machine ciRoute M S L A input init) =
    (uniformWord p.keyLen).bind fun k =>
      (A.runWith (joint ciRoute D (AE.ciOracle p E k)) input (init,[])).bind fun r =>
        if r.1∈r.2.2 then PMF.pure false else (AE.dec p E k r.1).map fun d => decide (AE.AcceptsMsg p d) := by
  unfold AE.ciExp
  apply congrArg (PMF.bind _)
  funext k
  rw [run ciRoute M D _ S L A input init _ [] hi real bounded,PMF.bind_map]
  · rfl
  intro q l r hr
  unfold AE.ciOracle at hr
  split at hr
  · obtain ⟨c,hc,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    exact (cipherLen p E k _ _ hc).trans cap
  · rw [PMF.mem_support_pure_iff] at hr
    simp [hr]

theorem cca (p : Cipher.Params) (E : SigabaNeo.Impl AE.sig) (single bit : Bool)
    (M : Fin 6 → Machine) (D : Step 6) (S L : ℕ) (A : Machine 6) (input init : Word)
    (hi : init.length≤S) (cap : replyCap E≤L)
    (real : Realizes ccaRoute M D A.time S) (bounded : Bound D A.time S L) :
    AE.ccaExp p E single bit (machine ccaRoute M S L A input init) =
    (uniformWord p.keyLen).bind fun k =>
      (A.runWith (joint ccaRoute D (AE.ccaOracle p E single bit k)) input (init,[])).map
        (fun r => (r.1,r.2.2)) := by
  unfold AE.ccaExp
  apply congrArg (PMF.bind _)
  funext k
  exact run ccaRoute M D _ S L A input init _ [] hi real bounded
    (fun q l r hr => (hostLen p E single bit k q l r hr).trans cap)
end Foundations.SigncryptionAEAdversary
