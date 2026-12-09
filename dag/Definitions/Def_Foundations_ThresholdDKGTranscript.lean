import Definitions.Def_Foundations_ThresholdDKGDistributedGame

/-! Proof and ciphertext hybrids for the complete released dealer transcript.
Encryption generates the coins and ciphertext jointly. Real proofs may use
those coins and all dealer coefficients. Simulated proofs see only setup and
the published proposals. -/
namespace Foundations.ThresholdDKGTranscript
open ThresholdDKGPublicSim Cslib.Probability.PMF ThresholdDKGDistributedGame ThresholdDealerSharing ThresholdFeldmanSharing ThresholdElGamalFull
variable {q k N h J : ℕ} [Fact q.Prime] {G S Ct Coins π : Type} [CommGroup G] [Fintype Ct] [Fintype Coins] [Fintype π]
variable (g : G) (x : Fin N → ZMod q) (L : Finset (Fin N)) (enum : Fin J ≃ Dealers h × Fin N)
variable (draw : S → Fin N → ZMod q → PMF (Ct × Coins)) (mal : S → Vec q k)
abbrev Board (N k h : ℕ) (G Ct : Type) := Dealers h → Proposal N k G Ct
abbrev Env (N k h q : ℕ) (S G Ct π : Type) := S → (Fin k → G) → (Fin N → ZMod q) → Board N k h G Ct → (Dealers h → π) → PMF Bool
abbrev Record (q k h J : ℕ) (S Ct Coins : Type) := Seed q k h S × (Fin J → Ct × Coins)

noncomputable def enc (s : S) (i : Fin N) (m : ZMod q) := (draw s i m).map Prod.fst
noncomputable def records (setup : PMF S) : PMF (Record q k h J S Ct Coins) :=
  (seed setup).bind fun y => (pi (fun i => draw y.1.1 (enum i).2 (plain x enum y i))).map (fun cs => (y,cs))
def published (z : Record q k h J S Ct Coins) : Board N k h G Ct :=
  board enum (fun j => commit g (coeff z.1 j)) (fun i => (z.2 i).1)

variable (realProof : Record q k h J S Ct Coins → Dealers h → PMF π)
variable (simProof : S → Board N k h G Ct → Dealers h → PMF π)
variable (env : Env N k h q S G Ct π)
def finalTest (z : Record q k h J S Ct Coins) (pr : Dealers h → π) :=
  let total := z.1.2+prev mal z.1.1
  env z.1.1.1 (commit g total) (fun i => share total (x i)) (published g enum z) pr

variable (order : Fin (h+1) ≃ Dealers h)
noncomputable def simulated (s : S) (C : Fin k → G) (shares : Fin N → ZMod q) (bd : Board N k h G Ct) :=
  (pi (fun i => simProof s bd (order i))).bind (fun v => env s C shares bd (v ∘ order.symm))
def proofAt (z : Record q k h J S Ct Coins) (i : Fin (h+1)) (sim : Bool) :=
  if sim then simProof z.1.1.1 (published g enum z) (order i) else realProof z (order i)
def test (z : Record q k h J S Ct Coins) (proofs : Fin (h+1) → π) := finalTest g x enum mal env z (proofs ∘ order.symm)
noncomputable def real (setup : PMF S) :=
  (records x enum draw setup).bind fun z => (pi (fun i => realProof z (order i))).bind (test g x enum mal env order z)
noncomputable def slot (setup : PMF S) (i : Fin (h+1)) := ThresholdDKGEncryptionHybrid.embed
  (records x enum draw setup) (proofAt g enum realProof simProof order) (fun _ => true) (fun _ _ => false) true
  (test g x enum mal env order) i

theorem endpoint (setup : PMF S) :
    ThresholdDKGEncryptionHybrid.game (records x enum draw setup) (proofAt g enum realProof simProof order)
      (fun _ => true) (fun _ _ => false) true (test g x enum mal env order) (h+1)=
    ThresholdDKGDistributedGame.real g x L enum (enc draw) mal setup (simulated simProof env order) := by
  unfold ThresholdDKGDistributedGame.real ThresholdDKGEncryptionHybrid.game records
  rw [PMF.bind_bind]
  apply congrArg (PMF.bind (seed setup));funext y
  rw [PMF.bind_map]
  have ct (i : Fin J) : ThresholdDKGEncryptionHybrid.slot (encryptAt enum (enc draw)) (replaceAt L enum) (plain x enum) 0 0 y i =
      (draw y.1.1 (enum i).2 (plain x enum y i)).map Prod.fst := by simp [ThresholdDKGEncryptionHybrid.slot,encryptAt,enc]
  rw [funext ct,pi_map,PMF.bind_map]
  apply congrArg (PMF.bind _);funext cs
  let z : Record q k h J S Ct Coins := (y,cs)
  let sim := simProof y.1.1 (published g enum z)
  have ps (i : Fin (h+1)) : ThresholdDKGEncryptionHybrid.slot (proofAt g enum realProof simProof order)
      (fun _ => true) (fun _ _ => false) true (h+1) z i=sim (order i) := by simp [ThresholdDKGEncryptionHybrid.slot,proofAt,sim,z,i.isLt]
  change (pi _).bind (test g x enum mal env order z)=_
  rw [funext ps]
  rfl

theorem security (hg : g^q=1) (setup : PMF S) (ε δ : ℝ)
    (zk : ∀ i : Fin (h+1), let E := slot g x enum draw mal realProof simProof env order setup i
      |(E false true).toReal-(E true true).toReal|≤δ)
    (ind : ∀ i : Fin J,
      let E := ThresholdDKGEncryptionHybrid.embed (seed setup) (encryptAt enum (enc draw)) (replaceAt L enum)
        (plain x enum) 0 (observe g x enum mal (simulated simProof env order)) i
      |(E false true).toReal-(E true true).toReal|≤ε) :
    |(real g x enum draw mal realProof env order setup true).toReal-
      (ThresholdDKGDistributedGame.ideal g x L enum (enc draw) mal setup (simulated simProof env order) true).toReal|≤
        (h+1:ℕ)*δ+J*ε := by
  have a := ThresholdDKGEncryptionHybrid.loss (records x enum draw setup) (proofAt g enum realProof simProof order)
    (fun _ => true) (fun _ _ => false) true (test g x enum mal env order) δ zk
  rw [endpoint g x L enum draw mal realProof simProof env order setup] at a
  have first : ThresholdDKGEncryptionHybrid.game (records x enum draw setup) (proofAt g enum realProof simProof order)
    (fun _ => true) (fun _ _ => false) true (test g x enum mal env order) 0 = real g x enum draw mal realProof env order setup := by
    unfold real ThresholdDKGEncryptionHybrid.game
    apply congrArg (PMF.bind _);funext z
    have e (i : Fin (h+1)) : ThresholdDKGEncryptionHybrid.slot (proofAt g enum realProof simProof order)
        (fun _ => true) (fun _ _ => false) true 0 z i=realProof z (order i) := by simp [ThresholdDKGEncryptionHybrid.slot,proofAt]
    rw [funext e]
  rw [first] at a
  exact (abs_sub_le _ _ _).trans (add_le_add a (ThresholdDKGDistributedGame.security g x L enum (enc draw) mal hg setup _ ε ind))
end Foundations.ThresholdDKGTranscript
