import Definitions.Def_Foundations_ThresholdDKGEncryptionHybrid
import Definitions.Def_Foundations_ThresholdDKGSealedExecution

/-! Ciphertext hybrid for a sealed collection of distributed dealers. The ideal
functionality delivers the aggregate shares. Its simulator receives only public
commitments and corrupted shares, generates a complete board, and passes both
board and deliveries to the environment. A single IND embedding per honest
dealer/recipient slot bounds the advantage, including arbitrary later processing. -/
namespace Foundations.ThresholdDKGDistributedGame
open Cslib.Probability.PMF ThresholdDealerSharing ThresholdDKGPublicSim ThresholdFeldmanSharing ThresholdElGamalFull
variable {q k N h J : ℕ} [Fact q.Prime] {G S Ct : Type} [CommGroup G] [Fintype Ct]
abbrev Dealers (h : ℕ) := Option (Fin h)
abbrev Auxiliary (q k h : ℕ) (S : Type) := S × (Fin h → Vec q k)
abbrev Seed (q k h : ℕ) (S : Type) := Auxiliary q k h S × Vec q k

noncomputable def aux (setup : PMF S) : PMF (Auxiliary q k h S) :=
  setup.bind (fun s => (uniformOfFintype (Fin h → Vec q k)).map (fun cs => (s,cs)))
noncomputable def seed (setup : PMF S) : PMF (Seed q k h S) :=
  (aux setup).bind (fun y => (uniformOfFintype (Vec q k)).map (fun c => (y,c)))
def prev (mal : S → Vec q k) (y : Auxiliary q k h S) := mal y.1+∑ j,y.2 j
def coeff (y : Seed q k h S) : Dealers h → Vec q k
  | none => y.2
  | some i => y.1.2 i

variable (g : G) (x : Fin N → ZMod q) (L : Finset (Fin N)) (enum : Fin J ≃ Dealers h × Fin N)
variable (enc : S → Fin N → ZMod q → PMF Ct) (mal : S → Vec q k)
abbrev Test (S G Ct : Type) (k N h q : ℕ) :=
  S → (Fin k → G) → (Fin N → ZMod q) → (Dealers h → Proposal N k G Ct) → PMF Bool

def plain (y : Seed q k h S) (i : Fin J) := share (coeff y (enum i).1) (x (enum i).2)
def encryptAt (y : Seed q k h S) (i : Fin J) := enc y.1.1 (enum i).2
def replaceAt (i : Fin J) := decide ((enum i).2∉L)
def board (pub : Dealers h → Fin k → G) (ct : Fin J → Ct) (j : Dealers h) : Proposal N k G Ct :=
  ⟨fun i => ct (enum.symm (j,i)),pub j⟩
def observe (test : Test S G Ct k N h q) (y : Seed q k h S) (ct : Fin J → Ct) :=
  let total := y.2+prev mal y.1
  test y.1.1 (commit g total) (fun i => share total (x i)) (board enum (fun j => commit g (coeff y j)) ct)

noncomputable def real (setup : PMF S) (test : Test S G Ct k N h q) :=
  ThresholdDKGEncryptionHybrid.game (seed setup) (encryptAt enum enc) (replaceAt L enum) (plain x enum) 0
    (observe g x enum mal test) 0

def simPub (C : Fin k → G) (y : Auxiliary q k h S) : Dealers h → Fin k → G
  | none => fun j => C j / commit g (prev mal y) j
  | some i => commit g (y.2 i)

def simMsg (a : L → ZMod q) (y : Auxiliary q k h S) (i : Fin J) : ZMod q :=
  let j := (enum i).2
  if hj : j∈L then
    match (enum i).1 with
    | none => a ⟨j,hj⟩-share (prev mal y) (x j)
    | some d => share (y.2 d) (x j)
  else 0

noncomputable def simBoard (C : Fin k → G) (a : L → ZMod q) (y : Auxiliary q k h S) :=
  (pi (fun i => enc y.1 (enum i).2 (simMsg x L enum mal a y i))).map (board enum (simPub g mal C y))

noncomputable def ideal (setup : PMF S) (test : Test S G Ct k N h q) :=
  (uniformOfFintype (Vec q k)).bind fun total => (aux setup).bind fun y =>
    let C := commit g total
    let shares := fun i => share total (x i)
    (simBoard g x L enum enc mal C (fun j => shares j) y).bind (test y.1 C shares)

theorem endpoint (hg : g^q=1) (setup : PMF S) (test : Test S G Ct k N h q) :
    ThresholdDKGEncryptionHybrid.game (seed setup) (encryptAt enum enc) (replaceAt L enum) (plain x enum) 0
      (observe g x enum mal test) J = ideal g x L enum enc mal setup test := by
  unfold ThresholdDKGEncryptionHybrid.game seed ideal
  rw [PMF.bind_bind,PMF.bind_comm (uniformOfFintype (Vec q k)) (aux setup)]
  apply congrArg (PMF.bind (aux setup))
  funext y
  rw [PMF.bind_map]
  let U := uniformOfFintype (Vec q k)
  have shift : U.map (fun c => c+prev mal y)=U := uniformOfFintype_map_equiv (Equiv.addRight (prev mal y))
  change U.bind _=U.bind _
  conv_rhs => rw [←shift,PMF.bind_map]
  apply congrArg (PMF.bind U)
  funext c
  let y' : Seed q k h S := (y,c)
  let total := c+prev mal y
  let C := commit g total
  let a := fun j : L => share total (x j)
  have msg (i : Fin J) : ThresholdDKGEncryptionHybrid.slot (encryptAt enum enc) (replaceAt L enum) (plain x enum) 0 J y' i =
      enc y.1 (enum i).2 (simMsg x L enum mal a y i) := by
    by_cases hj : (enum i).2∈L
    · cases hd : (enum i).1 <;>
        simp [ThresholdDKGEncryptionHybrid.slot,encryptAt,replaceAt,plain,simMsg,coeff,y',a,total,hd,hj,i.isLt,
          share,add_mul,Finset.sum_add_distrib]
    · simp [ThresholdDKGEncryptionHybrid.slot,encryptAt,replaceAt,simMsg,y',hj,i.isLt]
  have pubs : (fun j => commit g (coeff y' j))=simPub g mal C y := by
    funext j l
    cases j with
    | some i => rfl
    | none =>
      have H := open_sum g hg (fun _ : Fin N => ()) x (fun _ a (_ : Unit) => a) L c (prev mal y) (fun _ => ())
      exact (congrArg (fun z => z.commitment l) H).symm
  change (pi _).bind (observe g x enum mal test y') =
    (simBoard g x L enum enc mal C a y).bind (test y.1 C (fun i => share total (x i)))
  rw [simBoard,PMF.bind_map,funext msg]
  apply congrArg (PMF.bind _)
  funext ct
  change test y.1 C _ (board enum _ ct)=test y.1 C _ (board enum _ ct)
  rw [pubs]

theorem security (hg : g^q=1) (setup : PMF S) (test : Test S G Ct k N h q) (ε : ℝ)
    (bound : ∀ i : Fin J,
      let E := ThresholdDKGEncryptionHybrid.embed (seed setup) (encryptAt enum enc) (replaceAt L enum)
        (plain x enum) 0 (observe g x enum mal test) i
      |(E false true).toReal-(E true true).toReal|≤ε) :
    |(real g x L enum enc mal setup test true).toReal-(ideal g x L enum enc mal setup test true).toReal|≤J*ε := by
  rw [← endpoint g x L enum enc mal hg setup test]
  exact ThresholdDKGEncryptionHybrid.loss _ _ _ _ _ _ ε bound

end Foundations.ThresholdDKGDistributedGame
