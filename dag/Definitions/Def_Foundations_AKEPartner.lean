import Definitions.Def_Foundations_Game

/-! # Effective session keys in the Boneh–Shoup AKE games
Section 21.9, pp. 887–893. The partner function sees the communication log.
A classification is vulnerable, fresh, or connected to a named prior instance.
The real key and effective key can differ. An invalid classification produces
the distinguished error outcome even when the actual key is the empty word.
-/
namespace Foundations.AKEPartner
open SigabaNeo Cslib
abbrev W := List Bool
abbrev Class := Option (Option ℕ)
def vulnerable : Class := none
def fresh : Class := some none
def connected (j : ℕ) : Class := some (some j)

structure Finish where
  sid : ℕ
  user : W
  peer : W
  right : Bool
  started : ℕ
  actual : W
  deriving DecidableEq

structure Record where
  inst : Finish
  cls : Class
  effective : Option W
  deriving DecidableEq

structure Exposure where
  honest : List W := []
  corrupt : List W := []
  compromised : List W := []
  accesses : List (W × ℕ) := []

abbrev Mode := Fin 3
def static : Mode := 0
def pfs : Mode := 1
def hsm : Mode := 2

def compatible (i j : Finish) : Bool :=
  i.peer==j.user && j.peer==i.user && i.right != j.right

def accessCount (e : Exposure) (u : W) := (e.accesses.filter (fun a => a.1==u)).length
def vulnerableCount (log : List Record) (u : W) :=
  (log.filter (fun r => r.cls==vulnerable && r.inst.peer==u)).length

def allowed (m : Mode) (e : Exposure) (log : List Record) (i : Finish) (now : ℕ) : Bool :=
  e.corrupt.contains i.peer || (m != static && e.compromised.contains i.peer) ||
    (m==hsm && e.honest.contains i.peer &&
      e.accesses.any (fun a => a.1==i.peer && decide (i.started≤a.2 ∧ a.2≤now)) &&
      decide (vulnerableCount log i.peer < accessCount e i.peer))

def linked (log : List Record) (j : ℕ) := log.any fun r => r.cls==connected j

def partnerKey (log : List Record) (i : Finish) (j : ℕ) : Option W := do
  let r ← log.find? (fun r => r.inst.sid==j)
  if compatible i r.inst && r.cls==fresh && !linked log j then r.effective else none

noncomputable def effective (K : PMF W) (m : Mode) (e : Exposure) (log : List Record)
    (i : Finish) (now : ℕ) (cls : Class) : PMF (Option W) :=
  match cls with
  | none => PMF.pure (if allowed m e log i now then some i.actual else none)
  | some none => if e.honest.contains i.peer || e.corrupt.contains i.peer then K.map some else PMF.pure none
  | some (some j) => PMF.pure (partnerKey log i j)

theorem fresh_registered (K : PMF W) (m : Mode) (e : Exposure) (log : List Record) (i : Finish)
    (now : ℕ) (h : i.peer∈e.honest ∨ i.peer∈e.corrupt) :
    effective K m e log i now fresh=K.map some := by
  rcases h with h|h <;> simp [effective,fresh,h]

theorem hsm_accounting (e : Exposure) (log : List Record) (i : Finish) (now : ℕ)
    (hc : i.peer∉e.corrupt) (hp : i.peer∉e.compromised) :
    allowed hsm e log i now=true ↔ i.peer∈e.honest ∧
      (∃ a∈e.accesses, a.1=i.peer ∧ i.started≤a.2 ∧ a.2≤now) ∧
      vulnerableCount log i.peer < accessCount e i.peer := by
  simp [allowed,hsm,static,hc,hp,and_assoc]

theorem second_connection (K : PMF W) (m : Mode) (e : Exposure) (log : List Record)
    (i : Finish) (now j : ℕ) (r : Record) (hr : r∈log) (hc : r.cls=connected j) :
    effective K m e log i now (connected j)=PMF.pure none := by
  have linked' : linked log j=true := List.any_eq_true.mpr ⟨r,hr,by simp [hc]⟩
  unfold effective connected partnerKey
  cases log.find? (fun r => r.inst.sid==j) <;> simp [linked']

theorem copy_fresh (K : PMF W) (m : Mode) (e : Exposure) (log : List Record)
    (i : Finish) (now j : ℕ) (r : Record)
    (hr : log.find? (fun a => a.inst.sid==j)=some r) (hc : compatible i r.inst=true)
    (hf : r.cls=fresh) (hl : linked log j=false) :
    effective K m e log i now (connected j)=PMF.pure r.effective := by
  simp [effective,connected,partnerKey,hr,hc,hf,hl]

end Foundations.AKEPartner
