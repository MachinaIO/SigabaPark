import Definitions.Def_Foundations_FSCCAPublicReplay
import Definitions.Def_Foundations_FSElGamalBatch
import Definitions.Def_Foundations_CPACipher

/-! # Response selection for signed ElGamal parallel-CCA replays
The input is the complete captured batch. Selection checks the proof under the
saved challenge and binds the public key, both ciphertext components, and the
commitment to the saved address. Schnorr uniqueness covers repeated addresses
and rules out another accepted ciphertext at the challenge address. -/
namespace Foundations.FSElGamalResponse
open Cslib SigabaNeo ROM SigmaProtocol DLog SchnorrM.SchnorrImpl FiatShamirROMProgramming
open SigabaNeo.Lattices.Algo

def address (u v e t : Word) := coordinate (encodeTuple [u,v,e]) t
def packet (v e t z : Word) := encodeTuple [v,e,encodeTuple [t,z]]

theorem address_inj {u v e t u' v' e' t' : Word} (h : address u v e t=address u' v' e' t') :
    u=u' ∧ v=v' ∧ e=e' ∧ t=t' := by
  obtain ⟨h1,h2⟩ := (by simpa [address,coordinate] using encodeTuple_injective h :
    encodeTuple [u,v,e]=encodeTuple [u',v',e'] ∧ t=t')
  simpa [and_assoc,h2] using encodeTuple_injective h1

def checks (P : ZpParams) (v t c z : Word) := decide
  (t.length=P.width ∧ z.length=Sw P ∧ val z<P.q ∧ val t<P.p ∧
    P.g^val z%P.p=val t*(val v)^val c%P.p)

noncomputable def single (P : ZpParams) (u q c w : Word) : Option Word := do
  let [v,e,π] ← decodeArgs 3 w | none
  let [t,z] ← decodeArgs 2 π | none
  if address u v e t=q ∧ checks P v t c z then some z else none

noncomputable def select (P : ZpParams) (u q c : Word) (xs : List Word) :=
  xs.findSome? (single P u q c)

variable (P : ZpParams) (hv : P.Valid) (p : SigmaProtocol.Params) (coins : ℕ) (cap : 2^p.chalLen ≤ P.q)

include hv cap

theorem check (v : Schnorr.Stmt P) (t c z : Word) (hc : IsChal p c) :
    checks P ((Schnorr.rel P).encY v) t c z=true ↔
    Accepting (R:=Schnorr.rel P) p (impl P p coins) v t c z := by
  rw [(laws p coins hv cap).verify v t c z hc]
  have eq : val ((Schnorr.rel P).encY v)=v.val := val_grp v.2.1
  simp only [checks,decide_eq_true_eq,eq]
  constructor
  · rintro ⟨ht,hz,h⟩; exact (acc_iff hv v t c z ht hz).mpr h
  · intro a; obtain ⟨ht,hz⟩ := acc_len a
    exact ⟨ht,hz,(acc_iff hv v t c z ht hz).mp a⟩

theorem unique (v : Schnorr.Stmt P) (t c z z' : Word) (hc : IsChal p c)
    (first : Accepting (R:=Schnorr.rel P) p (impl P p coins) v t c z)
    (second : Accepting (R:=Schnorr.rel P) p (impl P p coins) v t c z') : z=z' := by
  rw [(laws p coins hv cap).verify v t c z hc] at first
  rw [(laws p coins hv cap).verify v t c z' hc] at second
  obtain ⟨a,b,ha,hb,rfl,rfl,h⟩ := first
  obtain ⟨a',b',ha',hb',rfl,bt,h'⟩ := second
  obtain rfl := Schnorr.grp_inj P hb hb' bt
  have eq := (Schnorr.gen_pow_eq_iff hv a a').mp (h.trans h'.symm)
  rw [ZMod.natCast_eq_natCast_iff'] at eq
  exact congrArg (Schnorr.sc P) (by simpa [Nat.ModEq,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt ha'] using eq)

theorem single_sound (u : Word) (v : Schnorr.Stmt P) (e t c w z : Word) (hc : IsChal p c)
    (hit : single P u (address u ((Schnorr.rel P).encY v) e t) c w=some z) :
    Accepting (R:=Schnorr.rel P) p (impl P p coins) v t c z := by
  unfold single at hit
  cases hw : decodeArgs 3 w with
  | none => simp [hw] at hit
  | some xs =>
    rcases xs with _ | ⟨v',_ | ⟨e',_ | ⟨π,_ | ⟨a,l⟩⟩⟩⟩ <;> simp [hw] at hit
    cases ht : decodeArgs 2 π with
    | none => simp [ht] at hit
    | some ys =>
      rcases ys with _ | ⟨t',_ | ⟨z',_ | ⟨a,l⟩⟩⟩ <;> simp [ht] at hit
      obtain ⟨⟨addr,valid⟩,rfl⟩ := hit
      obtain ⟨_,rfl,rfl,rfl⟩ := address_inj addr
      exact (check P hv p coins cap v _ _ _ hc).mp valid

theorem selects (u : Word) (v : Schnorr.Stmt P) (e t c z : Word) (xs : List Word)
    (hc : IsChal p c) (acc : Accepting (R:=Schnorr.rel P) p (impl P p coins) v t c z)
    (mem : packet ((Schnorr.rel P).encY v) e t z ∈ xs) :
    select P u (address u ((Schnorr.rel P).encY v) e t) c xs=some z := by
  let vword := (Schnorr.rel P).encY v
  have h1 := CPACipher.decodeArgs_encodeTuple [vword,e,encodeTuple [t,z]]
  have h2 := CPACipher.decodeArgs_encodeTuple [t,z]
  have hit : single P u (address u vword e t) c (packet vword e t z)=some z := by
    simp only [List.length_cons,List.length_nil,Nat.reduceAdd] at h1 h2
    simp [single,packet,h1,h2,vword,(check P hv p coins cap v t c z hc).mpr acc]
  unfold select
  cases hr : xs.findSome? (single P u (address u vword e t) c) with
  | none => exact False.elim (by have := List.findSome?_eq_none_iff.mp hr _ mem; rw [hit] at this; contradiction)
  | some a =>
    obtain ⟨w,_,hw⟩ := List.exists_of_findSome?_eq_some hr
    have eq := unique P hv p coins cap v t c a z hc (single_sound P hv p coins cap u v e t c w a hc hw) acc
    simpa [vword,eq] using hr

theorem different_point (u : Word) (v v' : Schnorr.Stmt P) (e t z e' t' z' c : Word)
    (hc : IsChal p c)
    (first : Accepting (R:=Schnorr.rel P) p (impl P p coins) v t c z)
    (second : Accepting (R:=Schnorr.rel P) p (impl P p coins) v' t' c z')
    (legal : packet ((Schnorr.rel P).encY v) e t z ≠ packet ((Schnorr.rel P).encY v') e' t' z') :
    address u ((Schnorr.rel P).encY v) e t ≠ address u ((Schnorr.rel P).encY v') e' t' := by
  intro addr
  obtain ⟨_,eq,rfl,rfl⟩ := address_inj addr
  obtain rfl := (Schnorr.rel P).encY.injective eq
  exact legal (by rw [unique P hv p coins cap _ _ _ _ _ hc first second])

end Foundations.FSElGamalResponse
