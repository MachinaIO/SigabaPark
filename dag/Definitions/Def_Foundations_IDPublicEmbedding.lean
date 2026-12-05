import Definitions.Def_Foundations_IDRepeatedCoins
/-! # Public local verifier bank with one external four-channel oracle
Only the chosen slot and transcript requests talk to the external challenger.
The other verifier sessions run with the public key and empty private input. -/
namespace Foundations.IDRepeatedHost
open SigabaNeo Cslib
noncomputable def publicHost {r : ℕ} {S : Type} (O : Fin 4 × W → StateT S PMF W)
    (j : Fin r) (p : ID.Params) (I : Impl ID.sig) (vk : W) (q : Fin 4 × W)
    (s : Bool × Store r × S) : PMF (W × Bool × Store r × S) :=
  if q.1=0 then
    if s.1 then PMF.pure ([],s) else
      (O (0,q.2) s.2.2).map (fun a => (a.1,false,s.2.1,a.2))
  else if q.1=1 then
    (O (1,q.2) s.2.2).map fun a =>
      (a.1,true,Function.update (fun i => beginSlot (s.2.1 i)) j {},a.2)
  else if s.1 then
    match readSlot (r:=r) q.2 with
    | none => PMF.pure ([],s)
    | some (i,msg) =>
      let ch : Fin 6 := if q.1=2 then 4 else 5
      if i=j then (O (if q.1=2 then 2 else 3,msg) s.2.2).map fun a => (a.1,true,s.2.1,a.2)
      else (single p I vk [] ch msg (s.2.1 i)).map fun a =>
        (a.1,true,Function.update s.2.1 i a.2,s.2.2)
  else PMF.pure ([],s)

noncomputable def ordinary (p : ID.Params) (I : Impl ID.sig) (vk sk : W) (q : Fin 4 × W) :=
  ID.oracle p I ID.Attack.eavesdropping vk sk (ID.Attack.eavesdropping.channels.get q.1,q.2)
theorem public_eq {r : ℕ} (j : Fin r) (p : ID.Params) (I : Impl ID.sig) (vk sk : W) :
    publicHost (ordinary p I vk sk) j p I vk=embedded j p I vk sk := by
  funext q s
  unfold publicHost embedded
  split
  · split <;> rfl
  · split
    · rfl
    · split
      · cases eq : readSlot (r:=r) q.2 with
        | none => rfl
        | some a =>
          obtain ⟨i,msg⟩ := a
          dsimp only
          split
          · split <;> rfl
          · split <;> rfl
      · rfl
theorem public_coupling {r : ℕ} (j : Fin r) (p : ID.Params) (I : Impl ID.sig) (vk sk : W)
    (A : Machine 4) (input : W) :
    A.runWith (publicHost (ordinary p I vk sk) j p I vk) input (mark j (initial r))=
      (A.runWith (host p I vk sk) input (initial r)).map (fun a => (a.1,mark j a.2)) := by
  rw [public_eq,coupling]
end Foundations.IDRepeatedHost
