import Definitions.Def_Foundations_SigChallengeIDHostExecution

/-! # Charging total initialization and the nonempty initial store in the complete host -/
namespace Foundations.SigChallengeIDInitializedCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib
open SigChallengeIDHostState
open SigChallengeIDControlPorts (W)
open SigChallengeIDHostDriver (driver)
open SigChallengeIDPhysicalHost (family)
open SigChallengeIDHostFamily (localPort)
open RejectionForward (work)

def unitBound (pw : W) (n L B : ℕ) :=
  SigChallengeIDHostCertificate.component pw [] n L B+work (40*(B+2)) B+60*(40*(B+2))
theorem ports (weak : Bool) (pw : W) (n L B : ℕ) (i : Fin 8) :
    let H := family weak pw n L B i
    H.time≤unitBound pw n L B ∧ Fintype.card H.State≤unitBound pw n L B := by
  intro H
  by_cases hi : i=7
  · have f := SigChallengeIDBootstrap.resources weak B
    have m := SigChallengeIDHostFamily.mapped SigChallengeIDPacketRetirement.lo (SigChallengeIDBootstrap.setup weak B)
    have h := SigChallengeIDHostFamily.local_bounds _ B (40*(B+2)) (m.1.mpr f.1) (m.2.trans_le f.2.2)
    simp only [H,family,hi,ite_true]
    exact ⟨h.1.trans (by unfold unitBound;omega),h.2.trans (by unfold unitBound;omega)⟩
  · have h := SigChallengeIDHostCertificate.ports weak pw [] n L B i
    simp only [H,family,hi,ite_false]
    exact ⟨h.1.trans (by unfold unitBound;omega),h.2.trans (by unfold unitBound;omega)⟩

theorem cost (weak : Bool) (pw : W) (n L R V N : ℕ) (A : Machine 5) :
    let T := (driver A R V N).time
    let Y := 1+outputCap pw T n L+16*unitBound pw n L (packetCap T n)
    (SigChallengeIDHostExecution.machine weak pw n L R V N A).cost≤
      HashSignS.factK 8 2 (3^21+8)*Y^20*(4*(V+N+QFetchU.factor 5 0 R*A.cost+39)^7) := by
  intro T Y
  let H := family weak pw n L (packetCap T n)
  have ht := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (ports weak pw n L (packetCap T n) i).1)
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (ports weak pw n L (packetCap T n) i).2)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ht hs
  have hy : 1≤Y := by dsimp [Y];omega
  have big : Y≤(3^21+8)*Y^4 := (Nat.le_self_pow (by decide) _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have f := HashSignS.factor_gen H _ (outputCap pw T n L) 8 (3^21+8) Y hy
    ((show _≤Y by dsimp [H,Y];omega).trans big)
    ((show (∑ i,(H i).time)≤Y by dsimp [H,Y];omega).trans big)
    ((show _≤Y by dsimp [Y];omega).trans big) (by decide)
    (by have := Nat.one_le_pow 4 Y hy;nlinarith)
  exact (InlineFwd.cost_fwdMachine_le H (driver A R V N) (enc (initial [])) _ _).trans
    (Nat.mul_le_mul f (SigChallengeIDHostDriver.cost ..))

end Foundations.SigChallengeIDInitializedCost
