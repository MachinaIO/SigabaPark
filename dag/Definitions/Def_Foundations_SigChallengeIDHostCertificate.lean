import Definitions.Def_Foundations_SigChallengeIDHostFamily

/-! # Explicit cost of the assembled eight-port machine
All terms use public bounds, packet dimensions and the ID adversary cost.
-/
namespace Foundations.SigChallengeIDHostCertificate
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib MRoutine
open SigChallengeIDControlPorts (W)
open SigChallengeIDHostFamily
open RejectionForward (work)

def component (pw aw : W) (n L B : ℕ) :=
  let C := localCount pw aw n B
  let R := SigChallengeIDResponseCost.count n L B
  let S := SigChallengeIDResponsePort.bound n L B
  let M := SigChallengeIDFinishCost.limit n B
  let V := SigChallengeIDFinishCost.budget n B
  let F := SigChallengeIDDispatchCost.count n B+12*M+30
  let D := 80*(M+2)
  work C B + 60*C +
    (work R S+(max (queryTime n L) (work 1 S)+1)+work 5 S) + (60*(R+6)+13) +
    (work F V+(max (queryTime M 2) (work 1 V)+1)+work D V) + (60*(F+D+1)+13)

set_option maxHeartbeats 2500000 in
theorem ports (weak : Bool) (pw aw : W) (n L B : ℕ) (i : Fin 8) :
    let H := family weak pw aw n L B i
    H.time≤component pw aw n L B ∧ Fintype.card H.State≤component pw aw n L B := by
  let C := localCount pw aw n B
  let U := component pw aw n L B
  have loc (P : Prog 24) (hp : P∈[extend (SigChallengeIDProverOpenPort.program B),extend SigChallengeIDControlPorts.beginP,
      (SigChallengeIDVerifierOpenPort.program weak n (SigChallengeIDSharedOpenPorts.bound n B)).map SigChallengeIDPacketRetirement.lo,
      extend (SigChallengeIDControlPorts.selectP false pw B),extend (SigChallengeIDControlPorts.selectP true pw B),
      extend (setup weak aw B)]) :
      (localPort P B).time≤U ∧ Fintype.card (localPort P B).State≤U := by
    have law := local_components weak pw aw n B P hp
    have h := local_bounds P B C law.1 law.2
    dsimp [U,component,C] at *;omega
  have r := SigChallengeIDResponseCost.resources (0:Fin 2) n L B
  have f := SigChallengeIDFinishCost.resources (1:Fin 2) n B
  fin_cases i
  · exact loc (extend (SigChallengeIDProverOpenPort.program B)) (by simp)
  · exact ⟨r.1.trans (by dsimp [component];omega),r.2.trans (by dsimp [component];omega)⟩
  · exact loc (extend SigChallengeIDControlPorts.beginP) (by simp)
  · exact loc ((SigChallengeIDVerifierOpenPort.program weak n (SigChallengeIDSharedOpenPorts.bound n B)).map SigChallengeIDPacketRetirement.lo) (by simp)
  · exact ⟨f.1.trans (by dsimp [component];omega),f.2.trans (by dsimp [component];omega)⟩
  · exact loc (extend (SigChallengeIDControlPorts.selectP false pw B)) (by simp)
  · exact loc (extend (SigChallengeIDControlPorts.selectP true pw B)) (by simp)
  · exact loc (extend (setup weak aw B)) (by simp)

theorem cost (weak : Bool) (pw aw : W) (n L B R V N U : ℕ) (A : Machine 5) :
    (machine weak pw aw n L B R V N U A).cost ≤
      HashSignS.factK 8 2 (3^21+1)*(1+U+16*component pw aw n L B)^20*
      (4*(V+N+QFetchU.factor 5 0 R*A.cost+39)^7) := by
  let H := family weak pw aw n L B
  have ht := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (ports weak pw aw n L B i).1)
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (ports weak pw aw n L B i).2)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ht hs
  have cap : SigChallengeIDDispatchCost.units H U≤1+U+16*component pw aw n L B := by
    unfold SigChallengeIDDispatchCost.units H;omega
  exact (SigChallengeIDDispatchCost.host_cost A R V N H U).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap 20)))

end Foundations.SigChallengeIDHostCertificate
