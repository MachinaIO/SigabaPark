import Definitions.Def_Foundations_SaltCollisionDriver
import Definitions.Def_Foundations_NonceTerminalCost
import Definitions.Def_Foundations_SaltedNativeCost

/-! # Whole-machine costs for the fixed-slot target adversary

The inliner pays for the physical exchange ports, the initial schedule tape,
the fixed public input and the terminal decoder. All parameters occur after
the two polynomial constants. -/
namespace Foundations.SaltCollisionCost
open SigabaNeo SaltCollisionDriver SaltCollisionPorts CSM TDFExchange
open MerkleBounds NonceRouteWorkspace
open SaltedTargetRelay (W)

set_option maxRecDepth 4096

noncomputable def closed (g : Setup) (A : Machine 1) (j : ℕ) (x : W) := (machine g A j).fixInput x

noncomputable def scale (g : Setup) := g.space+g.signer.time+g.T+1

theorem inlined (g : Setup) (A : Machine 1) (j : ℕ) :
    (machine g A j).cost ≤ ((RedJointCost.factorFor 1 1*(scale g)^20+2*(j+1))*
      ((2*(j+1)+2)*(2*(j+1)+3)))*A.cost := by
  let H := fun _ : Fin 1 => g.port
  let Y := scale g
  have hr : 1≤Y := by dsimp [Y,scale];omega
  have hn : nn g.work≤Y := by dsimp [Y,scale,Setup.space];omega
  have hp : g.first.cost≤Y := by dsimp [Y,scale,Setup.space];omega
  have hs : g.last.cost≤Y := by dsimp [Y,scale,Setup.space];omega
  have ht : g.port.time≤1000000*Y^2 ∧ Fintype.card g.port.State≤1000000*Y^2 :=
    RedJointCost.exchange g.work (ops:=1) 0 (padded g.first g.last) g.first g.last (pad_left ..) (pad_right ..)
      g.T g.p.keyLen g.space Y false hr hn (by dsimp [Y,scale];omega) (by dsimp [Y,scale];omega) hp hs
  have hk : 3^max g.first.tapes g.last.tapes≤Y := by
    rcases le_total g.first.tapes g.last.tapes with e|e
    · rw [max_eq_right e];exact (EtMR.pow_tapes_le _).trans hs
    · rw [max_eq_left e];exact (EtMR.pow_tapes_le _).trans hp
  have base := RedJointCost.factorFor_le H g.port.time g.signer.time Y hr hk (fun _ => ht.2) ht.1 (by dsimp [Y,scale];omega)
  have small : InlineFwd.fwdFactor0 H g.port.time g.signer.time 0 ≤ RedJointCost.factorFor 1 1*Y^20 := by
    apply le_trans _ base
    exact Nat.le_mul_of_pos_right _ (by decide : 0<InlineFwd.wsFactor 0)
  have L : (schedule j 0).length=j+1 := by simp [schedule]
  apply (InlineFwd.cost_fwdMachine_le ..).trans
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul
  · rw [L];change InlineFwd.fwdFactor0 H _ _ (j+1) ≤ RedJointCost.factorFor 1 1*Y^20+2*(j+1)
    unfold InlineFwd.fwdFactor0 at small ⊢;omega
  · rw [L];unfold InlineFwd.wsFactor
    have bound : (2*(j+1)+1).size≤2*(j+1)+1 := Nat.size_le.mpr Nat.lt_two_pow_self
    exact Nat.mul_le_mul_left _ (by omega)

structure Input where
  g : Setup
  A : Machine 1
  j : ℕ
  x : W
  F : Machine

noncomputable def size (a : Input) := a.g.size+(a.g.p.msgLens.toList.map (·+11)).sum+a.g.D.cost+
  Signature.cost a.g.s+a.A.cost+a.j+a.x.length+a.F.cost
abbrev P := Poly size

noncomputable def terminal (g : Setup) (A : Machine 1) (j : ℕ) (x : W) (F : Machine) :=
  let M := closed g A j x
  NonceTerminalMachine.machine M (NonceTerminalRoutines.core M F).time g.p.keyLen F

private theorem weightSeq {n : ℕ} (a b : Move n) :
    (a.seq b).block.weight=a.block.weight+b.block.weight := rfl
private theorem readWeight {n : ℕ} (o i : Fin 42) (h₁ h₂ h₃) :
    ((Move.read o i h₁ h₂ h₃ : Move n).block.weight)=8 := rfl
private theorem writeWeight {n : ℕ} (o i : Fin 42) (h) :
    ((Move.write o i h : Move n).block.weight)=5 := rfl
private theorem literalWeight {n : ℕ} (o : Fin 42) (w : List Bool) :
    ((Move.literal o w : Move n).block.weight)=1 := rfl
private theorem copyWeight {n : ℕ} (o i : Fin 42) :
    ((Move.copy o i : Move n).block.weight)=1 := rfl
private theorem chooseWeight {n : ℕ} (i : Fin 42) (a b : Move n) :
    (Move.choose i a b).block.weight=a.block.weight+b.block.weight+1 := rfl


theorem lastCost (g : Setup) : g.last.cost ≤
    LinearSigma.Generic.charge (16*(g.size+1)) (GGMHM.KM*(3*g.p.keyLen+2)^2) *
    (LinearSigma.Generic.charge g.size g.signer.cost * (routeK*(g.size+g.signer.time+1)^4)) := by
  let V := SaltedChosenSigner.machine g.b g.s g.mode g.size g.D
  let E := router (emit (g.size+V.time)).block
  have hE : E.cost≤routeK*(g.size+V.time+1)^4 := cost_router _ (by exact of_decide_eq_true rfl)
  have prep (n : ℕ) (sk : W) : (prepare n sk).block.weight≤100 := by
    simp only [prepare,weightSeq,readWeight,writeWeight,literalWeight,copyWeight,chooseWeight];decide
  have a := LinearSigma.Generic.cost_stage g.size V.cost (prepare g.size g.sk) V E
    (prep _ _) le_rfl
  have b := LinearSigma.Generic.cost_stage (16*(g.size+1)) _ (HashBidSalt.beginRoute _) (RevocationTree.Setup.bits g.p.keyLen)
    (after g.b g.s g.mode g.size g.D g.sk) (by exact of_decide_eq_true rfl) (RevocationTree.Setup.bits_cost g.p.keyLen)
  rw [g.signer_eq]
  exact b.trans (Nat.mul_le_mul_left _ (a.trans (Nat.mul_le_mul_left _ hE)))

theorem certificate : P (fun a => (terminal a.g a.A a.j a.x a.F).cost) := by
  have n : P (fun a => a.g.size) := linear fun a => by unfold size;omega
  have len : P (fun a => (a.g.p.msgLens.toList.map (·+11)).sum) := linear fun a => by unfold size;omega
  have dg : P (fun a => a.g.D.cost) := linear fun a => by unfold size;omega
  have sc : P (fun a => (a.g.s.machine Signature.Alg.sign).cost) := linear fun a => by unfold size Signature.cost Machine.cost;omega
  have aa : P (fun a => a.A.cost) := linear fun a => by unfold size;omega
  have atime : P (fun a => a.A.time) := aa.of_le fun a => by unfold Machine.cost;omega
  have ix : P (fun a => a.j) := linear fun a => by unfold size;omega
  have xx : P (fun a => a.x.length) := linear fun a => by unfold size;omega
  have k : P (fun a => a.g.p.keyLen) := n.of_le fun a => by unfold Setup.size Inputs.size;omega
  have du : P (fun a => (SaltedCommitTape.dummy a.g.p).length) := n.of_le fun a => by unfold Setup.size Inputs.size;omega
  have t : P (fun a => a.g.T) := n.of_le fun a => by unfold Setup.size Inputs.size;omega
  have sig : P (fun a => a.g.signer.cost) := by
    apply Poly.of_le _ (fun a : Input => a.g.signer_eq.symm ▸ SaltedChosenSigner.cost a.g.b a.g.s a.g.mode a.g.size a.g.D)
    try dsimp only
    unfold Carry.onFirstFactor cap RevocationTree.Call.singleCost
    repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul
  have stime : P (fun a => a.g.signer.time) := sig.of_le fun _ => GGMRoutine.time_le_cost' _
  have preC : P (fun a => a.g.first.cost) := by
    apply Poly.of_le _ (fun a : Input => (Machine.cost_andThenLin_le_mul ..).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (SaltedCommitTape.cost a.g.p a.g.size))
        (cost_router (bundle a.g.size).block (by exact of_decide_eq_true rfl))))
    unfold NonceSealTape.width
    repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul
  have postC : P (fun a => a.g.last.cost) := by
    apply Poly.of_le _ (fun a : Input => lastCost a.g)
    unfold LinearSigma.Generic.charge Carry.onFirstFactor cap
    repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul
  have space : P (fun a => a.g.space) := by
    unfold Setup.space Setup.work
    conv in (nn (carrier _)) => rw [width_eq]
    repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul
  have work : P (fun a => scale a.g) := by unfold scale;repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul
  have driver : P (fun a => (machine a.g a.A a.j).cost) := by
    apply Poly.of_le _ (fun a : Input => inlined a.g a.A a.j)
    repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul
  have fixed : P (fun a => (closed a.g a.A a.j a.x).cost) := by
    apply Poly.of_le _ (fun a : Input => (Machine.cost_fixInput_le (machine a.g a.A a.j) a.x).trans
      (Nat.mul_le_mul_right _ (show fixFactor a.x.length≤(a.x.length+2)*(a.x.length+3) from by
        unfold fixFactor;have : (a.x.length+2).size≤a.x.length+2 := Nat.size_le.mpr Nat.lt_two_pow_self
        apply Nat.mul_le_mul_left;omega)))
    repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul
  have fixedT : P (fun a => (closed a.g a.A a.j a.x).time) := fixed.of_le fun a => Nat.le_add_right (closed a.g a.A a.j a.x).time _
  have out : P (fun a => a.F.cost) := linear fun a => by unfold size;omega
  have outT : P (fun a => a.F.time) := out.of_le fun _ => GGMRoutine.time_le_cost' _
  let clock := fun a : Input => (NonceTerminalRoutines.core (closed a.g a.A a.j a.x) a.F).time
  have ck : P clock := by
    apply Poly.of_le _ (fun a : Input => (Nat.le_add_right _ _).trans ((OutQ.cost_outQuery_le ..).trans
      (Nat.mul_le_mul_left _ (ThresholdOracleClock.cost (closed a.g a.A a.j a.x)))))
    repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul
  have w : P (fun a => NonceTerminalRoutines.span (clock a) a.g.p.keyLen a.F) := by
    unfold NonceTerminalRoutines.span;repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul
  have mx : P (fun a => max a.g.p.keyLen a.F.time) := (k.add outT).of_le
    fun _ => max_le (Nat.le_add_right ..) (Nat.le_add_left ..)
  have budget : P (fun a => NonceTerminalCost.budget (clock a) a.g.p.keyLen a.F) := by
    simp only [NonceTerminalCost.budget,NonceSealTape.glueBudget,NonceTerminalLocal.localBudget,
      NonceTerminalLocal.rawCost,NonceSealTape.width]
    repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul
  apply Poly.of_le _ (fun a : Input => NonceTerminalCost.cost (closed a.g a.A a.j a.x) (clock a) a.g.p.keyLen a.F)
  repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul

theorem uniform : ∃ c e : ℕ, ∀ (g : Setup) (A : Machine 1) (j : ℕ) (x : W) (F : Machine),
    (terminal g A j x F).cost≤c*(size ⟨g,A,j,x,F⟩+1)^e := by
  obtain ⟨c,e,h⟩ := certificate
  exact ⟨c,e,fun g A j x F => h ⟨g,A,j,x,F⟩⟩
end Foundations.SaltCollisionCost
