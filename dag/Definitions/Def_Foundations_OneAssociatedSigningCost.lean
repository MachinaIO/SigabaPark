import Definitions.Def_Foundations_OneAssociatedSigningMachine
import Definitions.Def_Foundations_RejectionCIPublicCost

/-! Component-independent constants for the two-port to one-port MAC
inliner, charging admission, denial, the local cipher and host routing. -/
namespace Foundations.OneAssociatedSigningCost
open SigabaNeo Cslib Tape Tape.Prog HashSignS EtMR EtMM ElGamalM GlueP GGMHM MRoutine SchnorrIDR
open OneAssociatedGame (Params W)
def tests (ps : List LamportCanonU.Pattern) := (ps.map fun p => 5*p.length+8).sum
theorem scan (ps : List LamportCanonU.Pattern) : (OneAssociatedHostGate.scan ps).pcount≤tests ps+1 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have h := LamportCanonU.count_test p
    simp only [OneAssociatedHostGate.scan,pcount,Prog.nop,tests,List.map_cons,List.sum_cons] at *;omega
noncomputable def steps (p : Params) (T m lim : ℕ) :=
  8192*(tests (OneAssociatedAdmission.casesFor p)+tests (OneAssociatedDenial.casesFor p T)+T+m+lim+1)
noncomputable def work (p : Params) (T m lim S : ℕ) := steps p T m lim+T+S+16*(m+T+lim+2)+1
theorem counts (p : Params) (T n : ℕ) :
    let E := tests (OneAssociatedAdmission.casesFor p)
    let D := tests (OneAssociatedDenial.casesFor p T)
    (OneAssociatedGatedExchange.first p).pcount ≤ E+128 ∧
    (OneAssociatedGatedExchange.second n).pcount ≤ 64*(n+1)+128 ∧
    (OneAssociatedExchangeTape.finish n).pcount ≤ 512*(n+1)+128 ∧
    (OneAssociatedDenialPort.first p T).pcount ≤ D+32*(T+1)+128 := by
  intro E D
  have f := scan (OneAssociatedAdmission.casesFor p)
  have g := scan (OneAssociatedDenial.casesFor p T)
  have keep := pcount_keepP
  have k1 := keep [2,28,40];have k2 := keep [4,29,36];have k3 := keep [2];have k4 := keep [1,2]
  simp only [OneAssociatedGatedExchange.first,OneAssociatedHostGate.first,OneAssociatedGatedExchange.second,
    SaltedForwardViews.route,OneAssociatedExchangeTape.finish,OneAssociatedDenialPort.first,OneAssociatedDenialPort.reply,
    pcount,Prog.nop,pcount_rdL,pcount_frmL,DHM.pcount_emitW,pcount_putW,List.length_cons,List.length_nil,List.length_replicate]
  dsimp only [E,D]
  omega
theorem bounds (p : Params) (T lim S : ℕ) (M : Machine) (m : ℕ) (hm : M.cost≤ m) :
    let Y := work p T m lim S
    let H := OneAssociatedSigningInline.handlers p M T lim S
    (∀ i,Fintype.card (H i).State≤1000000*Y^2) ∧ (∑ i,(H i).time)≤1000000*Y^2 := by
  intro Y H
  let n := OneAssociatedExchange.N M lim
  let c := steps p T m lim
  have tm := M.time_le_cost.trans hm
  obtain ⟨f,g,h,k⟩ := counts p T n
  have f₁ : (OneAssociatedGatedExchange.first p).pcount≤c := by dsimp [c,steps];omega
  have g₁ : (OneAssociatedGatedExchange.second n).pcount≤c := by dsimp [c,steps,n,OneAssociatedExchange.N] at *;omega
  have h₁ : (OneAssociatedExchangeTape.finish n).pcount≤c := by dsimp [c,steps,n,OneAssociatedExchange.N] at *;omega
  have k₁ : (OneAssociatedDenialPort.first p T).pcount≤c := by dsimp [c,steps];omega
  obtain ⟨fl,_,gl,_⟩ := OneAssociatedGatedExchange.shapes p n
  have yes := gR_bounds M M le_rfl T n _ _ _ (OneAssociatedExchange.B M T n+S) c fl gl
    (OneAssociatedExchangeTape.shape n).1 f₁ g₁ h₁ (by dsimp [c,steps];omega)
  have no := gR_bounds M M le_rfl T 0 _ _ _ (T+S+M.time+2) c (OneAssociatedDenialPort.shape p T).1
    (lf_keepP [1,2]) (lf_keepP []) k₁ (by have := pcount_keepP [1,2];dsimp [c,steps];omega)
    (by have := pcount_keepP [];dsimp [c,steps];omega) (by dsimp [c,steps];omega)
  have cy : c≤Y := by dsimp [Y,work,c];omega
  have my : M.cost≤Y := by dsimp [Y,work];omega
  have ty : T≤Y := by dsimp [Y,work];omega
  have ny : n≤Y := by dsimp [Y,work,n,OneAssociatedExchange.N];omega
  have by₁ : OneAssociatedExchange.B M T n+S≤Y := by dsimp [Y,work,n,OneAssociatedExchange.B,OneAssociatedExchange.N];omega
  have by₂ : T+S+M.time+2≤Y := by dsimp [Y,work];omega
  have y : 1≤Y := by dsimp [Y,work];omega
  have sq := Nat.pow_le_pow_left my 2
  have calcTime (B N : ℕ) (bb : B≤Y) (nn : N≤Y) :
      3*T+30+7*N+4*(c*(2*(B+c)+5))+30*M.cost^2≤500000*Y^2 := by
    have hh := Nat.mul_le_mul cy (show 2*(B+c)+5≤4*Y+5 by omega)
    nlinarith [Nat.succ_le_succ (Nat.zero_le ((Y-1)^2))]
  have cs := yes.1
  have ds := no.1
  constructor
  · intro i
    fin_cases i <;> simp only [H,OneAssociatedSigningInline.handlers,Fin.isValue,ite_true,show (1:Fin 2)≠0 by decide,ite_false]
    · exact cs.trans (by nlinarith)
    · exact ds.trans (by nlinarith)
  · rw [Fin.sum_univ_two]
    exact (Nat.add_le_add (yes.2.trans (calcTime _ n by₁ ny)) (no.2.trans (calcTime _ 0 by₂ (Nat.zero_le _)))).trans_eq (by ring)
theorem inline (p : Params) (E : Impl Cipher.sig) (ke : W) (b : Bool) (A : Machine 2) (lim m : ℕ)
    (hm : OneAssociatedChoice.overhead (OneAssociatedSigningInline.base A p E ke) (E.machine Cipher.Alg.enc).cost≤ m) :
    let S := OneAssociatedSigningInline.span (OneAssociatedSigningInline.base A p E ke) lim
    (OneAssociatedSigningInline.machine A p E ke b lim).cost ≤ CSM.RedJointCost.factorFor 2 1*(work p A.time m lim S)^20*A.cost := by
  intro S
  let M := OneAssociatedChoice.core (OneAssociatedSigningInline.base A p E ke) b p.cipher E ke
  let H := OneAssociatedSigningInline.handlers p M A.time lim S
  let Y := work p A.time m lim S
  have bound : M.cost≤ m := (OneAssociatedChoice.cost ..).trans hm
  obtain ⟨states,time⟩ := bounds p A.time lim S M m bound
  have cap := CSM.RedJointCost.factorFor_le (k:=M.tapes) H (∑ i,(H i).time) S Y (by dsimp [Y,work];omega)
    ((pow_tapes_le M).trans (bound.trans (by dsimp [Y,work];omega))) states time (by dsimp [Y,work];omega)
  exact (InlineFwd.cost_fwdMachine_le H A [] _ _).trans (Nat.mul_le_mul_right _ cap)
end Foundations.OneAssociatedSigningCost
