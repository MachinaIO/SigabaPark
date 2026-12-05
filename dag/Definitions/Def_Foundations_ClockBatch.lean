import Definitions.Def_Foundations_ClockToken
import Definitions.Def_Foundations_SlotEnumeration
/-! Boneh–Shoup §18.5.1. Candidate times are computed from the binary timestamp at runtime. The output stage sees all PRF replies as a framed tuple in descending slot order, including repeats when the window overlaps the epoch. -/
namespace Foundations.ClockBatch
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Turing MultiTapeTM GlueP GGMHM ElGamalM
open RevocationTree.SenderPrep (arg emit emit_cf emit_lf emit_law)
abbrev Word := List Bool
def pack (pw : Word) (d N : ℕ) : ℕ → Prog 42
  | 0 => Prog.nop 41
  | n+1 => .prim (.copy 4 10) ⨾ putW 5 [] ⨾ mvL 5 38 d ⨾ emit pw N ⨾ pack pw d N n
theorem shape (pw : Word) (d N n : ℕ) : (pack pw d N n).LoopFree ∧ (pack pw d N n).CoinFree := by
  induction n with
  | zero => exact ⟨trivial,rfl⟩
  | succ n ih =>
    refine ⟨⟨trivial,loopFree_putW ..,lf_mvL ..,emit_lf ..,ih.1⟩,?_⟩
    exact SchnorrM.SchnorrImpl.cf_seq rfl (SchnorrM.SchnorrImpl.cf_seq (coinFree_putW ..)
      (SchnorrM.SchnorrImpl.cf_seq (cf_mvL ..) (SchnorrM.SchnorrImpl.cf_seq (emit_cf ..) ih.2)))
theorem pack_law (pw : Word) (d N : ℕ) (xs : List Word) (s : Store 42)
    (input : s 38=xs.flatten) (clean : s 7=[]) (width : ∀ x∈xs,x.length=d)
    (cap : ∀ x∈xs,(arg pw (s 10) x).length≤N) :
    run (pack pw d N xs.length) s 41=s 41 ++ encodeTuple (xs.map (arg pw (s 10))) := by
  induction xs generalizing s with
  | nil => simp [pack,run_nop,encodeTuple_nil]
  | cons x xs ih =>
    have wd := width x (.head _)
    let u : Store 42 := Function.update (Function.update (Function.update s 4 (s 10)) 5 x) 38 xs.flatten
    have prep : run (mvL 5 38 d) (run (putW 5 []) (run (.prim (.copy 4 10)) s))=u := by
      simp [run_mvL (show (5:Fin 42)≠38 by decide),run_putW,run_prim,Prim.apply,input,←wd,u]
    have e := emit_law pw N u (by simp [u,clean]) (by simpa [u] using cap x (.head _))
    obtain ⟨c,k,r,out⟩ := e
    rw [List.length_cons,pack,run_seq,run_seq,run_seq,run_seq,prep,ih _ (by simpa [u] using r) c
      (fun y hy => width y (.tail _ hy)) (by rw [k];exact fun y hy => cap y (.tail _ hy)),out,k]
    simp [u,encodeTuple_cons,List.append_assoc]

def lim (pw : Word) (d κ n : ℕ) := 2*(pw.length+d+κ+n*d)+4
noncomputable def prep (pw : Word) (d κ n : ℕ) :=
  parseM [9,10] (.prim (.copy 38 9) ⨾ pack pw d (lim pw d κ n) n) (lim pw d κ n) (lim pw d κ n)
theorem prep_run (pw k : Word) (d κ : ℕ) (xs : List Word) (hk : k.length=κ) (hw : ∀ x∈xs,x.length=d) :
    (prep pw d κ xs.length).run (frame xs.flatten ++ frame k) =
      PMF.pure (encodeTuple (xs.map (arg pw k))) := by
  have fl : xs.flatten.length=xs.length*d := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih (fun y hy => hw y (.tail _ hy)),hw x (.head _),Nat.succ_mul];omega
  let N := lim pw d κ xs.length
  have room : (encodeTuple [xs.flatten,k]).length≤N := by simp [N,lim,encodeTuple_cons,encodeTuple_nil,fl,hk];omega
  have args : ∀ x∈xs,(arg pw k x).length≤N := by
    intro x hx;simp [arg,encodeTuple_cons,encodeTuple_nil,N,lim,hk,hw x hx];omega
  rw [show frame xs.flatten ++ frame k=encodeTuple [xs.flatten,k] by simp [encodeTuple_cons,encodeTuple_nil]]
  rw [prep,run_parseM _ (by unfold Reserved;decide) _ (show (.prim (.copy 38 9) ⨾ pack pw d N xs.length).LoopFree from ⟨trivial,(shape ..).1⟩) (SchnorrM.SchnorrImpl.cf_seq rfl (shape ..).2) _ _
    [xs.flatten,k] rfl (by simp [N,lim,fl,hk];omega) room,run_seq,run_prim,pack_law _ _ _ _ _ (by simp [Prim.apply,ld,updApp]) (by simp [Prim.apply,ld,updApp]) hw
      (by simpa [Prim.apply,ld,updApp] using args)]
  simp [Prim.apply,ld,updApp]

def count (c : ℕ) := 2*c+1
def points (d i c : ℕ) := (SlotEnumeration.slots (i+c) (count c)).map (toBits d)
theorem slots_len (i n : ℕ) : (SlotEnumeration.slots i n).length=n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [SlotEnumeration.slots,ih]
theorem points_len (d i c : ℕ) : (points d i c).length=count c := by simp [points,slots_len]
theorem points_width (d i c : ℕ) : ∀ x∈points d i c,x.length=d := by
  intro x hx;obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx;simp
def slotCap (p : PRF.Params) := 2*p.inLen+2*p.keyLen+2
noncomputable def F (p : PRF.Params) (I : Impl PRF.sig) (c : ℕ) :=
  (PRFOutputBlocks.Generator.evaluator I).time+lim (PRF.paramsWord p) p.inLen p.keyLen (count c)
noncomputable def responders (p : PRF.Params) (I : Impl PRF.sig) (c : ℕ) (Q : Machine) :=
  RevocationTree.Batch.machine (PRFOutputBlocks.Generator.evaluator I) Q (F p I c) (count c) 0
noncomputable def machine (w : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (c : ℕ) (Q : Machine) :=
  (ClockToken.slotM w p.keyLen).andThenLin
    ((Carry.onFirst (SlotEnumeration.machine p.inLen c) (slotCap p)).andThenLin
      ((prep (PRF.paramsWord p) p.inLen p.keyLen (count c)).andThenLin (responders p I c Q)))
theorem law (w : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (c : ℕ) (Q : Machine)
    (t : ℕ) (k : Word) (hk : k.length=p.keyLen) (d : ShamirQuotient.K w=p.inLen)
    (clock : t<2^w) (period : 30<2^w) (nowrap : ClockOTP.slot t+c<2^p.inLen) :
    let xs := points p.inLen (ClockOTP.slot t) c
    (machine w p I c Q).run (toBits w t ++ k) =
      (RevocationTree.Batch.allCalls (PRFOutputBlocks.Generator.evaluator I)
        (xs.map (arg (PRF.paramsWord p) k))).bind (fun vs => Q.run (encodeTuple vs)) := by
  let xs := points p.inLen (ClockOTP.slot t) c
  let calls := xs.map (arg (PRF.paramsWord p) k)
  have len := points_len p.inLen (ClockOTP.slot t) c
  have E : SlotEnumeration.words p.inLen (ClockOTP.slot t+c) (2*c+1)=xs.flatten := by
    simp [xs,points,count,SlotEnumeration.encode,List.flatMap_def]
  have prepare := prep_run (PRF.paramsWord p) k p.inLen p.keyLen xs hk (points_width p.inLen (ClockOTP.slot t) c)
  rw [show xs.length=count c from len] at prepare
  simp only [machine,Machine.run_andThenLin,ClockToken.slot_run w _ t k hk clock period,PMF.pure_bind,d]
  rw [Carry.run_onFirst _ _ _ _ (by simp [slotCap,hk];omega),SlotEnumeration.run_machine _ _ _ nowrap,PMF.pure_map,E,PMF.pure_bind,Machine.run_andThenLin,prepare,PMF.pure_bind]
  have fixed : calls.length=count c := by simp [calls,xs,points_len]
  have cap : ∀ x∈calls++[],x.length≤F p I c := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (by simpa [calls] using hx : x∈xs.map _)
    have yw := points_width p.inLen (ClockOTP.slot t) c y hy
    simp [F,lim,arg,encodeTuple_cons,encodeTuple_nil,hk,yw];omega
  simpa [responders,fixed] using RevocationTree.Batch.run_machine (PRFOutputBlocks.Generator.evaluator I) Q (F p I c) calls []
    (by simp [F]) cap

def prepCost (pw : Word) (d κ n : ℕ) :=
  let N := lim pw d κ n
  GGMHM.KM*(N+(parseP [9,10] (.prim (.copy 38 9) ⨾ pack pw d N n) N).pcount+1)^2
noncomputable def bound (w : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (c : ℕ) (Q : Machine) :=
  let n := count c
  let f := F p I c
  let batch := MLoop.loopC (RevocationTree.Batch.rotate (RevocationTree.Batch.capacity f (n+0))) Q
    (RevocationTree.Batch.capacity f (n+0)) n * (PRFOutputBlocks.Generator.evaluator I).cost^6
  500000*ClockToken.slotBound w p.keyLen *
    (500000*(Carry.onFirstFactor (slotCap p)*SlotEnumeration.bound p.inLen c)*
      (500000*prepCost (PRF.paramsWord p) p.inLen p.keyLen n*batch))
theorem cost (w : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (c : ℕ) (Q : Machine) :
    (machine w p I c Q).cost ≤ bound w p I c Q := by
  apply (Machine.cost_andThenLin_le_mul ..).trans
  apply Nat.mul_le_mul (Nat.mul_le_mul_left _ (ClockToken.slot_cost ..))
  apply (Machine.cost_andThenLin_le_mul ..).trans
  apply Nat.mul_le_mul (Nat.mul_le_mul_left _ ((Carry.cost_onFirst_le ..).trans
    (Nat.mul_le_mul_left _ (SlotEnumeration.cost ..))))
  apply (Machine.cost_andThenLin_le_mul ..).trans
  apply Nat.mul_le_mul _ (RevocationTree.Batch.machine_cost ..)
  apply Nat.mul_le_mul_left
  apply cost_pM_le
  apply lf_parseP
  exact ⟨trivial,(shape ..).1⟩
end Foundations.ClockBatch
