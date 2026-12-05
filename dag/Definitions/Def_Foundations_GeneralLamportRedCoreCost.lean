import Definitions.Def_Foundations_GeneralLamportRedInline
import Definitions.Def_Foundations_GeneralLamportRedTable

/-! The installed simulation has linear dependence on attacker cost. The
remaining factor is polynomial in the signature resources, including the
code of the given encoder and one-way map, with a single pair of constants
for all planted positions and the unplanted table. -/
namespace Foundations.GeneralLamport.Native.RedCoreCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib GGMHM GlueP
open Yao.PrepWriter Cascade.PacketRoute ShamirRoot MerkleBounds MRoutine GGMRoutine
structure Arg where
  a : Config
  j : Option (Position.Idx a)
def sz (x : Arg) := x.a.resources.size
abbrev P := Poly sz

theorem v : P (fun x => x.a.v) := by
  apply linear;intro x;unfold sz Resources.size Config.resources;dsimp;omega

theorem w : P (fun x => x.a.p.outLen) := by
  apply linear;intro x;unfold sz Resources.size Config.resources;dsimp;omega

theorem n : P (fun x => x.a.ids.length) := by
  apply linear;intro x;unfold sz Resources.size Config.resources;dsimp;omega

theorem ep : P (fun x => x.a.E.cost) := by
  apply linear;intro x;unfold sz Resources.size Config.resources;dsimp;omega

theorem ow : P (fun x => (x.a.g.machine IterOneWay.Alg.eval).cost) := by
  apply linear;intro x;unfold sz Resources.size Config.resources;dsimp;omega

theorem pw : P (fun x => (Signature.paramsWord x.a.q).length) := by
  apply linear;intro x;unfold sz Resources.size Config.resources;dsimp;omega

theorem zero : P (fun x => x.a.m0.length) := by
  exact v.of_le (fun x => x.a.bounded _ x.a.m0_valid)

theorem owpw : P (fun x => (owWord x.a.level x.a.p.outLen).length) := by
  obtain ⟨c,d,h⟩ := Resources.owpw;exact ⟨c,d,fun x => h x.a.resources⟩

theorem Wbound : P (fun x => RedTable.width x.a) := by
  have hn := n;have hw := w;unfold RedTable.width;repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)

theorem pub : P (fun x => RedHandler.pubLimit x.a) := by
  have hp := pw;have hn := n;have hw := w;unfold RedHandler.pubLimit;repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)

theorem span : P (fun x => RedHandler.L x.a) := by
  have hp := pub;have hn := n;have hw := w;have hv := v;unfold RedHandler.L;repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)

theorem idx : P (fun x => (x.j.map Fin.val).getD 0) := by
  apply n.of_le;intro x;cases h : x.j with
  | none => simp
  | some j => simpa using j.isLt.le

theorem permits_bound (j : Option ℕ) : (RedHandler.permits j).bound ≤ j.getD 0+30 := by
  cases j <;> simp [RedHandler.permits,test,lit] <;> omega

theorem perm : P (fun x => (RedHandler.permits (x.j.map Fin.val)).bound) := by
  exact (idx.add (const 30)).of_le (fun x => permits_bound _)

theorem selectB : P (fun x => selectorCost x.a.p.outLen x.a.ids.length) := by
  have hw := w;have hn := n
  simp only [selectorCost,cap,step,pcount,pcount_mvL,pcount_dropL]
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)

theorem bits : P (fun x => (QueryLength.bits x.a).length) := by
  simpa only [QueryLength.bits,List.length_map,List.length_range] using v.add (const 1)

theorem op : P (fun x => (RedHandler.openState (RedHandler.L x.a) x.a).bound) := by
  have hv := v; have hL := span;have hm := zero;have hperm := perm;have hb := bits
  simp only [RedHandler.openState,route,RedHandler.admitted,QueryLength.writer,tuple,blank,test,lit,framed,field,slice,cat,List.length_cons,List.length_nil]
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)

theorem pr : P (fun x => (RedHandler.prepare (RedHandler.L x.a) x.a).bound) := by
  have hv := v; have hL := span;have hm := zero;have hperm := perm;have hb := bits
  simp only [RedHandler.prepare,route,RedHandler.admitted,QueryLength.writer,tuple,blank,test,lit,framed,field,slice,cat,List.length_cons,List.length_nil]
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)

theorem ch : P (fun x => (RedHandler.choose (RedHandler.L x.a) (x.j.map Fin.val)).bound) := by
  have hv := v; have hL := span;have hm := zero;have hperm := perm;have hb := bits
  simp only [RedHandler.choose,route,RedHandler.admitted,QueryLength.writer,tuple,blank,test,lit,framed,field,slice,cat,List.length_cons,List.length_nil]
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)

theorem fi : P (fun x => (RedHandler.finish (RedHandler.L x.a)).bound) := by
  have hv := v; have hL := span;have hm := zero;have hperm := perm;have hb := bits
  simp only [RedHandler.finish,route,RedHandler.admitted,QueryLength.writer,tuple,blank,test,lit,framed,field,slice,cat,List.length_cons,List.length_nil]
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)

theorem handlerB : P (fun x => (RedHandler.handler (RedHandler.L x.a) x.a (x.j.map Fin.val)).bound) := by
  have ho := op;have hp := pr;have hc := ch;have hf := fi;have he := ep;have hs := selectB;have hL := span
  simp only [RedHandler.handler,ShamirRoot.seq,first,RedHandler.enc,RedHandler.pick,Carry.onFirstFactor]
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)

theorem fetchB : P (fun x => (RedInline.fetch x.a).bound) := by
  have ho := op;have hL := span
  simp only [RedInline.fetch,ShamirRoot.seq,route,RedHandler.admitted,QueryLength.writer,tuple,blank,test,lit,framed,field,slice,cat,List.length_cons,List.length_nil]
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)

theorem local_cost (o : Fin 2) : P (fun x => (RedInline.localM x.a x.j o).cost) := by
  by_cases h : o=1
  · simpa only [RedInline.localM,if_pos h] using fetchB.of_le (fun x => (RedInline.fetch x.a).cost)
  · simpa only [RedInline.localM,if_neg h] using handlerB.of_le (fun x => (RedHandler.handler (RedHandler.L x.a) x.a (x.j.map Fin.val)).cost)

theorem power : P (fun x => 3^(RedInline.bank x.a x.j)) :=
  ((local_cost 0).add (local_cost 1)).of_le (fun x => by
    obtain h|h := le_total (RedInline.localM x.a x.j 0).tapes (RedInline.localM x.a x.j 1).tapes
    · rw [RedInline.bank,max_eq_right h];exact (pow_tapes_le' _).trans (Nat.le_add_left ..)
    · rw [RedInline.bank,max_eq_left h];exact (pow_tapes_le' _).trans (Nat.le_add_right ..))

theorem bank : P (fun x => RedInline.bank x.a x.j) :=
  power.of_le (fun x => (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left (by decide : 2≤3) _))

theorem paddedC (o : Fin 2) : P (fun x => (RedInline.padded x.a x.j o).cost) := by
  let M := fun x : Arg => RedInline.localM x.a x.j o
  have ht : P (fun x => (M x).time) := (local_cost o).of_le (fun x => (M x).time_le_cost)
  have hs : P (fun x => (M x).states) := (local_cost o).of_le (fun x => by
    have h : (M x).states≤(M x).descLen := by
      unfold Machine.descLen Machine.entryBits
      have := Nat.one_le_pow (M x).tapes 3 (by norm_num)
      nlinarith [Nat.zero_le (6*(M x).states*3^(M x).tapes*3^0)]
    exact h.trans (Nat.le_add_left ..))
  have hz := hs.of_le (fun x => MLoop.size_le_self (M x).states)
  have hp := power
  have hK := bank
  change P (fun x => (M x).time+6*(M x).states*3^(RedInline.bank x.a x.j)*3^0*
    (4+4*(RedInline.bank x.a x.j)+4*0+Nat.size 0+Nat.size (M x).states))
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)

theorem xx (o : Fin 2) : P (fun x => XX x.a.v (RedHandler.L x.a) (RedInline.padded x.a x.j o)) := by
  have ht := v;have he := span;have hm := paddedC o
  unfold XX;repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)

theorem time (o : Fin 2) : P (fun x => tT x.a.v (RedHandler.L x.a) (RedInline.padded x.a x.j o)) :=
  ((const 5703).mul ((xx o).pow 2)).of_le (fun _ => tT_le ..)

theorem clock : P (fun x => RedInline.clock x.a x.j) :=
  ((time 0).add (time 1)).of_le (fun _ => max_le (Nat.le_add_right ..) (Nat.le_add_left ..))

theorem states (o : Fin 2) : P (fun x => (RedInline.H x.a x.j o).states) :=
  ((const 3692).mul ((xx o).pow 2)).of_le (fun _ => states_routM_le ..)

noncomputable def factor (x : Arg) := initFactorP (RedInline.H x.a x.j) (RedInline.clock x.a x.j) 0
  (RedHandler.L x.a) 0 (RedHandler.L x.a)*QFetchU.factor 1 0 (RedHandler.pubLimit x.a)

theorem cost (x : Arg) (A : Machine 1) : (RedInline.machine x.a x.j A).cost≤factor x*A.cost := by
  apply (Machine.cost_inlineOracleInitP_le (QFetchU.machine [] (RedHandler.pubLimit x.a) A)
    (RedInline.H x.a x.j) [] (RedHandler.L x.a) (RedInline.clock x.a x.j) 0 (RedHandler.L x.a)).trans
  unfold factor;rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (QFetchU.machine_cost [] _ A)

theorem uniform : P factor := by
  let e := fun x : Arg => 2*2+2+(42+(RedInline.bank x.a x.j+RedInline.bank x.a x.j+1+2))
  let z := fun x : Arg => 1+∑ o,(9+(RedInline.H x.a x.j o).states)
  have he : P e := by have h := bank;unfold e;repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)
  have hpow : P (fun x => 3^e x) := by
    apply ((const (3^51)).mul (power.pow 2)).of_le
    intro x;have eq : e x=51+RedInline.bank x.a x.j*2 := by dsimp [e];omega
    rw [eq,pow_add,pow_mul]
  have hz : P z := by have h0 := states 0;have h1 := states 1;simp only [z,Fin.sum_univ_two];repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)
  have hsz := hz.of_le (fun x => MLoop.size_le_self (z x))
  have hd : P (fun x => linDescFactor (RedInline.H x.a x.j)) := by
    change P (fun x => 360*3^e x*(z x+4)*(4*e x+14+Nat.size (z x)));repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)
  have hc := clock;have hL := span;have hp := pub
  unfold factor initFactorP initFactor QFetchU.factor
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)

end Foundations.GeneralLamport.Native.RedCoreCost
