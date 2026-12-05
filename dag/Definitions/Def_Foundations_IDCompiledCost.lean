import Definitions.Def_Foundations_IDCompiledPass
import Definitions.Def_Foundations_Merkle_ProgramBounds
/-! # Uniform cost of the closed repeated-session pass
The size charges source code, clock, challenge count, challenge width and
serialized input capacity. The inliner reserves a fixed number of copies of
each routine's tape bank. -/
set_option maxHeartbeats 1200000
namespace Foundations.IDCompiledCost
open SigabaNeo SigabaNeo.Inline SigabaNeo.Tape.Prog Cslib GGMHM GlueP
open Yao.PrepWriter Cascade.PacketRoute ShamirRoot MerkleBounds MRoutine GGMRoutine
open IDBankRouting
structure Arg where
  A : Machine 1
  N : ℕ
  r : ℕ
  h : ℕ
def size (x : Arg) := x.A.cost+x.N+x.r+x.h
abbrev P := Poly size
noncomputable abbrev replay (x : Arg) := IDReplayNative.machine x.A x.N
noncomputable abbrev v (x : Arg) := IDBankInstall.V (replay x) x.N
noncomputable abbrev L (x : Arg) := cap x.N (v x) x.r x.h
theorem pn : P Arg.N := linear (by intro x;unfold size;omega)
theorem pr : P Arg.r := linear (by intro x;unfold size;omega)
theorem ph : P Arg.h := linear (by intro x;unfold size;omega)
theorem pa : P (fun x => (replay x).cost) := by
  obtain ⟨K,d,hh⟩ := IDReplayNative.uniform
  exact ⟨K,d,fun x => (hh x.A x.N).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold size;omega) _))⟩
theorem fetchFactor : P (fun x => QFetchU.factor 1 0 x.N) := by
  have hn := pn;unfold QFetchU.factor;repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)
theorem pv : P v := by
  apply (pa.add (const 1)).of_le
  intro x
  change ([] : List Bool).length+((replay x).time+1)≤(replay x).cost+1
  simp only [List.length_nil,Nat.zero_add]
  unfold Machine.cost
  omega
theorem span : P L := by
  have n := pn;have h := ph;have r := pr;have t := pv;unfold L cap;repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)
theorem base : P (fun x => (leaf (L x) x.h).bound) :=
  ((const GGMHM.KM).mul (((const 200).mul (span.add (const 1))).pow 2)).of_le
    (fun x => IDChallengeBankTape.cost _ _ (by unfold L cap;omega))
theorem expandCost : P (fun x => (IDBankRouting.expand (L x)).bound) := by
  have h := span
  simp only [IDBankRouting.expand,route,cat,blank,tuple,framed,field,slice,List.length_cons,List.length_nil]
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)
theorem fetchCost : P (fun x => (IDBankRouting.fetch (L x)).bound) := by
  have h := span
  simp only [IDBankRouting.fetch,route,cat,blank,tuple,framed,field,slice,List.length_cons,List.length_nil]
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)
theorem prepCost : P (fun x => (IDBankRouting.prep (L x)).bound) := by
  have h := span
  simp only [IDBankRouting.prep,route,cat,blank,tuple,framed,field,slice,List.length_cons,List.length_nil]
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)
theorem mergeCost : P (fun x => (IDBankRouting.merge (L x)).bound) := by
  have h := span
  simp only [IDBankRouting.merge,route,cat,blank,tuple,framed,field,slice,List.length_cons,List.length_nil]
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)
theorem packCost : P (fun x => (IDBankRouting.pack (L x)).bound) := by
  have h := span
  simp only [IDBankRouting.pack,route,cat,blank,tuple,framed,field,slice,List.length_cons,List.length_nil]
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)

noncomputable abbrev localM (x : Arg) (o : Fin 2) := (localStage (L x) x.h o).M
noncomputable abbrev k (x : Arg) := IDBankInstall.tapes (L x) x.h
noncomputable abbrev padded (x : Arg) (o : Fin 2) := IDBankInstall.padded (L x) x.h o
noncomputable abbrev H (x : Arg) := IDBankInstall.routines (v x) (L x) x.h
noncomputable abbrev budget (x : Arg) := IDBankInstall.budget (v x) (L x) x.h
theorem local_cost (o : Fin 2) : P (fun x => (localM x o).cost) := by
  have u := expandCost;have f := fetchCost;have m := mergeCost;have z := packCost;have p := prepCost;have c := base;have l := span
  suffices P (fun x => (localStage (L x) x.h o).bound) from this.of_le (fun _ => Stage.cost _)
  by_cases eq : o=1 <;> simp only [localStage,eq,ite_true,ite_false,ShamirRoot.seq,first,Carry.onFirstFactor]
  all_goals repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)
theorem power : P (fun x => 3^(k x)) :=
  ((local_cost 0).add (local_cost 1)).of_le (fun x => by
    obtain h|h := le_total (localM x 0).tapes (localM x 1).tapes
    · rw [k,IDBankInstall.tapes,max_eq_right h];exact (pow_tapes_le' _).trans (Nat.le_add_left ..)
    · rw [k,IDBankInstall.tapes,max_eq_left h];exact (pow_tapes_le' _).trans (Nat.le_add_right ..))

theorem bank : P (fun x => k x) :=
  power.of_le (fun x => (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left (by decide : 2≤3) _))

theorem paddedC (o : Fin 2) : P (fun x => (padded x o).cost) := by
  let M := fun x : Arg => localM x o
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
  change P (fun x => (M x).time+6*(M x).states*3^(k x)*3^0*
    (4+4*(k x)+4*0+Nat.size 0+Nat.size (M x).states))
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)

theorem xx (o : Fin 2) : P (fun x => XX (v x) (L x) (padded x o)) := by
  have ht := pv;have he := span;have hm := paddedC o
  unfold XX;repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)

theorem time (o : Fin 2) : P (fun x => tT (v x) (L x) (padded x o)) :=
  ((const 5703).mul ((xx o).pow 2)).of_le (fun _ => tT_le ..)

theorem clockB : P (fun x => budget x) :=
  ((time 0).add (time 1)).of_le (fun _ => max_le (Nat.le_add_right ..) (Nat.le_add_left ..))

theorem states (o : Fin 2) : P (fun x => (H x o).states) :=
  ((const 3692).mul ((xx o).pow 2)).of_le (fun _ => states_routM_le ..)


noncomputable def factor (x : Arg) := initFactorP (H x) (budget x) 0 (x.N+x.h) 0 (L x)*QFetchU.factor 1 0 x.N
theorem total (x : Arg) : (IDCompiledPass.machine x.A x.N x.r x.h).cost≤factor x*(replay x).cost := by
  apply (Machine.cost_inlineOracleInitP_le (QFetchU.machine [] x.N (replay x)) (H x) []
    (L x) (budget x) 0 (x.N+x.h)).trans
  unfold factor;rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (QFetchU.machine_cost [] _ _)
theorem uniform : P factor := by
  let e := fun x : Arg => 2*2+2+(42+(k x+k x+1+2))
  let z := fun x : Arg => 1+∑ o,(9+(H x o).states)
  have he : P e := by have h := bank;unfold e;repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)
  have hpow : P (fun x => 3^e x) := by
    apply ((const (3^51)).mul (power.pow 2)).of_le
    intro x;have eq : e x=51+k x*2 := by dsimp [e];omega
    rw [eq,pow_add,pow_mul]
  have hz : P z := by have h0 := states 0;have h1 := states 1;simp only [z,Fin.sum_univ_two];repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)
  have hsz := hz.of_le (fun x => MLoop.size_le_self (z x))
  have hd : P (fun x => linDescFactor (H x)) := by
    change P (fun x => 360*3^e x*(z x+4)*(4*e x+14+Nat.size (z x)));repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)
  have hc := clockB;have hL := span;have hp := pn;have hh := ph
  unfold factor initFactorP initFactor QFetchU.factor
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)

theorem compiled : ∃ K d : ℕ,∀ x : Arg,(IDCompiledPass.machine x.A x.N x.r x.h).cost≤K*(size x+1)^d :=
  (uniform.mul pa).of_le total
end Foundations.IDCompiledCost
