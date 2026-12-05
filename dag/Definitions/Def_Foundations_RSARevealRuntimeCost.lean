import Definitions.Def_Foundations_RSARevealRuntime
import Definitions.Def_Foundations_GeneralLamportRedCoreCost
/-! # Uniform polynomial cost of the runtime RSA reveal simulator
The table size and the public-input bound enter separately from the cost of
the adaptive oracle machine. Its query tape may grow to its entire clock. -/
namespace Foundations.RSARevealRuntimeCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib GGMHM GlueP ElGamalM
open Yao.PrepWriter Cascade.PacketRoute ShamirRoot MerkleBounds MRoutine GGMRoutine RSARevealRuntime
structure Arg where
  A : Machine 1
  pub : ℕ
  st : ℕ
  n : ℕ
def sz (x : Arg) := x.A.cost+x.pub+x.st+x.n
abbrev P := Poly sz
noncomputable def V (x : Arg) := QFetchU.machine [] x.pub x.A
noncomputable def B (x : Arg) := (V x).time+x.st
theorem adv : P (fun x => x.A.cost) := linear (fun x => by unfold sz;omega)
theorem pub : P Arg.pub := linear (fun x => by unfold sz;omega)
theorem count : P Arg.n := linear (fun x => by unfold sz;omega)
theorem fetch : P (fun x => (V x).cost) := by
  apply Poly.of_le _ (fun (x : Arg) => QFetchU.machine_cost [] x.pub x.A)
  simp only [QFetchU.factor,List.length_nil]
  have h:=pub;have a:=adv
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)
theorem v : P (fun x => (V x).time) := fetch.of_le (fun _ => Nat.le_add_right ..)
theorem span : P B := v.add (linear (fun x => by unfold sz;omega))

theorem scanCount (cap j n : ℕ) : (scan cap j n).pcount≤(n+1)*(j+n+40*(cap+1)+40) := by
  induction n generalizing j with
  | zero => simp [RSARevealRuntime.scan,out,pcount_frmL];omega
  | succ n ih =>
    have h:=ih (j+1)
    simp only [RSARevealRuntime.scan,pcount,pcount_putW,pcount_rdN,out,pcount_frmL,List.length_cons,List.length_nil] at *
    simp [unary] at *
    nlinarith
theorem local_cost (o : Fin 2) : P (fun x => (localM (B x) x.n (decide (o=1))).cost) := by
  let flag:=decide (o=1)
  have lf (x : Arg) : (body (B x) x.n flag).LoopFree := by
    cases flag <;> exact ⟨trivial,lf_rdN ..,by first | exact lf_frmL .. | exact ⟨trivial,(flags ..).1⟩⟩
  apply Poly.of_le _ (fun x => cost_parseM_le _ (lf x) _ _)
  have hh:=span;have hn:=count
  have hs : P (fun x => (scan (B x) 0 x.n).pcount) := by
    apply Poly.of_le _ (fun x => scanCount (B x) 0 x.n)
    repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)
  cases flag <;> simp only [RSARevealRuntime.body,Bool.false_eq_true,if_false,if_true,pcount,pcount_rdN,out,pcount_frmL,List.length_cons,List.length_nil]
  all_goals repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)
theorem power : P (fun x => 3^(banks (B x) x.n)) :=
  ((local_cost 0).add (local_cost 1)).of_le (fun x => by
    obtain h|h := le_total (localM (B x) x.n false).tapes (localM (B x) x.n true).tapes
    · rw [banks,max_eq_right h];exact (pow_tapes_le' _).trans (Nat.le_add_left ..)
    · rw [banks,max_eq_left h];exact (pow_tapes_le' _).trans (Nat.le_add_right ..))

theorem bank : P (fun x => banks (B x) x.n) :=
  power.of_le (fun x => (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left (by decide : 2≤3) _))

theorem paddedC (o : Fin 2) : P (fun x => (padded (B x) x.n o).cost) := by
  let M := fun x : Arg => localM (B x) x.n (decide (o=1))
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
  change P (fun x => (M x).time+6*(M x).states*3^(banks (B x) x.n)*3^0*
    (4+4*(banks (B x) x.n)+4*0+Nat.size 0+Nat.size (M x).states))
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)

theorem xx (o : Fin 2) : P (fun x => XX (V x).time (B x) (padded (B x) x.n o)) := by
  have ht := v;have he := span;have hm := paddedC o
  unfold XX;repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)

theorem time (o : Fin 2) : P (fun x => tT (V x).time (B x) (padded (B x) x.n o)) :=
  ((const 5703).mul ((xx o).pow 2)).of_le (fun _ => tT_le ..)

theorem clk : P (fun x => RSARevealRuntime.clock (B x) x.n (V x).time) :=
  ((time 0).add (time 1)).of_le (fun _ => max_le (Nat.le_add_right ..) (Nat.le_add_left ..))

theorem states (o : Fin 2) : P (fun x => (handlers (B x) x.n (V x).time o).states) :=
  ((const 3692).mul ((xx o).pow 2)).of_le (fun _ => states_routM_le ..)


noncomputable def factor (x : Arg) := initFactorP (handlers (B x) x.n (V x).time) (RSARevealRuntime.clock (B x) x.n (V x).time) 0 (B x) 0 (B x) * QFetchU.factor 1 0 x.pub
theorem uniform : P factor := by
  let e := fun x : Arg => 2*2+2+(42+(banks (B x) x.n+banks (B x) x.n+1+2))
  let z := fun x : Arg => 1+∑ o,(9+(handlers (B x) x.n (V x).time o).states)
  have he : P e := by have h := bank;unfold e;repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)
  have hpow : P (fun x => 3^e x) := by
    apply ((const (3^51)).mul (power.pow 2)).of_le
    intro x;have eq : e x=51+banks (B x) x.n*2 := by dsimp [e];omega
    rw [eq,pow_add,pow_mul]
  have hz : P z := by have h0 := states 0;have h1 := states 1;simp only [z,Fin.sum_univ_two];repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)
  have hsz := hz.of_le (fun x => MLoop.size_le_self (z x))
  have hd : P (fun x => linDescFactor (handlers (B x) x.n (V x).time)) := by
    change P (fun x => 360*3^e x*(z x+4)*(4*e x+14+Nat.size (z x)));repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)
  have hc := clk;have hL := span;have hp := pub
  unfold factor initFactorP initFactor QFetchU.factor
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)


theorem simulator : ∃ C d : ℕ,∀ (A : Machine 1) (p s n : ℕ),
    (RSARevealRuntime.machine A p s n).cost≤C*(A.cost+p+s+n+1)^d := by
  obtain ⟨C,d,h⟩:=uniform.mul adv
  refine ⟨C,d,fun A p s n => ?_⟩
  let x : Arg := ⟨A,p,s,n⟩
  apply le_trans _ (h x)
  apply (Machine.cost_inlineOracleInitP_le (V x) (handlers (B x) n (V x).time) [] (B x) (RSARevealRuntime.clock (B x) n (V x).time) 0 (B x)).trans
  dsimp only [factor];rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (QFetchU.machine_cost [] p A)
end Foundations.RSARevealRuntimeCost
