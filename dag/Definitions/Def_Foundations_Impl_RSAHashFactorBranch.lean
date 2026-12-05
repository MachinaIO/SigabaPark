import Definitions.Def_Foundations_Impl_RSAHashStages
import Definitions.Def_Foundations_Impl_RSAHashFactorKey

namespace Foundations.RSAHashFactorBranch
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open RSAHashStages RSAHashWires ShamirRoot RSATDF RSATDF.MachCommon

def sizes (w B : ℕ) : List ℕ := [1,2*w+2,w,w,w,w,B,B]

def input (flag : Bool) (w B g n y a a' b b' : ℕ) :=
  [[flag],toBits (2*w+2) g,toBits w n,toBits w y,toBits w a,toBits w a',toBits B b,toBits B b']

def qarg (w : ℕ) : Expr := .cat (.reg 2) (.take w (.reg 1))
def karg (l : ℕ) : Expr := .cat (.take l (.reg 2)) (.take l (.reg 0))
def sklen (w D : ℕ) := 2*w+1+2*(w+D)+1
def powerArg (w D : ℕ) : Expr :=
  tuple [.reg 4,.literal (toBits w 1),.reg 5,.drop w (.payload (w+D) (.drop (2*w+1) (.reg 0)))]

noncomputable def division (w : ℕ) : Stage := ⟨ShamirQuotient.machine w,ShamirQuotient.bound w,ShamirQuotient.cost w⟩
noncomputable def keygen (rp : RSA.Params) (bs : Finset ℕ) : Stage :=
  ⟨RSAHashFactorKey.machine rp bs,RSAHashFactorKey.budget rp.primeBits (dWidth rp),RSAHashFactorKey.cost rp bs⟩
noncomputable def power (w D : ℕ) : Stage :=
  ShamirRoot.seq ⟨AccumulatorPower.machine w D,FSI.costF*(w+D+1)^4,AccumulatorPower.cost w D⟩ (unbox w)

noncomputable def algorithm (rp : RSA.Params) (bs : Finset ℕ) (B : ℕ) : Stage :=
  let w := 2*rp.primeBits
  let D := dWidth rp
  let ks := sizes w B
  let ks' := (2*w+2)::ks
  ShamirRoot.seq (save ks (qarg w) (division w))
    (ShamirRoot.seq (save ks' (karg rp.primeBits) (keygen rp bs))
      (ShamirRoot.seq (route (sklen w D::ks') (powerArg w D)) (power w D)))

theorem run_machine (rp : RSA.Params) (bs : Finset ℕ) (B g q x a a' b b' : ℕ)
    (flag : Bool) (ha : RSA.Admissible rp) (hg : MRBasesNZ rp.primeBits bs)
    (hb : ∀ t∈bs,t<2^(2*rp.primeBits)) (hpq : (g,q)∈RSA.primePairs rp.primeBits rp.e)
    (hx : x<g*q) :
    let w := 2*rp.primeBits
    let n := g*q
    (algorithm rp bs B).M.run (encodeTuple (input flag w B g n (x^rp.e%n) a a' b b')) = PMF.pure (toBits w x) := by
  let l := rp.primeBits
  let w := 2*l
  let D := dWidth rp
  let n := g*q
  let y := x^rp.e%n
  let d := (RSAHashSetupMachine.cfg rp bs).dOf D rp.e (g,q)
  let ws := input flag w B g n y a a' b b'
  have hlen : ws.map List.length=sizes w B := by simp [ws,input,sizes]
  obtain ⟨hp,hq,hdiff,-,hn⟩ := MachAssembly.primePairs_facts hpq
  have hn1 : 1<n := by dsimp [n];nlinarith [hp.two_le,hq.two_le]
  have hmem := Finset.mem_product.mp (Finset.mem_filter.mp hpq).1
  have hgl := (mem_goodPrimes hmem.1).2
  have hql := (mem_goodPrimes hmem.2).2
  have hgw : g<2^w := hgl.trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [w,l];omega))
  have hwk : w≤2*w+2 := by omega
  have hqv : n/g=q := by dsimp [n];simp [hp.pos]
  have qrun := ShamirQuotient.run_machine w n g hn hgw hp.pos
  rw [hqv] at qrun
  let qw := toBits (2*w+2) q
  have hqrun : (save (sizes w B) (qarg w) (division w)).M.run (encodeTuple ws) = PMF.pure (encodeTuple (qw::ws)) := by
    apply save_run _ _ _ _ _ hlen
    simpa [qarg,eval,ws,input,division,qw,ShamirQuotient.K,ModArith.take_toBits _ _ _ hwk] using qrun
  obtain ⟨hkr,hinv⟩ := RSAHashFactorKey.run_machine rp bs g q ha hg hb hpq
  let key := encodeTuple [toBits w n,toBits w n ++ toBits D d]
  have hks : key.length=sklen w D := by simp [key,sklen,encodeTuple_cons,encodeTuple_nil];omega
  have hls : l≤2*w+2 := by dsimp [w];omega
  have hrkey : (save ((2*w+2)::sizes w B) (karg l) (keygen rp bs)).M.run (encodeTuple (qw::ws)) =
      PMF.pure (encodeTuple (key::qw::ws)) := by
    apply save_run _ _ _ _ _ (by simp [qw,hlen])
    simpa [karg,eval,qw,ws,input,keygen,key,n,d,w,l,D,ModArith.take_toBits _ _ _ hls] using hkr
  have hpriv : payload false (w+D) (key.drop (2*w+1)) = toBits w n ++ toBits D d := by
    unfold key
    rw [encodeTuple_cons,show 2*w+1=(MultiTapeTM.frame (toBits w n)).length by simp,List.drop_left,encodeTuple_cons,
      show w+D=(toBits w n++toBits D d).length by simp,payload_frame]
  have hpwr := route_run (sklen w D::(2*w+2)::sizes w B) (powerArg w D) (key::qw::ws) (by simp [hks,qw,hlen])
  have dk : (toBits w n ++ toBits D d).drop w=toBits D d := by simpa using List.drop_append_length (l₁:=toBits w n) (l₂:=toBits D d)
  have hpwr' : (route (sklen w D::(2*w+2)::sizes w B) (powerArg w D)).M.run (encodeTuple (key::qw::ws)) =
      PMF.pure (AccumulatorPower.input w D n 1 y d) := hpwr.trans (by
    simp [powerArg,eval_tuple,eval,hpriv,dk,ws,input,AccumulatorPower.input])
  have hd := ((RSAHashSetupMachine.cfg rp bs).dOf_spec rp ha
    (RSAHashSetupMachine.cfg_spec rp bs hg hb) (g,q) hpq).1
  have hdec := MachineLemmas.rsa_inv hp hq hdiff hinv hx
  have hpow := AccumulatorPower.run_machine w D n 1 y d hn hn1 (Nat.mod_lt _ (by omega)) hd
  rw [one_mul,show y^d%n=x from hdec] at hpow
  change (algorithm rp bs B).M.run (encodeTuple ws)=_
  rw [algorithm,followed _ _ _ _ hqrun,followed _ _ _ _ hrkey,followed _ _ _ _ hpwr',power]
  rw [followed _ _ _ _ hpow]
  exact AccumulatorBinding.unbox_run w x

end Foundations.RSAHashFactorBranch
