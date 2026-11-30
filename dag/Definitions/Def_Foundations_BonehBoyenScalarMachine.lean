import Definitions.Def_Foundations_BonehBoyenAlgorithms
import Definitions.Def_Foundations_ModuloChallenge

/-!
# A clocked scalar sampler for the two pairing-based signature schemes and IBE

The program draws t fair bits, reduces them modulo q on its tapes, and
writes a single framed scalar at the width used by the pairing assumptions.
The modulus and 1 are the only program constants depending on the group.
The variation error against the ideal scalar law is controlled by the
number of excess fair bits. The explicit cost is polynomial in the input
bound, draw length and bit length of q.
-/
namespace Foundations.BonehBoyen.Sampler
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing

def width (q : ℕ) := q.log2+1
def setup (q : ℕ) : Prog 34 :=
  putW 3 (toBits (width q+1) q) ⨾ putW 4 (toBits (width q+1) 1)
def pre (q t : ℕ) := 3*t+2*(width q+1)+3
def post (q : ℕ) := 3*width q+3

def shape (q t : ℕ) :
    DHM.Shape t (setup q) ModuloChallenge.core (DHM.outP 7 (width q)) (pre q t) (post q) where
  lf_setup := ⟨loopFree_putW ..,loopFree_putW ..⟩
  cf_setup := by
    have h₁ := coinFree_putW (k := 34) 3 (toBits (width q+1) q)
    have h₂ := coinFree_putW (k := 34) 4 (toBits (width q+1) 1)
    simpa [setup,CoinFree,coinFreeB] using And.intro h₁ h₂
  wf_setup := ⟨wf_putW ..,wf_putW ..⟩
  ng_core := rfl
  wf_core := WF.map DHM.uRed_inj ModArith.wf_mulModP
  tbC_core := by rw [ModuloChallenge.core,tbC_map,ModArith.tbC_mulModP]; decide
  tbD_core := by rw [ModuloChallenge.core,tbD_map,ModArith.tbD_mulModP]; decide
  lf_post := DHM.lf_outP ..
  cf_post := DHM.cf_outP ..
  wf_post := DHM.wf_outP ..
  pc_pre := by simp [setup,pcount,pre]; omega
  pc_post := (DHM.pcount_outP ..).le

noncomputable def machine (q t inputBound : ℕ) :=
  DHM.mach t (setup q) ModuloChallenge.core (DHM.outP 7 (width q)) inputBound (pre q t) (post q)

def costBound (q t n : ℕ) := DHM.clockOf n (pre q t) (post q) +
  846*3^34*(60*pre q t + 60*post q + 43938)^2

theorem cost (q t n : ℕ) : (machine q t n).cost ≤ costBound q t n := by
  rw [machine,DHM.cost_mach,costBound]
  apply Nat.add_le_add_left
  apply DHM.descLen_le
  have h := DHM.size_mprog_le (shape q t) (by decide)
  omega

theorem run (g : Pairing.Params) (hq : 1 < g.q) (t n : ℕ) (x : Word) (hx : x.length ≤ n) :
    (machine g.q t n).run x = (NumberKit.expSampler g.q t).map
      (fun a => encodeTuple [g.curve.desc.encScalar a]) := by
  rw [machine,DHM.run_mach (shape g.q t) _ hx,← DHM.DHImpl.map_coins t]
  congr 1
  funext u
  let w := width g.q
  let m := toBits (w+1) g.q
  let one := toBits (w+1) 1
  let s := Function.update (Function.update (Function.update (inputStore (0 : Fin 34) x) 2 u) 3 m) 4 one
  have hw : g.q < 2^w := Nat.lt_log2_self
  have hm : 2*g.q ≤ 2^(w+1) := by rw [pow_succ]; omega
  have em : val m = g.q := ModArith.toBits_lt_val (by rw [pow_succ]; omega)
  have eo : val one = 1 := ModArith.toBits_lt_val (by rw [pow_succ]; omega)
  have hb : DHM.Blank11 s := (((DHM.DHImpl.blank_input x).update (by decide) u).update (by decide) m).update
    (by decide) one
  have prep : Prog.run (setup g.q) (Function.update (inputStore (0 : Fin 34) x) 2 u) = s := by
    simp [setup,run_seq,run_putW,s,w,m,one]
  have rr := DHM.run_red s hb (by simp [s,one,m])
    (by intro he; have h := congrArg List.length he; simp [s,m] at h)
    (by simpa [s,em,eo] using hq) (by simpa [s,em,m,length_toBits] using hm)
  rw [prep,ModuloChallenge.core,rr]
  have er : ModArith.mulModW (s 3) (s 4) (s 2) = toBits (w+1) (val u % g.q) := by
    simp [ModArith.mulModW,s,em,eo,m,length_toBits]
  rw [er,DHM.run_outP (by decide) _ _ (by simp [w])]
  simp [s,inputStore,
    DLog.GroupDesc.encScalar,DHM.bitsLE_eq_toBits,encodeTuple_cons,encodeTuple_nil,w,width,
    Pairing.Params.q,DLog.ECParams.desc]
  rw [ModArith.take_toBits _ _ _ (by omega)]

/-- Pointwise excess of the finite-coin exponent law against exactly
the scalar distribution in d-CDH, q-SDH and DBDH. -/
theorem dominated (g : Pairing.Params) (hq : 1 ≤ g.q) (t : ℕ) :
    NumberKit.Dominated (NumberKit.expSampler g.q t) (Pairing.scalar g)
      (1 + (g.q : ℝ)/2^t) 0 :=
  NumberKit.expSampler_dominated hq t

end Foundations.BonehBoyen.Sampler
