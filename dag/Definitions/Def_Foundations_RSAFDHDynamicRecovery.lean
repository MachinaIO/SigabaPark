import Definitions.Def_Foundations_RSAFDHUnblind
import Definitions.Def_Foundations_RSARevealRecovery
import Definitions.Def_Foundations_RSARevealBounded

/-! # Runtime RSA inversion for marked FDH coordinates
The same gcd-dispatch machine handles a unit blinder with an arbitrary
residue candidate and a nonunit blinder revealing a factor. Its input contains
the modulus, public challenge, blinder and candidate, including for nonunit challenges. -/
namespace Foundations.RSAFDHDynamicRecovery
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open RSAHashStages RSAHashWires ShamirRoot RSATDF RSARevealRecovery

theorem unitRoot {n : ℕ} [NeZero n] (rp : RSA.Params) (bs : Finset ℕ) (y : ZMod n)
    (a : (ZMod n)ˣ) (v : ZMod n) (hn : 1<n) (hw : n<2^(2*rp.primeBits))
    (masked : v^rp.e=(a : ZMod n)^rp.e*y) :
    ∃ x : ZMod n,x^rp.e=y ∧ (RSARevealRecovery.machine rp bs).M.run
      (encodeTuple (ws (2*rp.primeBits) (a:ZMod n).val n y.val v.val))=PMF.pure (toBits (2*rp.primeBits) x.val) := by
  let w:=2*rp.primeBits
  have hc:=ZMod.val_coe_unit_coprime a
  have pos : 0<(a:ZMod n).val := by
    by_contra! h;have eq : (a:ZMod n).val=0 := by omega
    simp [eq,Nat.coprime_zero_left] at hc;omega
  obtain ⟨x,hx,extract⟩ := RSAFDHUnblind.extract w n rp.e hw hn a v y masked
  refine ⟨x,hx,?_⟩
  rw [RSAFDHUnblind.machine,Machine.run_andThenLin,route_run _ _ _ (by simp),PMF.pure_bind] at extract
  change (AccumulatorSignedPower.machine w 1).run (AccumulatorSignedPower.input w 1 n v.val (a:ZMod n).val 1 true)=_ at extract
  rw [select _ _ _ _ _ _ hn hw pos (ZMod.val_lt _),show (a:ZMod n).val.gcd n=1 from hc]
  let vs:=[true]::toBits (2*w+2) 1::ws w (a:ZMod n).val n y.val v.val
  change (unit w).M.run (encodeTuple vs)=_
  have feed : (route (headKs w) quotient).M.run (encodeTuple vs)=PMF.pure
      (AccumulatorSignedPower.input w 1 n v.val (a:ZMod n).val 1 true) := by
    rw [route_run _ _ _ (by simp [headKs,ks,vs,ws])];rfl
  rw [unit,followed _ _ _ _ feed,followed _ _ _ _ extract]
  exact AccumulatorBinding.unbox_run w _

theorem recover {n : ℕ} [NeZero n] (rp : RSA.Params) (bs : Finset ℕ) (p q x a v : ℕ)
    (ha : RSA.Admissible rp) (hg : MRBasesNZ rp.primeBits bs) (hb : ∀ z∈bs,z<2^(2*rp.primeBits))
    (hpq : (p,q)∈RSA.primePairs rp.primeBits rp.e) (eq : n=p*q)
    (hx : x<n) (hp : 0<a) (hal : a<n) (hv : v<n)
    (masked : (v:ZMod n)^rp.e=(a:ZMod n)^rp.e*(x:ZMod n)^rp.e) :
    (RSARevealRecovery.machine rp bs).M.run
      (encodeTuple (ws (2*rp.primeBits) a n (x^rp.e%n) v))=PMF.pure (toBits (2*rp.primeBits) x) := by
  subst n
  by_cases cop : a.Coprime (p*q)
  · obtain ⟨pp,qq,ne,ce,hw⟩ := MachAssembly.primePairs_facts hpq
    have hn : 1<p*q := by nlinarith [pp.two_le,qq.two_le]
    let u := ZMod.unitOfCoprime a cop
    have coe : (u : ZMod (p*q))=(a : ZMod (p*q)) := ZMod.coe_unitOfCoprime .. 
    have root := unitRoot rp bs ((x:ZMod (p*q))^rp.e) u (v:ZMod (p*q)) hn hw (by simpa only [coe] using masked)
    obtain ⟨z,hz,run⟩ := root
    have key := hpq
    simp only [RSA.primePairs,RSA.goodPrimes,Finset.mem_filter,Finset.mem_product] at key
    have he := key.1.1.2.2.mul_right key.1.2.2.2
    have powInj := Function.LeftInverse.injective (ThresholdRSAThreeResidues.key_law p q rp.e pp qq ne he rfl).2
    have ze : z=(x:ZMod (p*q)) := powInj hz
    simpa only [ze,coe,←Nat.cast_pow,ZMod.val_natCast,Nat.mod_eq_of_lt hal,Nat.mod_eq_of_lt hv,Nat.mod_eq_of_lt hx] using run
  · exact factor rp bs p q x a v ha hg hb hpq hx hp hal cop
end Foundations.RSAFDHDynamicRecovery
