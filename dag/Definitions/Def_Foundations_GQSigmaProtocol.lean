import Definitions.Def_Foundations_GQSigmaVerify
/-! # Honest and adversarial laws of the five-algorithm RSA Sigma implementation -/
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
namespace Foundations.GQSigmaProtocol
open SigabaNeo SigabaNeo.Lattices.Algo Cslib SigmaProtocol GQSigmaTape GQTape
open RSATDF.MachAssembly GQIDAlgorithms
variable (p : Params) (k n e s : ℕ) [NeZero n] (hw : n<2^(k+1))
abbrev R := relation (k+1) n e hw
abbrev header := paramsWord (R k n e hw) p
noncomputable abbrev impl := implementation (header p k n e hw).length k p.chalLen n e s
theorem first (hn : 1<n) (he : e<2^(k+1)) (x y : U n) :
    SigmaProtocol.commit (R:=R k n e hw) p (impl p k n e s hw) x y=
      (GQSample.coins (k+1) s n).map (fun r => (word (k+1) (r^e),word (k+1) r)) := by
  apply out2_of_run_map _ _ _ _ _ _ _ rfl
  have law := gen_run (header p k n e hw) k n e s hn hw he [word (k+1) x,word (k+1) y]
  change (generate (header p k n e hw).length k n e s [k+1,k+1]).M.run (encodeTuple [header p k n e hw,word (k+1) x,word (k+1) y])=_
  simpa only [List.map_cons,List.map_nil,word,length_toBits] using law
theorem second (x y r : U n) (c : Wd) (hc : IsChal p c) :
    SigmaProtocol.respond (R:=R k n e hw) p (impl p k n e s hw) x y (word (k+1) r) c=
      PMF.pure (word (k+1) (r*x^(val c))) :=
  out1_of_run_pure _ _ _ _ _ rfl (response_law _ _ _ _ hw x y r c hc)
theorem honest (hn : 1<n) (he : e<2^(k+1)) (x y : U n) (c : Wd) (hc : IsChal p c) :
    honestGiven (R:=R k n e hw) p (impl p k n e s hw) x y c=
      (GQSample.coins (k+1) s n).map (fun r => (word (k+1) (r^e),word (k+1) (r*x^(val c)))) := by
  rw [honestGiven,first p k n e s hw hn he x y,PMF.bind_map,←PMF.bind_pure_comp]
  congr 1;funext r
  simp only [Function.comp_apply,second p k n e s hw x y r c hc,PMF.pure_map]
theorem simulated (hn : 1<n) (he : e<2^(k+1)) (y : U n) (c : Wd) (hc : IsChal p c) :
    SigmaProtocol.simulate (R:=R k n e hw) p (impl p k n e s hw) y c=
      (GQSample.coins (k+1) s n).map (fun z => (word (k+1) (z^e/y^(val c)),word (k+1) z)) :=
  out2_of_run_map _ _ _ _ _ _ _ rfl (simulator_law _ k _ n e s hn hw he y c hc)
theorem accepting (hn : 1<n) (he : e<2^(k+1)) (hh : p.chalLen≤k+1) (y : U n) (t c z : Wd)
    (hc : IsChal p c) : Accepting (R:=R k n e hw) p (impl p k n e s hw) y t c z ↔
      GQThreeChannel.Good (k+1) p.chalLen e id y t c z := by
  classical
  have law := verify_law (header p k n e hw) _ _ n e hn hw he hh y t c z hc
  have raw := fixed_run _ _ _ law
  have alg : SigmaProtocol.verify (R:=R k n e hw) p (impl p k n e s hw) y t c z =
      PMF.pure (encBit (decide (GQThreeChannel.Good (k+1) p.chalLen e id y t c z))) :=
    out1_of_run_pure _ _ _ _ _ rfl raw
  simp [Accepting,alg,encBit,PMF.pure_apply]
theorem sound (hn : 1<n) (he : e<2^(k+1)) (hz : 0<p.chalLen) (hh : p.chalLen≤k+1) (hp : e.Prime) :
    SpecialSound (R k n e hw) p (impl p k n e s hw) := by
  intro y t c z d z' hc hd ne ac ad u hu
  obtain ⟨T,Z,i,ht,ci,zz,hi,ok⟩ := (accepting p k n e s hw hn he hh y t c z hc).mp ac
  obtain ⟨T',Z',j,ht',dj,zz',hj,ok'⟩ := (accepting p k n e s hw hn he hh y t d z' hd).mp ad
  have same := word_inj _ _ hw (ht.symm.trans ht')
  subst T'
  have diff : i≠j := fun eq => ne (ci.trans (eq ▸ dj.symm))
  obtain ⟨a,root,raw⟩ := extract_law (header p k n e hw) _ _ n e hn hw hz hp y T Z Z' i j hi hj diff ok ok'
  change t=word (k+1) T at ht
  subst t c d z z'
  have law : SigmaProtocol.extract (R:=R k n e hw) p (impl p k n e s hw) y (word (k+1) T)
      (toBits p.chalLen i.val) (word (k+1) Z) (toBits p.chalLen j.val) (word (k+1) Z')=PMF.pure (word (k+1) a) :=
    out1_of_run_pure _ _ _ _ _ rfl (fixed_run _ _ _ raw)
  rw [law,PMF.mem_support_pure_iff] at hu
  exact ⟨a,hu.symm,root⟩
theorem good (hcap : 2^p.chalLen≤e) (y t z : U n) (c : Wd) (hc : IsChal p c) (law : z^e=t*y^(val c)) :
    GQThreeChannel.Good (k+1) p.chalLen e id y (word (k+1) t) c (word (k+1) z) := by
  have lt : val c<2^p.chalLen := hc ▸ val_lt c
  exact ⟨t,z,⟨val c,lt.trans_le hcap⟩,rfl,RSATDF.InvModP.word_eq hc rfl,rfl,lt,law⟩
theorem correct (hn : 1<n) (he : e<2^(k+1)) (hh : p.chalLen≤k+1) (hcap : 2^p.chalLen≤e) :
    Correct (R k n e hw) p (impl p k n e s hw) := by
  intro x y rel c hc tz htz
  rw [honest p k n e s hw hn he x y c hc,PMF.mem_support_map_iff] at htz
  obtain ⟨r,_,rfl⟩ := htz
  change x^e=y at rel
  subst y
  apply (accepting p k n e s hw hn he hh _ _ _ _ hc).mpr
  apply good p k n e hcap _ _ _ c hc
  rw [mul_pow];simp only [←pow_mul,Nat.mul_comm]
theorem simAccepts (hn : 1<n) (he : e<2^(k+1)) (hh : p.chalLen≤k+1) (hcap : 2^p.chalLen≤e) :
    SimAccepting (R k n e hw) p (impl p k n e s hw) := by
  intro y c hc tz htz
  rw [simulated p k n e s hw hn he y c hc,PMF.mem_support_map_iff] at htz
  obtain ⟨z,_,rfl⟩ := htz
  apply (accepting p k n e s hw hn he hh _ _ _ _ hc).mpr
  exact good p k n e hcap y _ z c hc (div_mul_cancel (z^e) (y^(val c))).symm
end Foundations.GQSigmaProtocol
