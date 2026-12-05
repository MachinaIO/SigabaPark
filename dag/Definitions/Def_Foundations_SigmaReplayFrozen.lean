import Definitions.Def_Foundations_SigmaReplayExtractCost

/-! Run the selected-session recorder twice with identical frozen coins.
The splice supplies both full challenge tapes. Only a common first message
and two accepted, distinct challenges reach the native special extractor. -/
namespace Foundations.SigmaReplayFrozen
open SigabaNeo Cslib SigmaReplayRecord SigmaReplayExtractTape GQTape ShamirRoot RSAHashWires RSAHashStages
def recordLen (u h r : ℕ) := bytes [1,u,h,r]
def inputs := tuple [tuple [.reg 0,.reg 1],tuple [.reg 0,.reg 2]]
noncomputable def stage (g n u h r w : ℕ) (Q E : Machine) :=
  let i := bytes [g,n]
  let m := recordLen u h r
  seq (route [g,n,n,h,h] inputs)
    (seq (SigmaParallel.parallel i i m m Q Q)
      (seq (route [m,m] (.cat (.reg 0) (.reg 1))) (SigmaParallel.stage (machine u h r w E))))
theorem run (g n u h r w : ℕ) (Q E : Machine) (coins before after old fresh k l c e z v : W) (b d : Bool)
    (gc : coins.length=g) (nb : before.length=n) (na : after.length=n) (ho : old.length=h) (hf : fresh.length=h)
    (hk : k.length=u) (hl : l.length=u) (hc : c.length=h) (he : e.length=h) (hz : z.length=r) (hv : v.length=r)
    (first : Q.run (encodeTuple [coins,before])=PMF.pure (encodeTuple (fields b k c z)))
    (second : Q.run (encodeTuple [coins,after])=PMF.pure (encodeTuple (fields d l e v)))
    (out : ∀ y∈(E.run (req k c z e v)).support,y.length=w) :
    (stage g n u h r w Q E).M.run (encodeTuple [coins,before,after,old,fresh])=
      if ok b d k l c e then (E.run (req k c z e v)).map (true::·) else PMF.pure (false::List.replicate w false) := by
  let X := encodeTuple [coins,before]
  let Y := encodeTuple [coins,after]
  let a := encodeTuple (fields b k c z)
  let f := encodeTuple (fields d l e v)
  let i := bytes [g,n]
  let m := recordLen u h r
  have rx : X.length=i := by simp [X,i,enc_len,gc,nb]
  have ry : Y.length=i := by simp [Y,i,enc_len,gc,na]
  have ra : a.length=m := by simp [a,m,recordLen,enc_len,fields,hk,hc,hz]
  have rf : f.length=m := by simp [f,m,recordLen,enc_len,fields,hl,he,hv]
  have input := route_run [g,n,n,h,h] inputs [coins,before,after,old,fresh] (by simp [gc,nb,na,ho,hf])
  have dup : (route [g,n,n,h,h] inputs).M.run (encodeTuple [coins,before,after,old,fresh])=PMF.pure (encodeTuple [X,Y]) := by
    simpa [inputs,eval_tuple,eval,X,Y] using input
  have both : (SigmaParallel.parallel i i m m Q Q).M.run (encodeTuple [X,Y])=PMF.pure (encodeTuple [a,f]) := by
    rw [SigmaParallel.run _ _ _ _ _ _ _ _ rx ry (by intro x hx;rw [first,PMF.mem_support_pure_iff] at hx;exact hx ▸ ra)
      (by intro x hx;rw [second,PMF.mem_support_pure_iff] at hx;exact hx ▸ rf)]
    simp [SigmaCompose.pair,X,Y,first,second,a,f]
  have merge := route_run [m,m] (.cat (.reg 0) (.reg 1)) [a,f] (by simp [ra,rf])
  rw [stage,followed _ _ _ _ dup,followed _ _ _ _ both,followed _ _ _ _ merge]
  simpa [SigmaParallel.stage,eval,a,f,GGMHM.encodeTuple_append'] using SigmaReplayExtractTape.run b d k l c e z v u h r w E hk hl hc he hz hv out
end Foundations.SigmaReplayFrozen
