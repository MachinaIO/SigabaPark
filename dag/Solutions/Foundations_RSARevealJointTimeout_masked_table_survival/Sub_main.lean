import Definitions.Def_Foundations_RSARevealJointTimeout

open Foundations Foundations.RSARevealJointTimeout SigabaNeo

theorem solution {n : ℕ} [NeZero n] (l e T : ℕ) (hl : 0<l) (hn : 1<n) (hw : n<2^(2*l))
    (hb : RSARevealRange.bound l<n) (hbound : n≤4*RSARevealRange.bound l) (u : (ZMod n)ˣ)
    (perm : ∀ a : (ZMod n)ˣ,Function.Bijective (RSARevealRange.image e a)) (ms : List Bool) :
    let M:=RSARevealRetryMachine.machine (2*l) e (RSARevealRange.bound l) T
    let args:=ms.map (RSARevealTableMachine.argWord (2*l) n (u:ZMod n).val)
    (((RevocationTree.Batch.allCalls M args).map clean) true).toReal=(1-(3/4:ℝ)^T)^ms.length := by
  exact Foundations.RSARevealJointTimeout.survival l e T hl hn hw hb hbound u perm ms
