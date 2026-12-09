import Definitions.Def_Foundations_Impl_OTP
import CslibFrontier.Crypto.Protocols.PerfectSecrecy.ShannonCiphers

/-! Concrete tests for Boneh–Shoup Examples 2.5–2.6. The first tests whether a
raw ciphertext is empty. The second compares the first two framed symbols,
ignoring the rest of the ciphertext. Both programs are independent of the alphabet. -/

namespace Foundations.CipherLeak

open SigabaNeo SigabaNeo.Tape Cslib Turing

def emptyP : XProg 3 := .prog (.prim (.eq 0 1 2))

def repeatP : XProg 5 :=
  .seq (.frame OTP.eK (.prog Prog.unfrP)) <|
  .seq (.frame OTP.eM (.prog Prog.unfrP)) (.prog (.prim (.eq 1 2 3)))

def emptyClock (n : ℕ) := 20 * (n+1)
def repeatClock (n : ℕ) := 2000 * (n+1)^2

noncomputable def emptyTest (n : ℕ) := Kit.machineC emptyP 0 2 (emptyClock n)
noncomputable def repeatTest (n : ℕ) := Kit.machineC repeatP 0 3 (repeatClock n)

theorem empty_run (n : ℕ) (x : List Bool) (hx : x.length ≤ n) :
    (emptyTest n).run x = PMF.pure [decide (x = [])] := by
  have ht := Kit.totalTimeT_le (Kit.xubp_prog (Prog.ubp_prim (k := 3) (.eq 0 1 2) n)) 0 2
  have h : emptyP.totalTimeT 0 2 n ≤ emptyClock n := ht.trans (by unfold emptyClock; omega)
  rw [emptyTest, Kit.run_machineC emptyP trivial 0 2 h x hx,
    Kit.law_eq_run_flat_of_coinFree emptyP rfl, PMF.pure_map]
  simp [emptyP, XProg.flat, Prog.run_prim, Prim.apply, inputStore]

theorem repeat_run (n : ℕ) (a b : List Bool) (tail : List (List Bool))
    (hn : (encodeTuple (a::b::tail)).length ≤ n) :
    (repeatTest n).run (encodeTuple (a::b::tail)) = PMF.pure [decide (a=b)] := by
  have h1 := Kit.xubp_frame OTP.eK (Kit.xubp_prog (Prog.ubp_unfrP n)) (by omega)
  have h2 := Kit.xubp_frame OTP.eM (Kit.xubp_prog (Prog.ubp_unfrP (2*n))) (by omega)
  have h3 := Kit.xubp_prog (k := 5) (Prog.ubp_prim (.eq 1 2 3) (2*(2*n)))
  have ht := Kit.totalTimeT_le (h1.seq (h2.seq h3)) 0 3
  have h : repeatP.totalTimeT 0 3 n ≤ repeatClock n := ht.trans (by
    simp only [Prog.unfrT,repeatClock]; nlinarith [Nat.zero_le n, Nat.zero_le (n*n)])
  rw [repeatTest, Kit.run_machineC repeatP ⟨Prog.wf_unfrP,Prog.wf_unfrP,trivial⟩ 0 3 h _ hn,
    Kit.law_eq_run_flat_of_coinFree repeatP rfl, PMF.pure_map]
  let s := inputStore (0 : Fin 5) (encodeTuple (a::b::tail))
  have r1 := Kit.run_map_unfrP OTP.eK.injective s a (encodeTuple (b::tail))
    (by simp [s,inputStore,OTP.eK,Prog.encodeTuple_cons])
    (by simp [s,inputStore,OTP.eK])
  let s' := Function.update (Function.update (Function.update s (0:Fin 5)
    (encodeTuple (b::tail))) 1 (s 1 ++ a)) 3 []
  have r2 := Kit.run_map_unfrP OTP.eM.injective s' b (encodeTuple tail)
    (by simp [s',OTP.eM,Prog.encodeTuple_cons]) (by simp [s',s,OTP.eM,inputStore])
  change PMF.pure (Prog.run (XProg.flat repeatP) s 3) = _
  simp only [repeatP, XProg.flat, Prog.run_seq,r1]
  change PMF.pure (Prog.run (.prim (.eq 1 2 3)) (Prog.run _ s') 3) = _
  rw [r2,Prog.run_prim]
  simp [Prim.apply,s',s,inputStore,OTP.eM]

end Foundations.CipherLeak
