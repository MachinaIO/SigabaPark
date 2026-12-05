import Definitions.Def_Foundations_Yao_MaskLoop
import Definitions.Def_Foundations_GlueP
import Definitions.Def_Foundations_Impl_OTP

/-! The two-query kernel used by a Yao row. Its input holds two framed PRF
requests followed by the framed plaintext token (or selected ciphertext).
Its result is the framed xor of the returned masks and the third word. -/

namespace Foundations.Yao.RowMachine

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MultiTapeTM
open Foundations.GlueP Foundations.ElGamalM

private theorem xor_eq {a b : List Bool} (h : a.length = b.length) :
    OTP.xorWord a b = xorW a b := by
  induction a generalizing b with
  | nil => rfl
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys => simp_all [xorW, OTP.xorWord_cons]

def core (n : ℕ) : Prog 42 :=
  .prim (.carry OTP.xorOp 1 2) ⨾ .prim (.carry OTP.xorOp 1 3) ⨾ frmN 41 1 n

theorem core_lf (n : ℕ) : (core n).LoopFree := ⟨trivial,trivial,lf_frmN ..⟩

theorem core_cf (n : ℕ) : (core n).CoinFree := cf_frmN ..

noncomputable def finish (n : ℕ) := parseM [3,1,2] (core n) (n+1) (6*n+3)

theorem run_finish {n : ℕ} (p a b : List Bool) (hp : p.length = n)
    (ha : a.length = n) (hb : b.length = n) :
    (finish n).run (encodeTuple [p,a,b]) = PMF.pure (frame (xorW (xorW a b) p)) := by
  rw [finish, run_parseM _ (by unfold Reserved; decide) _ (core_lf _) (core_cf _) _ _ _ rfl
    (by intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
        rcases ht with rfl | rfl | rfl <;> omega)
    (by rw [PRFMAC.length_three, hp,ha,hb]; omega)]
  let s := ld ([3,1,2] : List (Fin 42)) [p,a,b]
  let s1 := Function.update s (1 : Fin 42) (OTP.xorWord a b)
  let s2 := Function.update s1 (1 : Fin 42) (OTP.xorWord (OTP.xorWord a b) p)
  have h1 : Prim.apply (.carry OTP.xorOp 1 2) s = s1 := by simp [s1,s,ld,updApp,Prim.apply,OTP.xorWord]
  have h2 : Prim.apply (.carry OTP.xorOp 1 3) s1 = s2 := by simp [s2,s1,s,ld,updApp,Prim.apply,OTP.xorWord]
  change PMF.pure (run (core n) s 41) = _
  simp only [core,run_seq,run_prim,h1,h2]
  rw [run_frmN (by decide : (41 : Fin 42) ≠ 1) _ _ (by simp [s2,ha])]
  simp [s2,s1,s,ld,updApp,xor_eq (a := xorW a b) (b := p) (by simp [length_xorW,ha,hb,hp]),
    xor_eq (ha.trans hb.symm)]

theorem cost_finish (n : ℕ) :
    (finish n).cost ≤ GGMHM.KM * (6*n+3 + 3*(8*(n+1)+2) + (5*n+4) + 2)^2 := by
  apply (cost_parseM_le [3,1,2] (core_lf n) _ _).trans
  simp only [core,pcount,pcount_frmN,List.length_cons,List.length_nil]
  apply le_of_eq
  ring

noncomputable def machine (M : Machine) (k κ ι : ℕ) :=
  MaskLoop.machine M (finish (κ+1)) (2*MaskLoop.callBound k κ ι + 2*(κ+1)+1) 2

theorem run_machine {k κ ι : ℕ} {g : Impl PRF.sig} {F : List Bool → List Bool → List Bool}
    (hc : PRFComputes (prfParams k κ ι) g F) (hw : PRF.WellFormed (prfParams k κ ι) g)
    (ka kb z₀ z₁ plain : List Bool) (ha : ka.length = κ) (hb : kb.length = κ)
    (hz₀ : z₀.length = ι+3) (hz₁ : z₁.length = ι+3) (hp : plain.length = κ+1) :
    let pw := PRF.paramsWord (prfParams k κ ι)
    (machine (g.machine PRF.Alg.eval) k κ ι).run
      (encodeTuple [encodeTuple [pw,ka,z₀],encodeTuple [pw,kb,z₁],plain]) =
      PMF.pure (frame (xorW (xorW (F ka z₀) (F kb z₁)) plain)) := by
  intro pw
  let jobs := [MaskLoop.job pw F (ka,z₀),MaskLoop.job pw F (kb,z₁)]
  have hF := fLen_of hc hw
  have hrun := MaskLoop.run_machine_acc (g.machine PRF.Alg.eval) (finish (κ+1))
    (2*MaskLoop.callBound k κ ι + 2*(κ+1)+1) jobs (frame plain) (by
      intro q hq
      simp only [jobs,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl | rfl
      · exact MaskLoop.raw_prf hc hw _ _ ha hz₀
      · exact MaskLoop.raw_prf hc hw _ _ hb hz₁) (by
      simp [jobs,MaskLoop.job,MaskLoop.budget,MaskLoop.callBound,pw,PRFMAC.length_three,
        ha,hb,hz₀,hz₁,hp,hF _ _ ha hz₀,hF _ _ hb hz₁,MultiTapeTM.length_frame]
      omega)
  simpa [jobs,MaskLoop.job,machine,Prog.encodeTuple_cons,Prog.encodeTuple_nil,List.append_assoc]
    using hrun.trans (by
      simpa [jobs,MaskLoop.job,Prog.encodeTuple_cons,Prog.encodeTuple_nil] using
        run_finish plain (F ka z₀) (F kb z₁) hp (hF _ _ ha hz₀) (hF _ _ hb hz₁))

theorem deterministic_finish (n : ℕ) : (finish n).Deterministic := by
  apply Kit.deterministic_machineC (XProg.prog (parseP _ _ _))
  have hc := core_cf n
  have hr := cf_rdL (0 : Fin 42) 39 (n+1) ([3,1,2] : List (Fin 42))
  change (parseP _ _ _).CoinFree
  simp only [Prog.CoinFree] at hc hr ⊢
  simp [parseP, Prog.coinFreeB, hr, hc]

theorem deterministic_machine (M : Machine) (hd : M.Deterministic) (k κ ι : ℕ) :
    (machine M k κ ι).Deterministic :=
  MaskLoop.deterministic_machine _ _ hd (deterministic_finish _) _ _

/-- With the selected ciphertext and wire tokens, the kernel implements precisely
the gate transition used by evalRec. -/
theorem run_gateOut {k κ ι : ℕ} {prf : Impl PRF.sig} {F : List Bool → List Bool → List Bool}
    (hc : PRFComputes (prfParams k κ ι) prf F) (hw : PRF.WellFormed (prfParams k κ ι) prf)
    (n j : ℕ) (g : ℕ × ℕ) (t : List Bool) (toks : List (List Bool)) :
    let A := toks.getD (rd n j g.1) []
    let B := toks.getD (rd n j g.2) []
    let a := A.headD false
    let b := B.headD false
    let c := ((decodeArgs 4 t).getD []).getD (2*a.toNat+b.toNat) []
    let pw := PRF.paramsWord (prfParams k κ ι)
    A.tail.length = κ → B.tail.length = κ → c.length = κ+1 →
      (machine (prf.machine PRF.Alg.eval) k κ ι).run
        (encodeTuple [encodeTuple [pw,A.tail,pt ι j a b false],
          encodeTuple [pw,B.tail,pt ι j a b true],c]) =
          PMF.pure (frame (gateOut ι n κ F j g t toks)) := by
  intro A B a b c pw hA hB hC
  have h := run_machine hc hw A.tail B.tail (pt ι j a b false) (pt ι j a b true)
    c hA hB (length_pt ..) (length_pt ..) hC
  simpa only [gateOut, show toks.getD (rd n j g.1) [] = A from rfl,
    show toks.getD (rd n j g.2) [] = B from rfl, hA,hB,ite_true] using h

end Foundations.Yao.RowMachine
