import Definitions.Def_Foundations_Yao_MaskLoop
import Definitions.Def_Foundations_GlueP

/-! The reduction assumes only PRFComputes, so each raw PRF response must be
decoded even when it is malformed, empty, or shorter than a Yao token. -/
namespace Foundations.Yao.RealMasks
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing ElGamalM GlueP GGMHM

def read (T : ℕ) : Prog 42 := dec1P 0 1 2 3 4 5 6 T
def finish (l : ℕ) : Prog 42 :=
  .prim (.clear 41) ⨾ .prim (.clear 2) ⨾ mvL 2 1 l ⨾ frmN 41 2 l
def core (T l : ℕ) := read T ⨾ finish l
noncomputable def normalize (T l : ℕ) := pM (core T l) T

theorem lf_core (T l : ℕ) : (core T l).LoopFree :=
  ⟨lf_dec1P ..,trivial,trivial,lf_mvL ..,lf_frmN ..⟩
theorem cf_core (T l : ℕ) : (core T l).CoinFree := by
  have h := cf_dec1P (0 : Fin 42) 1 2 3 4 5 6 T
  have hm := cf_mvL (2 : Fin 42) 1 l
  have hf := cf_frmN (41 : Fin 42) 2 l
  simp_all [core,read,finish,Prog.CoinFree,coinFreeB]

theorem run_normalize (T l : ℕ) (raw : List Bool) (hr : raw.length ≤ T) :
    (normalize T l).run raw = PMF.pure (MultiTapeTM.frame ((StreamCipher.dec1 raw).take l)) := by
  let s := run (read T) (inputStore (0 : Fin 42) raw)
  have hd : Dist7 (0 : Fin 42) 1 2 3 4 5 6 := by constructor <;> decide
  have he : s 1 = StreamCipher.dec1 raw := run_dec1P hd T _ (by simp [inputStore]) (by simp [inputStore])
    (by simp [inputStore]) (by simpa [inputStore] using hr)
  rw [normalize,run_pM _ (lf_core ..) (cf_core ..) _ _ hr,core,run_seq]
  change PMF.pure (run (finish l) s 41) = _
  simp only [finish,run_seq,run_prim,Prim.apply]
  rw [run_mvL (by decide : (2 : Fin 42) ≠ 1),run_frmN (by decide : (41 : Fin 42) ≠ 2) _ _
    (by simp [List.length_take])]
  simp [he]

noncomputable def call (M : Machine) (l : ℕ) := M.andThenLin (normalize M.time l)

theorem run_call {k κ ι : ℕ} {g : Impl PRF.sig} {F : List Bool → List Bool → List Bool}
    (hc : PRFComputes (prfParams k κ ι) g F) (a z : List Bool) (ha : a.length = κ)
    (hz : z.length = ι+3) (l : ℕ) :
    (call (g.machine PRF.Alg.eval) l).run (encodeTuple [PRF.paramsWord (prfParams k κ ι),a,z]) =
      PMF.pure (MultiTapeTM.frame ((F a z).take l)) := by
  let M := g.machine PRF.Alg.eval
  let x := encodeTuple [PRF.paramsWord (prfParams k κ ι),a,z]
  have hh := hc a z ha hz
  rw [show PRF.eval (prfParams k κ ι) g a z = _ from Glue.out1_eq_map g PRF.Alg.eval rfl _ _] at hh
  rw [call,Machine.run_andThenLin]
  change PMF.bind (M.run x) _ = _
  calc _ = ((M.run x).map StreamCipher.dec1).map (fun v => MultiTapeTM.frame (v.take l)) := by
          rw [PMF.map_comp,← PMF.bind_pure_comp]
          apply Probability.PMF.bind_congr_on_support
          intro raw hr
          exact run_normalize _ _ _ (MLoop.length_le_time_of_mem_run M x raw hr)
       _ = _ := by rw [show (M.run x).map StreamCipher.dec1 = _ from hh,PMF.pure_map]

theorem cost_normalize (T l : ℕ) : (normalize T l).cost ≤ KM*(T+(13*T+9)+(2*l+1)+(5*l+2)+3)^2 := by
  apply (cost_pM_le _ (lf_core T l) T).trans
  simp only [core,read,finish,pcount,pcount_dec1P,pcount_mvL,pcount_frmN]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  omega

end Foundations.Yao.RealMasks
