import Definitions.Def_Foundations_Yao_EvalDriver
import Definitions.Def_Foundations_Yao_GarblePack

/-! Load the evaluator from its primitive input. The gate-number tape is a
public schedule of fixed-width identifiers, of total size linear in the number
of gates and the identifier width. -/

namespace Foundations.Yao.EvalInit

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MultiTapeTM
open Foundations.GlueP Foundations.ElGamalM GGMHM Garbling

def ids (ι : ℕ) : ℕ → ℕ → List (List Bool)
  | _,0 => []
  | j,m+1 => natBits ι j :: ids ι (j+1) m

theorem len_ids (ι j m : ℕ) : (ids ι j m).length = m := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih => simp [ids,ih]

theorem bits_ids (ι j m : ℕ) : ∀ w ∈ ids ι j m, w.length = ι := by
  induction m generalizing j with
  | zero => simp [ids]
  | succ m ih =>
    intro w hw
    rcases List.mem_cons.mp hw with rfl | h
    · exact length_natBits ..
    · exact ih _ _ h

theorem length_schedule (ι j m : ℕ) : (encodeTuple (ids ι j m)).length = m*(2*ι+1) := by
  rw [Glue.length_encodeTuple_eq _ ι (bits_ids ι j m),len_ids]

def core (pw : List Bool) (ι m B : ℕ) : Prog 42 :=
  rdL 2 12 (B+1) [3,22] ⨾ rdL 3 12 (B+1) [1,24] ⨾
  NumberKit.emitW 23 (encodeTuple (ids ι 0 m)) ⨾ NumberKit.emitW 19 pw ⨾
  frmL 41 B EvalDriver.fields

theorem lf_core (pw : List Bool) (ι m B : ℕ) : (core pw ι m B).LoopFree :=
  ⟨lf_rdL ..,lf_rdL ..,DHM.lf_emitW ..,DHM.lf_emitW ..,lf_frmL ..⟩

theorem cf_core (pw : List Bool) (ι m B : ℕ) : (core pw ι m B).CoinFree := by
  have h₁ := cf_rdL (2 : Fin 42) 12 (B+1) [3,22]
  have h₂ := cf_rdL (3 : Fin 42) 12 (B+1) [1,24]
  have h₃ := NumberKit.coinFree_emitW (23 : Fin 42) (encodeTuple (ids ι 0 m))
  have h₄ := NumberKit.coinFree_emitW (19 : Fin 42) pw
  have h₅ := cf_frmL (41 : Fin 42) B EvalDriver.fields
  simp only [Prog.CoinFree] at *
  simp [core,Prog.coinFreeB,h₁,h₂,h₃,h₄,h₅]

noncomputable def machine (pw : List Bool) (ι m B : ℕ) :=
  parseM [11,2,8] (core pw ι m B) (B+1) (6*B+3)

theorem run_machine (pw tag : List Bool) (ι m B : ℕ) (f : Circuit) (ts : List (List Bool))
    (X : List Bool) (hpw : pw.length ≤ B) (htag : tag.length ≤ B) (hf : (garbledF f ts).length ≤ B)
    (hx : X.length ≤ B) (hi : m*(2*ι+1) ≤ B) :
    (machine pw ι m B).run (encodeTuple [tag,garbledF f ts,X]) =
      PMF.pure (EvalDriver.input [] X f.gates ts (ids ι 0 m) (OutputRoute.addresses f.outs) pw) := by
  let s := ld ([11,2,8] : List (Fin 42)) [tag,garbledF f ts,X]
  let t := Function.update (updApp s [3,22] [encCircuit f,encodeTuple ts]) (2 : Fin 42) []
  let u := Function.update (updApp t [1,24] [encGates f.gates,OutputRoute.addresses f.outs]) (3 : Fin 42) []
  have hgf := hf
  rw [garbledF,PRFMAC.length_two] at hgf
  have hc : (encCircuit f).length ≤ B := by omega
  change (encodeTuple [encGates f.gates,OutputRoute.addresses f.outs]).length ≤ B at hc
  rw [PRFMAC.length_two] at hc
  have hr : run (rdL 2 12 (B+1) [3,22]) s = t := by
    apply run_rdL (by decide) _ _ _ [] s rfl (by decide) (by decide)
    · intro a h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl <;> omega
    · simp [s,ld,updApp,garbledF]
    · simp [s,ld,updApp]
  have hr' : run (rdL 3 12 (B+1) [1,24]) t = u := by
    apply run_rdL (by decide) _ _ _ [] t rfl (by decide) (by decide)
    · intro a h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl <;> omega
    · simp [t,s,ld,updApp]; rfl
    · simp [t,s,ld,updApp]
  let w := Function.update (Function.update u (23 : Fin 42) (u 23 ++ encodeTuple (ids ι 0 m)))
    19 (u 19 ++ pw)
  have ho := run_frmL_full 41 B EvalDriver.fields w (by decide) (by decide) (by
    intro a h
    simp only [EvalDriver.fields,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [w,u,t,s,ld,updApp,length_schedule] <;> omega)
  rw [machine,run_parseM _ (by unfold Reserved; decide) _ (lf_core ..) (cf_core ..) _ _ _ rfl (by
    intro a ha; simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl <;> omega) (by rw [PRFMAC.length_three];omega)]
  change PMF.pure (run (core pw ι m B) s 41) = _
  rw [core,run_seq,hr,run_seq,hr',run_seq,NumberKit.run_emitW,run_seq,NumberKit.run_emitW]
  change PMF.pure (run (frmL 41 B EvalDriver.fields) w 41) = _
  rw [ho]
  simp [EvalDriver.input,EvalDriver.fields,w,u,t,s,ld,updApp]

theorem count_core (pw : List Bool) (ι m B : ℕ) : pcount (core pw ι m B) =
    2*(2*(8*(B+1)+2)+1) + (m*(2*ι+1)+1) + (pw.length+1) + (7*(5*B+2)+1) := by
  simp only [core,pcount,pcount_rdL,DHM.pcount_emitW,pcount_frmL,length_schedule,EvalDriver.fields,
    List.length_cons,List.length_nil]
  ring

theorem cost_machine (pw : List Bool) (ι m B : ℕ) : (machine pw ι m B).cost ≤
    KM*(6*B+3+3*(8*(B+1)+2)+pcount (core pw ι m B)+2)^2 :=
  cost_parseM_le [11,2,8] (lf_core ..) _ _

theorem deterministic_machine (pw : List Bool) (ι m B : ℕ) : (machine pw ι m B).Deterministic := by
  apply Kit.deterministic_machineC (XProg.prog (parseP _ _ _))
  have h := cf_core pw ι m B
  have hr := cf_rdL (0 : Fin 42) 39 (B+1) ([11,2,8] : List (Fin 42))
  change (parseP _ _ _).CoinFree
  simp only [Prog.CoinFree] at *
  simp [parseP,Prog.coinFreeB,h,hr]

end Foundations.Yao.EvalInit
