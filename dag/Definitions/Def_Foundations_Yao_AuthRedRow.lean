import Definitions.Def_Foundations_Yao_AuthRedOrdinary

/-! Emit one terminal PRF request and update its two kinds of acceptance flags.
A sentinel distinguishes keys of exactly the indicated length at zero width too. -/
namespace Foundations.Yao.AuthRedRow
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Garbling Cslib GlueP GGMHM ElGamalM PrepWriter PrepRow

abbrev W := List Bool
def lenP (κ : ℕ) : Prog 42 := .prim (.copy 18 16) ⨾ .prim (.snoc 18 false) ⨾
  dropL 18 κ ⨾ .prim (.eq 18 19 23)
theorem sentinel (a : W) (κ : ℕ) : (a++[false]).drop κ = [false] ↔ a.length = κ := by
  constructor
  · intro h;have hh := congrArg List.length h;simp only [List.length_drop,List.length_append,List.length_singleton] at hh;omega
  · rintro rfl;simp
theorem len_bit (κ : ℕ) (s : Store 42) (h19 : s 19 = [false]) :
    run (lenP κ) s 23 = [decide ((s 16).length=κ)] := by
  simp [lenP,run_seq,run_prim,Prim.apply,run_dropL,h19,sentinel]

def keyW (κ : ℕ) := key 15 κ (invert (atBit 15 4))
def compareP (κ : ℕ) : Prog 42 := .prim (.copy 20 41) ⨾ .prim (.clear 41) ⨾
  (keyW κ).code 0 ⨾ .prim (.eq 16 41 24) ⨾ .prim (.copy 41 20)

theorem compare (κ : ℕ) (d : Data κ) (s : Store 42) (h15 : s 15 = d.raw) (h40 : s 40 = []) :
    run (compareP κ) s = Function.update (Function.update s (20 : Fin 42) (s 41)) 24
      [decide (s 16 = d.key (!d.active))] := by
  let u := Function.update (Function.update s (20 : Fin 42) (s 41)) 41 []
  have he : env u 15 = d.raw := by simp [u,env,port,h15]
  have hv : (keyW κ).value (env u) = d.key (!d.active) := by
    rw [keyW,key_value d _ _ _ he]
    simp [invert,(flags d _ _ he).2.2.2]
  change run (.prim (.copy 20 41) ⨾ .prim (.clear 41) ⨾ _) s = _
  rw [run_seq,run_prim,run_seq,run_prim]
  change run ((keyW κ).code 0 ⨾ _) u = _
  rw [run_seq,(keyW κ).run_code _ _ (by simp [u,h40]),hv,QueryBytes.enc_zero]
  funext i
  by_cases h : i=41 <;> by_cases g : i=24 <;> simp_all [run_seq,run_prim,Prim.apply,put,u]

def jobW (pw z : W) (κ : ℕ) := framed (tuple [lit pw,
  test 23 0 (slice 16 0 κ) (lit (List.replicate κ false)),lit z])
def appendFlag (b : Bool) : Prog 42 := .prim (.snoc 22 b)
def flagsP : Prog 42 := .ifBit 15 (.ifBit 23 (appendFlag true) (appendFlag false))
  (appendFlag false ⨾ .ifBit 24 (.prim (.clear 21) ⨾ .prim (.snoc 21 true)) (nop 21))

def row (pw z : W) (κ : ℕ) := lenP κ ⨾ compareP κ ⨾ flagsP ⨾ (jobW pw z κ).code 0
def eligible {κ : ℕ} (d : Data κ) (a : W) := d.eq && decide (a.length = κ)
def off {κ : ℕ} (d : Data κ) (a : W) := !d.eq && decide (a = d.key (!d.active))
def request (pw z : W) (κ : ℕ) (a : W) := encodeTuple [pw,AuthRedBatch.pad κ a,z]

theorem run_row (pw z : W) (κ : ℕ) (d : Data κ) (a : W) (s : Store 42) (b : Bool)
    (h15 : s 15 = d.raw) (h16 : s 16 = a) (h19 : s 19 = [false]) (h21 : s 21 = [b]) (h40 : s 40 = []) :
    let v := run (row pw z κ) s
    v 41 = s 41 ++ Turing.MultiTapeTM.frame (request pw z κ a) ∧ v 21 = [b || off d a] ∧
      v 22 = s 22 ++ [eligible d a] ∧
      ∀ i : Fin 42, i ∉ ([18,20,21,22,23,24,41] : List (Fin 42)) → v i = s i := by
  let ok := decide (a.length=κ)
  let eq := decide (a = d.key (!d.active))
  let u := run (lenP κ) s
  have hu (i : Fin 42) (hi : i ≠ 18) (hj : i ≠ 23) : u i = s i := by
    simp [u,lenP,run_seq,run_prim,Prim.apply,run_dropL,hi,hj]
  have h23 : u 23 = [ok] := by simpa [u,ok,h16] using len_bit κ s h19
  let t := Function.update (Function.update u (20 : Fin 42) (u 41)) 24 [eq]
  have ht : run (compareP κ) u = t := by
    rw [compare κ d u ((hu _ (by decide) (by decide)).trans h15) ((hu _ (by decide) (by decide)).trans h40)]
    simp [t,eq,hu,h16]
  let v := run flagsP t
  have hbit : hd (t 15) = d.eq := by simp [t,hu,h15,Data.raw,raw,hd]
  have hu23 : t 23 = [ok] := by simp [t,h23]
  have hu24 : t 24 = [eq] := by simp [t]
  have hv : v = Function.update (Function.update t (21 : Fin 42) [b || off d a]) 22 (s 22 ++ [eligible d a]) := by
    funext i
    by_cases h : i=21 <;> by_cases g : i=22 <;> cases he : d.eq <;> cases hOk : ok <;> cases hEq : eq <;> cases b <;>
      simp_all [v,flagsP,run_seq,run_prim,run_ifBit,appendFlag,Prim.apply,off,eligible,← show decide (a.length=κ) = ok from rfl,
        ← show decide (a=d.key (!d.active)) = eq from rfl,hd,t,hu]
  have hw : (jobW pw z κ).value (env v) = Turing.MultiTapeTM.frame (request pw z κ a) := by
    change Turing.MultiTapeTM.frame ((tuple _).value (env v)) = _
    rw [value_tuple]
    simp [jobW,request,AuthRedBatch.pad,lit,test,slice,env,port,hv,t,hu,h16,h23,hd,ok]
    split <;> simp_all [List.take_of_length_le]
  dsimp only
  rw [row,run_seq,show run (lenP κ) s = u from rfl,run_seq,ht,run_seq,
    show run flagsP t = v from rfl,(jobW pw z κ).run_code _ _ (by simp [hv,t,hu,h40]),hw,QueryBytes.enc_zero]
  refine ⟨by simp [put,hv,t,hu],by simp [put,hv],by simp [put,hv],?_⟩
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hi
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hi
  simp [put,hv,t,hu,h₁,h₂,h₃,h₄,h₅,h₆,h₇]

end Foundations.Yao.AuthRedRow
