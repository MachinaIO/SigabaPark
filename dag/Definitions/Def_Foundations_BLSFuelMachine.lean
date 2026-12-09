import Definitions.Def_Foundations_BLSQuotaMachine
import Definitions.Def_Foundations_BLSFuel

/-! # Native call counter around an arbitrary BLS port machine -/
namespace Foundations.BLSFuelMachine
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib ROM
open GlueP GGMHM BLSRecognition BLSQuotaMachine BLSQuotaPorts Cascade.PacketRoute Cascade.PacketChain
open ShamirRoot Yao.PrepWriter
abbrev W := List Bool
def envelope (g : ℕ) (s : W) := encodeTuple [List.replicate g true,s]

def grantW (B : ℕ) := tuple [field B 2,tuple [lit [],tuple [field B 2,field B 3]],tuple [tuple [field B 1,field B 3],slice 2 1 B]]
noncomputable def grant (B : ℕ) := route B [1,2,3] (grantW B)

theorem grant_run (B : ℕ) (q tok st : W) (h : (encodeTuple [q,tok,st]).length≤B) :
    (grant B).M.run (encodeTuple [q,tok,st]) = PMF.pure (encodeTuple [tok,encodeTuple [[],encodeTuple [tok,st]],encodeTuple [encodeTuple [q,st],tok.tail]]) := by
  rw [grant,route_run _ _ _ _ (by unfold GlueP.Reserved; decide) (by decide) (by decide) rfl h]
  have len (w : W) (hw : w∈[q,tok,st]) := (field_len _ _ hw).trans h
  have hq := len q (by simp)
  have htok := len tok (by simp)
  have hst := len st (by simp)
  have ht : tok.tail.length≤B := by simp;omega
  simp (config:={decide:=true}) [grantW,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,Function.update_apply,envelope,List.take_of_length_le,List.take_of_length_le ht,hq,htok,hst]

def openResultW (B : ℕ) := cat (field B 1) (tuple [field B 2])
noncomputable def openResult (B : ℕ) := route B [1,2] (openResultW B)

theorem openResult_run (B : ℕ) (z tok : W) (h : (encodeTuple [z,tok]).length≤B) :
    (openResult B).M.run (encodeTuple [z,tok]) = PMF.pure (z++encodeTuple [tok]) := by
  rw [openResult,route_run _ _ _ _ (by unfold GlueP.Reserved; decide) (by decide) (by decide) rfl h]
  have len (w : W) (hw : w∈[z,tok]) := (field_len _ _ hw).trans h
  have hz := len z (by simp)
  have htok := len tok (by simp)
  simp (config:={decide:=true}) [openResultW,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,Function.update_apply,envelope,List.take_of_length_le,hz,htok]

def saveW (B : ℕ) := tuple [field B 1,tuple [field B 3,field B 2]]
noncomputable def save (B : ℕ) := route B [1,2,3] (saveW B)

theorem save_run (B : ℕ) (ans st tok : W) (h : (encodeTuple [ans,st,tok]).length≤B) :
    (save B).M.run (encodeTuple [ans,st,tok]) = PMF.pure (encodeTuple [ans,encodeTuple [tok,st]]) := by
  rw [save,route_run _ _ _ _ (by unfold GlueP.Reserved; decide) (by decide) (by decide) rfl h]
  have len (w : W) (hw : w∈[ans,st,tok]) := (field_len _ _ hw).trans h
  have hans := len ans (by simp)
  have hst := len st (by simp)
  have htok := len tok (by simp)
  simp (config:={decide:=true}) [saveW,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,Function.update_apply,envelope,List.take_of_length_le,hans,hst,htok]

def testNonempty : Prog 42 := .ifBlank 0 (nop 41) (.prim (.cons 41 true))
noncomputable def nonempty : Recognizer (fun w => w≠[]) where
  machine := boundedM testNonempty 0
  law w := by
    classical
    rw [run_boundedM _ (by exact ⟨trivial,trivial⟩) (by rfl),testNonempty,run_ifBlank]
    cases w <;> simp [answer,inputStore,Function.update_apply,run_nop,run_prim,Prim.apply]

noncomputable def repack (B : ℕ) := chain (openResult B) save
theorem repack_run (B : ℕ) (ans s tok : W) (h : (encodeTuple [encodeTuple [ans,s],tok]).length≤B) :
    (repack B).M.run (encodeTuple [encodeTuple [ans,s],tok])=PMF.pure (encodeTuple [ans,encodeTuple [tok,s]]) := by
  apply pure_chain _ _ _ _ ((openResult_run _ _ _ h).trans (congrArg PMF.pure (append_tuple ..)))
  exact save_run _ ans s tok

noncomputable def active (B : ℕ) (M : Machine) := chain (first B (BLSVerifyMachine.evaluator M)) repack
noncomputable def wrap (B : ℕ) (M : Machine) := chain (openState B) fun C =>
  chain (grant C) fun D => BLSAdmission.stage nonempty D (active D M)

theorem run {S : Type} (B : ℕ) (M : Machine) (E : S → W) (g : ℕ) (s : S) (q : W)
    (F : PMF (W × S)) (h : (encodeTuple [q,envelope g (E s)]).length≤B)
    (law : 0<g → M.run (encodeTuple [q,E s]) = F.map (fun z => encodeTuple [z.1,E z.2])) :
    (wrap B M).M.run (encodeTuple [q,envelope g (E s)]) =
      if g=0 then PMF.pure (encodeTuple [[],envelope g (E s)])
      else F.map (fun z => encodeTuple [z.1,envelope (g-1) (E z.2)]) := by
  classical
  let tok := List.replicate g true
  apply pure_chain _ _ _ _ ((openState_run _ _ _ h).trans (congrArg PMF.pure (append_tuple [q] [tok,E s])))
  intro h₁
  apply pure_chain _ _ _ _ (grant_run _ q tok (E s) h₁)
  intro h₂
  rw [BLSAdmission.law _ _ _ _ _ _ h₂]
  cases g with
  | zero => simp [tok,envelope]
  | succ n =>
    have htok : tok≠[] := by simp [tok]
    rw [if_pos htok,if_neg (Nat.succ_ne_zero _)]
    rw [←PMF.bind_pure_comp]
    apply map_chain _ _ _ F (fun z => encodeTuple [encodeTuple [z.1,E z.2],tok.tail])
    · rw [first_run _ _ _ _ ((field_len _ _ (by exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).trans h₂)]
      change (M.run _).map _ = _
      rw [law (by omega),PMF.map_comp];rfl
    · intro z _ hz
      exact (repack_run _ _ _ _ hz).trans (by simp [tok,envelope])

end Foundations.BLSFuelMachine
