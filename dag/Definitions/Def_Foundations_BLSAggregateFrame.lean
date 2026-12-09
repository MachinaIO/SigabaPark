import Definitions.Def_Foundations_BLSAggregateSetup
import Definitions.Def_Foundations_HashSign_SParse

/-! # Verified streaming read of one self-delimiting aggregate vector entry
The reader verifies the consumed frame by re-encoding it and comparing the
complete input. An empty return signals a malformed or absent first frame. -/
namespace Foundations.BLSAggregateFrame
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP ElGamalM
open ShamirRoot Yao.PrepWriter Cascade.PacketRoute Cascade.PacketChain
abbrev W := List Bool
def head (w : W) := MultiTapeTM.unframe w
def rest (w : W) := MultiTapeTM.dropFrame w
def rebuild (w : W) := MultiTapeTM.frame (head w)++rest w
def parse (w : W) := if w=rebuild w then encodeTuple [head w,rest w] else []
def output (w : W) := encodeTuple [encodeTuple [w,rebuild w],encodeTuple [head w,rest w]]
def extractW (B : ℕ) := tuple [tuple [field B 3,cat (framed (field B 1)) (field B 0)],tuple [field B 1,field B 0]]
def body (B : ℕ) : Prog 42 := .prim (.copy 3 0) ⨾ rdN 1 0 39 (B+1) ⨾ (extractW B).code 0
theorem flags (B : ℕ) : (body B).LoopFree ∧ (body B).CoinFree := by
  exact ⟨⟨trivial,lf_rdN ..,(extractW B).lf _⟩,EtMR.cf_seq2 rfl (EtMR.cf_seq2 (cf_rdN ..) ((extractW B).cf _))⟩
noncomputable def read (B : ℕ) := BLSVerifyMachine.evaluator (boundedM (body B) B)

theorem head_le : ∀ w : W, (head w).length≤w.length
  | true :: b :: v => by
    have h := head_le v
    simp only [head,MultiTapeTM.unframe,List.length_cons] at *
    omega
  | [] | [true] | false :: _ => by simp [head,MultiTapeTM.unframe]

theorem read_run (B : ℕ) (w : W) (h : w.length≤B) :
    (read B).M.run w=PMF.pure (output w) := by
  let s := Function.update (inputStore (0 : Fin 42) w) (3 : Fin 42) w
  let u := Function.update (Function.update s (1:Fin 42) (s 1++MultiTapeTM.unframe (s 0))) (0:Fin 42) (MultiTapeTM.dropFrame (s 0))
  have hs : s 0=w := by simp [s,inputStore,Function.update_apply]
  have h₀ := HashSignS.run_rdN_gen (o:=(1:Fin 42)) (x:=0) (d:=39) (by decide) (by decide) (by decide) (B+1) s
    (by simp [s,inputStore,Function.update_apply]) (by rw [hs];omega)
  change (boundedM (body B) B).run w=_
  rw [run_boundedM _ (flags B).1 (flags B).2,List.take_of_length_le (h.trans (Nat.le_succ _)),body,run_seq,run_prim,Prim.apply]
  change PMF.pure (run (rdN 1 0 39 (B+1) ⨾ (extractW B).code 0) s 41)=_
  rw [run_seq,h₀]
  change PMF.pure (run ((extractW B).code 0) u 41)=_
  rw [(extractW B).run_code _ _ (by simp [u,s,inputStore,Function.update_apply])]
  have hh := (head_le w).trans h
  have ht := (HashSignS.length_dropFrame_le w).trans h
  simp (config:={decide:=true}) [u,s,inputStore,Function.update_apply,put,extractW,value_tuple,cat,framed,field,slice,env,port,output,head,rest,rebuild,Yao.QueryBytes.enc_zero,
    List.take_of_length_le h,List.take_of_length_le (show (MultiTapeTM.unframe w).length≤B from hh),List.take_of_length_le ht]

def selectW (B : ℕ) := test 1 1 (field B 2) (lit [])
noncomputable def select (B : ℕ) := route B [1,2] (selectW B)
theorem select_run (B : ℕ) (flag : Bool) (payload : W) (h : (encodeTuple [encodeTuple [[flag]],payload]).length≤B) :
    (select B).M.run (encodeTuple [encodeTuple [[flag]],payload])=PMF.pure (if flag then payload else []) := by
  rw [select,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have hp := (field_len _ payload (by simp)).trans h
  cases flag <;> simp (config:={decide:=true}) [selectW,test,field,slice,lit,value_tuple,env,port,ld,updApp,Function.update_apply,encodeTuple_cons,encodeTuple_nil,MultiTapeTM.frame,List.take_of_length_le hp]

noncomputable def machine (B : ℕ) := carry (read B) (fun _ => GQTape.compareWords (3*B+1)) select

theorem run (B : ℕ) (w : W) (h : w.length≤B) : (machine B).M.run w=PMF.pure (parse w) := by
  apply pure_carry _ _ _ _ _ (encodeTuple [[decide (w=rebuild w)]]) _ (read_run _ _ h)
  · intro _
    apply GQTape.compare_run
    · omega
    · have hh := (head_le w).trans h
      have ht := (HashSignS.length_dropFrame_le w).trans h
      simp only [rebuild,List.length_append,length_frame,rest];omega
  · intro h₁
    exact (select_run _ _ _ h₁).trans (by simp [parse])

theorem cons (B : ℕ) (w : W) (ws : List W) (h : (encodeTuple (w::ws)).length≤B) :
    (machine B).M.run (encodeTuple (w::ws))=PMF.pure (encodeTuple [w,encodeTuple ws]) := by
  rw [run _ _ h]
  simp [parse,head,rest,rebuild,encodeTuple_cons,MultiTapeTM.unframe_frame_append,MultiTapeTM.dropFrame_frame_append]

end Foundations.BLSAggregateFrame
