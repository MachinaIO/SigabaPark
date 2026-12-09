import Definitions.Def_Foundations_Yao_EvalRequest

/-! Emit the four row jobs of a garbled gate in point-and-permute order. The
semantic labels live in tapes 30--35. The zero-label head of each input wire
determines which of its two keys is routed to each physical row. -/

namespace Foundations.Yao.GarbleJob

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MultiTapeTM
open Foundations.GlueP Foundations.ElGamalM GGMHM

def aTape (u : Bool) : Fin 42 := if u then 31 else 30
def bTape (v : Bool) : Fin 42 := if v then 33 else 32
def cTape (u : Bool) : Fin 42 := if u then 35 else 34

def req (pw bits A D c : List Bool) := EvalRequest.request pw bits (A.headD false) (D.headD false) A.tail D.tail c

def emit (B : ℕ) (u v : Bool) : Prog 42 :=
  .prim (.copy 3 (aTape u)) ⨾ .prim (.copy 4 (bTape v)) ⨾ .prim (.copy 7 (cTape (!(u && v)))) ⨾
  EvalRequest.writeReq 20 3 false B ⨾ EvalRequest.writeReq 21 4 true B ⨾
  frmL 27 (6*B+3) [20,21,7] ⨾ frmN 28 27 (36*B+21) ⨾ .prim (.clear 3) ⨾ .prim (.clear 4)

/-- All temporary words used by the row emitter are blank at the start of a job. -/
def blanks (s : Store 42) := ∀ q ∈ ([3,4,7,13,14,15,20,21,27] : List (Fin 42)), s q = []

theorem run_emit (B : ℕ) (u v : Bool) (s : Store 42) (h : blanks s)
    (a b : Bool) (ka kb : List Bool) (hA : s (aTape u) = a::ka) (hD : s (bTape v) = b::kb)
    (hk : ka.length ≤ B) (hk' : kb.length ≤ B) (hp : (s 19).length ≤ B)
    (hi : (s 18).length + 3 ≤ B) (hc : (s (cTape (!(u && v)))).length ≤ B) :
    run (emit B u v) s = Function.update s 28 (s 28 ++ frame
      (req (s 19) (s 18) (a::ka) (b::kb) (s (cTape (!(u && v)))))) := by
  let c := s (cTape (!(u && v)))
  let t := Function.update (Function.update (Function.update s (3 : Fin 42) (a::ka)) 4 (b::kb)) 7 c
  let qa := encodeTuple [s 19,ka,s 18 ++ [a,b,false]]
  let qb := encodeTuple [s 19,kb,s 18 ++ [a,b,true]]
  let x := Function.update t (20 : Fin 42) qa
  let y := Function.update x (21 : Fin 42) qb
  let job := encodeTuple [qa,qb,c]
  let z := Function.update (clrL y [20,21,7]) (27 : Fin 42) job
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have h7 := h 7 (by decide)
  have h13 := h 13 (by decide)
  have h14 := h 14 (by decide)
  have h15 := h 15 (by decide)
  have h20 := h 20 (by decide)
  have h21 := h 21 (by decide)
  have h27 := h 27 (by decide)
  have hsetup : Prim.apply (.copy 7 (cTape (!(u && v)))) (Prim.apply (.copy 4 (bTape v))
    (Prim.apply (.copy 3 (aTape u)) s)) = t := by
    cases u <;> cases v <;> simp_all [aTape,bTape,cTape,Prim.apply,t,c]
  have hqa : qa.length ≤ 6*B+3 := by simp [qa,PRFMAC.length_three];omega
  have hqb : qb.length ≤ 6*B+3 := by simp [qb,PRFMAC.length_three];omega
  have hjob : job.length ≤ 36*B+21 := by
    change c.length ≤ B at hc
    rw [show job.length = _ from PRFMAC.length_three qa qb c];omega
  have hx : run (EvalRequest.writeReq 20 3 false B) t = x := by
    rw [EvalRequest.run_writeReq _ _ _ _ t (by decide) (by decide) a b ka kb] <;>
      simp [x,t,qa,h20,h13,h14,h15,hk,hp,hi]
  have hy : run (EvalRequest.writeReq 21 4 true B) x = y := by
    rw [EvalRequest.run_writeReq _ _ _ _ x (by decide) (by decide) a b ka kb] <;>
      simp [y,x,t,qb,h21,h13,h14,h15,hk',hp,hi]
  have hz : run (frmL 27 (6*B+3) [20,21,7]) y = z := by
    rw [run_frmL_full _ _ _ _ (by decide) (by decide) (by
      intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl | rfl | rfl
      · simpa [y,x] using hqa
      · simpa [y] using hqb
      · have hcl : c.length ≤ B := hc
        simpa [y,x,t] using (show c.length ≤ 6*B+3 by omega))]
    simp [z,y,x,t,h27,job]
  simp only [emit,run_seq,run_prim,hsetup,hx,hy,hz]
  rw [run_frmN (by decide : (28 : Fin 42) ≠ 27) (36*B+21) z (by simpa [z] using hjob)]
  simp only [Prim.apply]
  have hrestore : Function.update (Function.update (Function.update (clrL y [20,21,7]) 27 []) 3 []) 4 [] = s := by
    funext q
    by_cases h : q ∈ ([3,4,7,20,21,27] : List (Fin 42))
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [clrL,h3,h4,h7,h20,h21,h27]
    · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at h
      obtain ⟨a,b,d,e,f,g⟩ := h
      simp [clrL,y,x,t,a,b,d,e,f,g]
  funext q
  by_cases h28 : q = 28
  · subst q; simp [z,clrL,y,x,t,job,req,EvalRequest.request,qa,qb,c]
  · have hq := congrFun hrestore q
    by_cases h : q = 27 <;> simpa [z,Function.update_apply,h28,h] using hq

def rowP (B : ℕ) (a b : Bool) : Prog 42 :=
  .ifBit 30 (.ifBit 32 (emit B (xor a true) (xor b true)) (emit B (xor a true) b))
    (.ifBit 32 (emit B a (xor b true)) (emit B a b))

def queue (B : ℕ) : Prog 42 :=
  rowP B false false ⨾ rowP B false true ⨾ rowP B true false ⨾ rowP B true true

def job (s : Store 42) (a b : Bool) :=
  let u := xor a ((s 30).headD false)
  let v := xor b ((s 32).headD false)
  req (s 19) (s 18) (s (aTape u)) (s (bTape v)) (s (cTape (!(u && v))))

def jobs (s : Store 42) := [job s false false,job s false true,job s true false,job s true true]

structure Valid (B : ℕ) (s : Store 42) : Prop where
  blank : blanks s
  a : ∀ u, ∃ a ka, s (aTape u) = a::ka ∧ ka.length ≤ B
  b : ∀ v, ∃ b kb, s (bTape v) = b::kb ∧ kb.length ≤ B
  plain : ∀ u, (s (cTape u)).length ≤ B
  pw : (s 19).length ≤ B
  bits : (s 18).length+3 ≤ B

theorem run_rowP (B : ℕ) (a b : Bool) (s : Store 42) (hv : Valid B s) :
    run (rowP B a b) s = Function.update s 28 (s 28 ++ frame (job s a b)) := by
  have he (u v : Bool) : run (emit B u v) s = Function.update s 28 (s 28 ++ frame
      (req (s 19) (s 18) (s (aTape u)) (s (bTape v)) (s (cTape (!(u && v)))))) := by
    obtain ⟨a,ka,hk,hl⟩ := hv.a u
    obtain ⟨b,kb,hk',hl'⟩ := hv.b v
    rw [run_emit B u v s hv.blank a b ka kb hk hk' hl hl' hv.pw hv.bits (hv.plain _),hk,hk']
  cases ha : (s 30).headD false <;> cases hb : (s 32).headD false <;>
    simp only [rowP,run_ifBit,hd,ha,hb,job] <;> simp [he]

private theorem update_valid (B : ℕ) (s : Store 42) (v : List Bool) (h : Valid B s) :
    Valid B (Function.update s 28 v) := by
  constructor
  · intro q hq
    have hn : q ≠ 28 := by intro e; subst q; exact (by decide : (28 : Fin 42) ∉ [3,4,7,13,14,15,20,21,27]) hq
    simpa [hn] using h.blank q hq
  · intro u; cases u
    · simpa [aTape] using h.a false
    · simpa [aTape] using h.a true
  · intro u; cases u
    · simpa [bTape] using h.b false
    · simpa [bTape] using h.b true
  · intro u; cases u
    · simpa [cTape] using h.plain false
    · simpa [cTape] using h.plain true
  · simpa using h.pw
  · simpa using h.bits

private theorem job_update (s : Store 42) (w : List Bool) (a b : Bool) :
    job (Function.update s 28 w) a b = job s a b := by
  unfold job
  simp only [Function.update_of_ne (by decide : (30 : Fin 42) ≠ 28),
    Function.update_of_ne (by decide : (32 : Fin 42) ≠ 28)]
  cases xor a ((s 30).headD false) <;> cases xor b ((s 32).headD false) <;> simp [aTape,bTape,cTape]

theorem run_queue (B : ℕ) (s : Store 42) (h : Valid B s) :
    run (queue B) s = Function.update s 28 (s 28 ++ encodeTuple (jobs s)) := by
  rw [queue,run_seq,run_rowP _ _ _ _ h,run_seq,run_rowP _ _ _ _ (update_valid _ _ _ h),
    run_seq,run_rowP _ _ _ _ (update_valid _ _ _ (update_valid _ _ _ h)),
    run_rowP _ _ _ _ (update_valid _ _ _ (update_valid _ _ _ (update_valid _ _ _ h)))]
  simp [job_update,jobs,Prog.encodeTuple_cons,Prog.encodeTuple_nil,List.append_assoc,Function.update_idem]

theorem lf_queue (B : ℕ) : (queue B).LoopFree := by
  have hr (d k : Fin 42) (b : Bool) : (EvalRequest.writeReq d k b B).LoopFree :=
    ⟨trivial,trivial,trivial,trivial,trivial,trivial,trivial,lf_frmL ..⟩
  have he (u v : Bool) : (emit B u v).LoopFree :=
    ⟨trivial,trivial,trivial,hr ..,hr ..,lf_frmL ..,lf_frmN ..,trivial,trivial⟩
  have h (a b : Bool) : (rowP B a b).LoopFree := ⟨⟨he ..,he ..⟩,he ..,he ..⟩
  exact ⟨h ..,h ..,h ..,h ..⟩

theorem cf_queue (B : ℕ) : (queue B).CoinFree := by
  have hr (d k : Fin 42) (b : Bool) : (EvalRequest.writeReq d k b B).CoinFree := by
    simpa [EvalRequest.writeReq,Prog.CoinFree,Prog.coinFreeB] using cf_frmL d B [13,14,15]
  have he (u v : Bool) : (emit B u v).CoinFree := by
    have h := hr 20 3 false
    have h' := hr 21 4 true
    have hf := cf_frmL (27 : Fin 42) (6*B+3) [20,21,7]
    have hp := cf_frmN (28 : Fin 42) 27 (36*B+21)
    simp only [Prog.CoinFree] at *
    simp [emit,Prog.coinFreeB,h,h',hf,hp]
  have h (a b : Bool) : (rowP B a b).CoinFree := by
    simp only [Prog.CoinFree] at *
    simp [rowP,Prog.coinFreeB,he]
  simp only [Prog.CoinFree] at *
  simp [queue,Prog.coinFreeB,h]

theorem count_queue (B : ℕ) : pcount (queue B) =
    4*(4*(3+2*(7+(3*(5*B+2)+1))+(3*(5*(6*B+3)+2)+1)+(5*(36*B+21)+2)+2)+3) := by
  simp only [queue,rowP,emit,EvalRequest.writeReq,pcount,pcount_frmL,pcount_frmN,List.length_cons,List.length_nil]
  ring

end Foundations.Yao.GarbleJob
