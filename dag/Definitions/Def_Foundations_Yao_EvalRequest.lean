import Definitions.Def_Foundations_Yao_GateRoute

/-! Construct the two domain-separated PRF requests for a gate and pick its
ciphertext row from the type bits of the two routed input tokens. -/

namespace Foundations.Yao.EvalRequest

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MultiTapeTM
open Foundations.GlueP Foundations.ElGamalM GGMHM

/-- Input tapes are 3 and 4 (routed tokens), 5 (table), 18 (gate bits),
and 19 (PRF parameters). Tape 7 receives the selected ciphertext. -/
def pickRow (n : ℕ) : Prog 42 :=
  .ifBit 3 (dropL 5 (2*(2*n+1))) (Prog.nop 5) ⨾
  .ifBit 4 (dropL 5 (2*n+1)) (Prog.nop 5) ⨾ DHM.unframeN 7 5 n

def rowIndex (a b : Bool) := 2*a.toNat+b.toNat

theorem run_pickRow (n : ℕ) (s : Store 42) (a b : Bool) (ka kb : List Bool)
    (vs : List (List Bool)) (hvs : vs.length = 4) (hv : ∀ v ∈ vs, v.length = n)
    (ha : s 3 = a::ka) (hb : s 4 = b::kb) (h5 : s 5 = encodeTuple vs) :
    let i := rowIndex a b
    run (pickRow n) s = Function.update (Function.update s 7 (s 7 ++ vs.getD i [])) 5
      (encodeTuple (vs.drop (i+1))) := by
  have hi : rowIndex a b < vs.length := by cases a <;> cases b <;> simp [rowIndex,hvs]
  let i := rowIndex a b
  have hd : vs.drop i = vs[i] :: vs.drop (i+1) := (List.getElem_cons_drop hi).symm
  let x := encodeTuple (vs.drop i)
  let t := Function.update s (5 : Fin 42) x
  let P : Prog 42 := .ifBit 3 (dropL 5 (2*(2*n+1))) (Prog.nop 5)
  let Q : Prog 42 := .ifBit 4 (dropL 5 (2*n+1)) (Prog.nop 5)
  have he : run (P ⨾ Q) s = t := by
    cases a <;> cases b <;>
      simp [P,Q,run_seq,run_ifBit,run_dropL,run_nop,ha,hb,t,x,i,rowIndex,h5,
        ← WireRoute.drop_bank n _ vs hv,List.drop_drop,Function.update_idem] <;>
      first | rw [← h5,Function.update_eq_self] | congr 2 <;> omega
  change run (DHM.unframeN 7 5 n) (run (P ⨾ Q) s) = _
  rw [he]
  have hr := DHM.run_unframeN (o := (7 : Fin 42)) (x := 5) (by decide) vs[i]
    (encodeTuple (vs.drop (i+1))) t (by
      change encodeTuple (vs.drop i) = _
      exact congrArg encodeTuple hd)
  rw [hv _ (List.getElem_mem ..)] at hr
  rw [hr,List.getD_eq_getElem _ _ hi]
  funext q
  by_cases h : q = 5
  · subst q; simp [i]
  by_cases h' : q = 7
  · subst q; simp [t,i]
  · simp [t,h,h']

def writeReq (dest key : Fin 42) (pos : Bool) (B : ℕ) : Prog 42 :=
  .prim (.copy 13 19) ⨾ .prim (.copy 14 key) ⨾ .prim (.tail 14) ⨾
  .prim (.copy 15 18) ⨾ .prim (.snocHead 15 3) ⨾ .prim (.snocHead 15 4) ⨾
  .prim (.snoc 15 pos) ⨾ frmL dest B [13,14,15]

theorem run_writeReq (dest key : Fin 42) (pos : Bool) (B : ℕ) (s : Store 42)
    (hd : dest ∉ ([13,14,15] : List (Fin 42))) (hk : key ≠ 13)
    (a b : Bool) (ka kb : List Bool) (hA : s 3 = a::ka) (hB : s 4 = b::kb)
    (hs : (s 19).length ≤ B) (ht : (s key).tail.length ≤ B) (hj : (s 18).length+3 ≤ B)
    (h13 : s 13 = []) (h14 : s 14 = []) (h15 : s 15 = []) :
    run (writeReq dest key pos B) s = Function.update s dest
      (s dest ++ encodeTuple [s 19,(s key).tail,s 18 ++ [a,b,pos]]) := by
  let u := Function.update (Function.update (Function.update s (13 : Fin 42) (s 19))
    14 (s key).tail) 15 (s 18 ++ [a,b,pos])
  have hu : run (writeReq dest key pos B) s = run (frmL dest B [13,14,15]) u := by
    simp only [writeReq,run_seq,run_prim,Prim.apply]
    congr 1
    simp [u,hk,hA,hB,Function.update_idem,List.append_assoc]
  have hd13 : dest ≠ 13 := by intro h; simp [h] at hd
  have hd14 : dest ≠ 14 := by intro h; simp [h] at hd
  have hd15 : dest ≠ 15 := by intro h; simp [h] at hd
  rw [hu,run_frmL_full _ _ _ _ (by decide) hd (by
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl
    · simpa [u] using hs
    · simpa [u] using ht
    · simpa [u] using hj)]
  have hclr : clrL u [13,14,15] = s := by
    funext q
    by_cases h : q = 13
    · subst q; simp [clrL,h13]
    by_cases h' : q = 14
    · subst q; simp [clrL,h14]
    by_cases h'' : q = 15
    · subst q; simp [clrL,h15]
    · simp [clrL,u,h,h',h'']
  rw [hclr]
  simp [u,hd13,hd14,hd15]

def core (n B : ℕ) : Prog 42 :=
  pickRow n ⨾ writeReq 20 3 false B ⨾ writeReq 21 4 true B ⨾ frmL 41 (6*B+3) [20,21,7]

theorem lf_core (n B : ℕ) : (core n B).LoopFree := by
  have h (d k : Fin 42) (b : Bool) : (writeReq d k b B).LoopFree :=
    ⟨trivial,trivial,trivial,trivial,trivial,trivial,trivial,lf_frmL ..⟩
  exact ⟨⟨⟨lf_dropL ..,trivial⟩,⟨lf_dropL ..,trivial⟩,DHM.lf_unframeN ..⟩,h ..,h ..,lf_frmL ..⟩

theorem cf_core (n B : ℕ) : (core n B).CoinFree := by
  have h (d k : Fin 42) (b : Bool) : (writeReq d k b B).CoinFree := by
    have hf := cf_frmL d B [13,14,15]
    simpa [writeReq,Prog.CoinFree,Prog.coinFreeB] using hf
  have hp : (pickRow n).CoinFree := by
    have ha := cf_dropL (5 : Fin 42) (2*(2*n+1))
    have hb := cf_dropL (5 : Fin 42) (2*n+1)
    have hu := DHM.cf_unframeN (7 : Fin 42) 5 n
    simp only [Prog.CoinFree] at *
    simp [pickRow,Prog.coinFreeB,Prog.nop,ha,hb,hu]
  have hq := cf_frmL (41 : Fin 42) (6*B+3) [20,21,7]
  have ha := h 20 3 false
  have hb := h 21 4 true
  simp only [Prog.CoinFree] at *
  simp [core,Prog.coinFreeB,ha,hb,hp,hq]

noncomputable def machine (n B : ℕ) := parseM [19,18,3,4,5] (core n B) (20*B+20) (50*B+50)

def request (pw bits : List Bool) (a b : Bool) (ka kb c : List Bool) :=
  encodeTuple [encodeTuple [pw,ka,bits ++ [a,b,false]],encodeTuple [pw,kb,bits ++ [a,b,true]],c]

theorem run_machine (n B : ℕ) (pw bits : List Bool) (a b : Bool) (ka kb : List Bool) (vs : List (List Bool))
    (hvs : vs.length = 4) (hv : ∀ v ∈ vs, v.length = n) (hp : pw.length ≤ B)
    (hj : bits.length+3 ≤ B) (hka : ka.length ≤ B) (hkb : kb.length ≤ B) (hn : n ≤ B) :
    (machine n B).run (encodeTuple [pw,bits,a::ka,b::kb,encodeTuple vs]) =
      PMF.pure (request pw bits a b ka kb (vs.getD (rowIndex a b) [])) := by
  let s := ld ([19,18,3,4,5] : List (Fin 42)) [pw,bits,a::ka,b::kb,encodeTuple vs]
  let i := rowIndex a b
  let z := vs.getD i []
  let s1 := Function.update (Function.update s (7 : Fin 42) (s 7 ++ z)) 5 (encodeTuple (vs.drop (i+1)))
  let qa := encodeTuple [pw,ka,bits ++ [a,b,false]]
  let qb := encodeTuple [pw,kb,bits ++ [a,b,true]]
  let s2 := Function.update s1 (20 : Fin 42) qa
  let s3 := Function.update s2 (21 : Fin 42) qb
  have hi : i < vs.length := by cases a <;> cases b <;> simp [i,rowIndex,hvs]
  have hz : z.length = n := by rw [show z = vs[i] from List.getD_eq_getElem _ _ hi]; exact hv _ (List.getElem_mem ..)
  have hl := Glue.length_encodeTuple_eq vs n hv
  rw [hvs] at hl
  have h1 : run (pickRow n) s = s1 :=
    run_pickRow n s a b ka kb vs hvs hv (by simp [s,ld,updApp]) (by simp [s,ld,updApp]) (by simp [s,ld,updApp])
  have h2 : run (writeReq 20 3 false B) s1 = s2 := by
    rw [run_writeReq _ _ _ B s1 (by decide) (by decide) a b ka kb] <;> simp [s2,s1,s,ld,updApp,qa,hp,hj,hka]
  have h3 : run (writeReq 21 4 true B) s2 = s3 := by
    rw [run_writeReq _ _ _ B s2 (by decide) (by decide) a b ka kb] <;> simp [s3,s2,s1,s,ld,updApp,qb,hp,hj,hkb]
  have hqa : qa.length ≤ 6*B+3 := by simp [qa,PRFMAC.length_three]; omega
  have hqb : qb.length ≤ 6*B+3 := by simp [qb,PRFMAC.length_three]; omega
  let words := [pw,bits,a::ka,b::kb,encodeTuple vs]
  have hw : ∀ w ∈ words, w.length < 20*B+20 := by
    intro w hw
    simp only [words,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> first | omega | simpa only [List.length_cons] using (show _ by omega)
  have hraw : (encodeTuple words).length ≤ 50*B+50 := by
    simp only [words,Prog.encodeTuple_cons,Prog.encodeTuple_nil,List.length_nil,List.length_append,
      MultiTapeTM.length_frame,List.length_cons]; omega
  rw [machine,run_parseM _ (by unfold Reserved; decide) _ (lf_core ..) (cf_core ..) _ _ _ rfl hw hraw]
  change PMF.pure (run (core n B) s 41) = _
  rw [core,run_seq,h1,run_seq,h2,run_seq,h3,run_frmL_full _ _ _ _ (by decide) (by decide) (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp [s3,s2,s1,s,ld,updApp,hqa,hqb,hz] <;> omega)]
  simp [s3,s2,s1,s,ld,updApp,qa,qb,request,z,i]

theorem count_core (n B : ℕ) : pcount (core n B) =
    (2*(2*n+1)+3 + (2*n+1+3) + (3*n+1)) + 2*(7+(3*(5*B+2)+1)) +
      (3*(5*(6*B+3)+2)+1) := by
  simp only [core,pickRow,writeReq,pcount,Prog.nop,pcount_dropL,DHM.pcount_unframeN,pcount_frmL,
    List.length_cons,List.length_nil]
  ring

theorem cost_machine (n B : ℕ) : (machine n B).cost ≤
    KM*(50*B+50+5*(8*(20*B+20)+2)+pcount (core n B)+2)^2 :=
  cost_parseM_le [19,18,3,4,5] (lf_core ..) _ _

theorem deterministic_machine (n B : ℕ) : (machine n B).Deterministic := by
  apply Kit.deterministic_machineC (XProg.prog (parseP _ _ _))
  have h := cf_core n B
  have hr := cf_rdL (0 : Fin 42) 39 (20*B+20) ([19,18,3,4,5] : List (Fin 42))
  change (parseP _ _ _).CoinFree
  simp only [Prog.CoinFree] at *
  simp [parseP,Prog.coinFreeB,h,hr]

end Foundations.Yao.EvalRequest
