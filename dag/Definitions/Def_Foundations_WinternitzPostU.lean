import Definitions.Def_Foundations_WinternitzR_Reduction
import Definitions.Def_Foundations_HashSign_Uniform
import Definitions.Def_Foundations_LamportPostU

/-! # A polynomial Winternitz forgery extractor for positive chain depth -/
namespace Foundations.WinternitzPostU
open SigabaNeo SigabaNeo.Inline SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open Foundations.Winternitz Foundations.WinternitzR Foundations.GlueP Foundations.GGMHM Foundations.ElGamalM

def N (p : Params) := canonLenW p + 2 + 2*stLenW p

def schema (p : Params) := LamportCanonU.framePat (List.replicate p.msgLen none) ++
  LamportCanonU.framePat (LamportCanonU.fields (List.replicate p.len none) p.chains)

open LamportCanonU in
theorem canonical (p : Params) (o : List Bool) : LamportCanonU.FitsWord (schema p) o ↔ Canon p o := by
  rw [schema,match_append]
  constructor
  · rintro ⟨u,v,rfl,hu,hv⟩
    obtain ⟨m,rfl,hm⟩ := (match_frame ..).mp hu
    obtain ⟨z,rfl,hz⟩ := (match_frame ..).mp hv
    obtain ⟨ss,rfl,hl,hs⟩ := (match_fields ..).mp hz
    exact ⟨m,ss,by simp [encodeTuple_cons,encodeTuple_nil],(wild ..).mp hm,hl,
      fun x hx => (wild ..).mp (hs x hx)⟩
  · rintro ⟨m,ss,rfl,hm,hl,hs⟩
    exact ⟨_,_,by simp [encodeTuple_cons,encodeTuple_nil],(match_frame ..).mpr ⟨m,rfl,(wild ..).mpr hm⟩,
      (match_frame ..).mpr ⟨_,rfl,(match_fields ..).mpr ⟨ss,rfl,hl,fun x hx => (wild ..).mpr (hs x hx)⟩⟩⟩


theorem schema_length (p : Params) : (schema p).length=canonLenW p := by
  simp [schema,LamportCanonU.frame_length,LamportCanonU.fields_length,canonLenW]

/-- Consume one whole block of d unary positions for each skipped signature word. -/
def slot (n d : ℕ) : ℕ → Prog 42
  | 0 => .prim (.clear 41)
  | k+1 => dropL 4 (d-1) ⨾ .ifBlank 4 (rdN 41 12 39 (n+1))
      (.prim (.tail 4) ⨾ dropL 12 (2*n+1) ⨾ slot n d k)

theorem slot_run (n d : ℕ) (hd : 0<d) (ss : List (List Bool)) (j : ℕ) (s : Store 42)
    (hw : ∀ z∈ss,z.length=n) (h4 : s 4=List.replicate j true)
    (h12 : s 12=encodeTuple ss) (h39 : s 39=[]) (h41 : s 41=[]) :
    run (slot n d ss.length) s 41=ss.getD (j/d) [] := by
  induction ss generalizing j s with
  | nil => simp [slot,run_prim,Prim.apply]
  | cons x xs ih =>
    have hx := hw x (by simp)
    have hrest : ∀ z∈xs,z.length=n := fun z hz => hw z (by simp [hz])
    simp only [List.length_cons,slot,run_seq,run_dropL,run_ifBlank,Function.update_self,h4,List.drop_replicate]
    by_cases hj : j<d
    · have he : j-(d-1)=0 := by omega
      simp only [he,List.replicate_zero,ite_true,Nat.div_eq_of_lt hj]
      rw [run_rdN (by decide) (by decide) (by decide) x (encodeTuple xs) _ _
        (by simpa [encodeTuple_cons] using h12) (by simpa using h39) (by omega)]
      simp [h41]
    · have he : j-(d-1)=(j-d)+1 := by omega
      simp only [he,List.replicate_succ,List.cons_ne_nil,ite_false,run_seq,run_prim,Prim.apply,Function.update_self,
        List.tail_cons,Function.update_idem,run_dropL]
      have e : (s 12).drop (2*n+1)=encodeTuple xs := by
        rw [h12,encodeTuple_cons];exact List.drop_left' (by rw [length_frame,hx])
      have hj' : j/d=(j-d)/d+1 := by
        conv_lhs => rw [show j=(j-d)+d from by omega,Nat.add_div_right _ hd]
      rw [hj',List.getD_cons_succ]
      apply ih _ _ hrest <;> simp_all

theorem lf_slot (n d : ℕ) : ∀ k,(slot n d k).LoopFree
  | 0 => trivial
  | k+1 => ⟨lf_dropL ..,lf_rdN ..,trivial,lf_dropL ..,lf_slot n d k⟩

theorem cf_slot (n d k : ℕ) : (slot n d k).CoinFree := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := cf_rdN (41 : Fin 42) 12 39 (n+1)
    have a := cf_dropL (4 : Fin 42) (d-1)
    have b := cf_dropL (12 : Fin 42) (2*n+1)
    simp only [CoinFree] at *
    simp [slot,coinFreeB,h,a,b,ih]

theorem count_slot (n d k : ℕ) : pcount (slot n d k)= k*((d-1)+10*n+15)+1 := by
  induction k with
  | zero => simp [slot,pcount]
  | succ k ih => simp only [slot,pcount,pcount_rdN,pcount_dropL,ih];ring

def B (p : Params) := 4*(N p+1)

def extract (p : Params) : Prog 42 :=
  .prim (.clear 41) ⨾ rdL 2 39 (B p) [3,4,5,6] ⨾ rdL 1 39 (B p) [10,12] ⨾ slot p.len p.iters p.chains

def guard (p : Params) : Prog 42 :=
  .prim (.copy 30 1) ⨾ LamportCanonU.test (schema p) ⨾
    .ifBlank 41 (.prim (.clear 41)) (extract p)

theorem lf_guard (p : Params) : (guard p).LoopFree :=
  ⟨trivial,LamportCanonU.lf_test _,trivial,trivial,lf_rdL ..,lf_rdL ..,lf_slot ..⟩
theorem cf_guard (p : Params) : (guard p).CoinFree := by
  have a := LamportCanonU.cf_test (schema p)
  have b := cf_rdL (2 : Fin 42) 39 (B p) [3,4,5,6]
  have c := cf_rdL (1 : Fin 42) 39 (B p) [10,12]
  have d := cf_slot p.len p.iters p.chains
  simp only [CoinFree] at *
  simp [guard,extract,coinFreeB,a,b,c,d]

noncomputable def checkM (p : Params) := parseM [1,2] (guard p) (B p) (B p)

theorem check_run (p : Params) (hd : 0<p.iters) (o u : List Bool) (hl : o.length + u.length ≤ N p)
    (good : Canon p o → ∃ s : LamportR.St, u=LamportR.encSt s ∧ InvW p s) :
    ∀ j, (∀ s : LamportR.St, u=LamportR.encSt s → s.2.1=j) →
      (checkM p).run (encodeTuple [o,u]) = PMF.pure (post p j o) := by
  intro j hj
  have lw : (encodeTuple [o,u]).length < B p := by simp [PRFMAC.length_two,B]; omega
  let s : Store 42 := ld [1,2] [o,u]
  let sc := Function.update s 30 o
  let st := run (LamportCanonU.test (schema p)) sc
  have ha := LamportCanonU.test_correct (schema p) sc
  simp only [canonical] at ha
  have at' : ∀ i : Fin 42,i≠30 → i≠41 → st i = s i := by
    intro i hi hi'; simpa [st,sc,hi] using LamportPostU.other (schema p) sc i hi hi'
  rw [checkM,run_parseM _ (by unfold Reserved;decide) _ (lf_guard _) (cf_guard _) _ _ _ rfl
    (fun _ h => (LamportTapeHandler.component_le _ _ h).trans_lt lw) lw.le]
  change PMF.pure (run (guard p) s 41) = _
  rw [guard,run_seq,run_seq]
  change PMF.pure (run (.ifBlank 41 (.prim (.clear 41)) (extract p)) st 41) = _
  rw [run_ifBlank]
  by_cases hc : Canon p o
  · obtain ⟨v,rfl,hv⟩ := good hc
    obtain ⟨m,ss,rfl,hm,hs,hw⟩ := hc
    have hc : Canon p (encodeTuple [m,encodeTuple ss]) := ⟨m,ss,rfl,hm,hs,hw⟩
    have h41 : st 41=[true] := ha.1.mpr hc
    rw [if_neg (by simp [h41])]
    let a := Function.update st 41 []
    let ws := LamportTapeHandler.words v
    let b := Function.update (updApp a [3,4,5,6] ws) 2 []
    let c := Function.update (updApp b [10,12] [m,encodeTuple ss]) 1 []
    have h0 : a 2=LamportR.encSt v := by simp (disch := decide) [a,at',s,ld,updApp]
    have h39 : a 39=[] := by simp (disch := decide) [a,at',s,ld,updApp]
    have hvlen : (encodeTuple ws).length < B p := by
      change (LamportR.encSt v).length < _
      dsimp [B]; omega
    have h1 : run (rdL 2 39 (B p) [3,4,5,6]) a=b := by
      apply run_rdL (by decide) _ _ ws [] _ rfl (by decide) (by decide)
        (fun _ h => (LamportTapeHandler.component_le _ _ h).trans_lt hvlen) _ h39
      simpa [ws,LamportTapeHandler.words,LamportR.encSt,unary] using h0
    have h2 : run (rdL 1 39 (B p) [10,12]) b=c := by
      apply run_rdL (by decide) _ _ [m,encodeTuple ss] [] _ rfl (by decide) (by decide)
        (fun z hz => (LamportTapeHandler.component_le _ _ hz).trans_lt (by dsimp [B];omega))
      · simp (disch := decide) [b,ws,LamportTapeHandler.words,updApp,a,at',s,ld]
      · simp [b,ws,LamportTapeHandler.words,updApp,h39]
    have hslot : run (slot p.len p.iters ss.length) c 41 = ss.getD (chainOf p v.2.1) [] := by
      apply slot_run _ _ hd _ _ _ hw
      all_goals simp (disch := decide) [c,b,ws,LamportTapeHandler.words,updApp,a,at',s,ld,unary]
    rw [extract,run_seq,run_prim]
    change PMF.pure (run _ (run (rdL 2 39 (B p) [3,4,5,6]) a) 41) = _
    rw [h1,run_seq,h2,← hs,hslot]
    have hm' := Lamport.decodeArgs_encodeTuple [m,encodeTuple ss]
    change decodeArgs 2 _ = _ at hm'
    simp [post,hc,hm',← hs,Lamport.decodeArgs_encodeTuple,hj v rfl]
  · have h41 : st 41=[] := ha.2.mpr hc
    simp [h41,run_prim,Prim.apply,post,hc]

noncomputable def machine (p : Params) :=
  (truncMP (N p)).andThenLin ((LamportPostU.decodeM (N p)).andThenLin (checkM p))

theorem machine_run (p : Params) (o : List Bool) (v : LamportR.St) (hv : InvW p v) (hd : 0<p.iters) :
    (machine p).run (pairOut o (LamportR.encSt v)) = PMF.pure (post p v.2.1 o) := by
  rw [machine,Machine.run_andThenLin,run_truncMP,PMF.pure_bind]
  by_cases hl : (pairOut o (LamportR.encSt v)).length ≤ N p
  · simp only [Glue.cut,hl,ite_true,id_eq,Machine.run_andThenLin,LamportPostU.safe_run _ _ _ hl,PMF.pure_bind]
    exact check_run p hd o _ (by rw [LamportR.length_pairOut] at hl;omega) (fun _ => ⟨v,rfl,hv⟩) _
      (fun s h => (LamportR.encSt_pos h).symm)
  · have hc : ¬ Canon p o := by
      intro hc
      apply hl
      rw [LamportR.length_pairOut,canon_lengthW p hc,N]
      have := WinternitzR.length_encSt_le p v hv; omega
    simp only [Glue.cut,hl,ite_false,Machine.run_andThenLin,LamportPostU.safe_nil,PMF.pure_bind]
    have he : ¬ Canon p [] := by
      intro h
      have hh := canon_lengthW p h
      simp [canonLenW] at hh
    have h := check_run p hd [] [] (by simp) (fun h => False.elim (he h)) 0 (by
      intro s h
      have hh := congrArg List.length h
      rw [LamportR.length_encSt] at hh
      simp at hh)
    simpa [post,he,hc] using h

def checkCost (p : Params) :=
  let b := B p
  KM*(b+2*(8*b+2)+1+(5*canonLenW p+4)+1+1+1+
    (4*(8*b+2)+1)+(2*(8*b+2)+1)+(p.chains*((p.iters-1)+10*p.len+15)+1)+2)^2

theorem check_cost (p : Params) : (checkM p).cost ≤ checkCost p := by
  apply (cost_parseM_le [1,2] (lf_guard p) _ _).trans
  unfold checkCost
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  have h := LamportCanonU.count_test (schema p)
  rw [schema_length] at h
  simp only [guard,extract,pcount,pcount_rdL,count_slot,List.length_nil,List.length_cons]
  omega

def factor (p : Params) := 500000*((KM+6*3^42*65*241)*(3*N p+6)^2) *
    (500000*(KM*(N p+(4*N p+1)+(11*N p+1)+(4*N p+1)+2*(5*N p+2)+6)^2)*checkCost p)

theorem machine_cost (p : Params) : (machine p).cost ≤ factor p := by
  have hd : (LamportPostU.decodeM (N p)).cost ≤ KM*(N p+(4*N p+1)+(11*N p+1)+(4*N p+1)+2*(5*N p+2)+6)^2 := by
    apply (cost_pM_le _ (LamportPostU.lf_safe _) _).trans
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    simp only [LamportPostU.safeP,LamportPostU.unpackP,HashSignHQ.progU,pcount,HashSignLoops.pcount_revN,
      HashSignLoops.pcount_ddN,pcount_frmN,pcount_putW,PRFMAC.length_two,List.length_nil]
    omega
  apply (Machine.cost_andThenLin_le_mul ..).trans
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (cost_truncMP _))
    ((Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hd) (check_cost p)))


theorem adv_length (p : Params) : advLenW p =
    2*(2*p.secBits+4*p.msgLen+4)+2*(p.chains*(2*p.len+1))+2 := by
  let ys := List.replicate p.chains (List.replicate p.len false)
  have h := Glue.length_encodeTuple_eq ys p.len (by
    intro y hy
    rw [(List.mem_replicate.mp hy).2]
    simp)
  rw [advLenW,advInput,PRFMAC.length_two]
  change 2*(Signature.paramsWord (sigParams p)).length+2*(encodeTuple ys).length+2=_
  rw [h,Signature.paramsWord,PRFMAC.length_two]
  simp [sigParams,encFinset,unary,ys,encodeTuple_single]
  <;> ring

open HashSignU in
theorem machine_uniform : ∃ K d : ℕ, ∀ p : Params,
    (machine p).cost ≤ K*(p.secBits+p.len+p.msgLen+p.iters+p.chains+1)^d := by
  apply Exists.intro;apply Exists.intro;intro p
  let Z := p.secBits+p.len+p.msgLen+p.iters+p.chains+1
  have hZ : 1≤Z := by dsimp [Z];omega
  have h1 : p.secBits≤1*Z^1 := by simp [Z];omega
  have h2 : p.len≤1*Z^1 := by simp [Z];omega
  have h3 : p.msgLen≤1*Z^1 := by simp [Z];omega
  have h4 : p.iters≤1*Z^1 := by simp [Z];omega
  have h5 : p.chains≤1*Z^1 := by simp [Z];omega
  have h6 : p.iters-1≤1*Z^1 := by simp [Z];omega
  apply (machine_cost p).trans
  change factor p ≤ _ * Z ^ _
  unfold factor checkCost B N canonLenW stLenW
  simp only [adv_length]
  repeat' (first | with_reducible assumption | with_reducible apply pb_pow |
    with_reducible apply pb_mul | with_reducible apply pb_add hZ | exact pc _)

end Foundations.WinternitzPostU
