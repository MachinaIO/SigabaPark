import Definitions.Def_Foundations_LamportCanonU
import Definitions.Def_Foundations_HashSign_HPStages
import Definitions.Def_Foundations_GlueP_Bounded

/-! # The bounded postprocessor for a one-time Lamport forgery -/
namespace Foundations.LamportPostU
open SigabaNeo SigabaNeo.Inline SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open Foundations.Lamport Foundations.LamportR Foundations.GlueP Foundations.GGMHM Foundations.ElGamalM

def N (p : Params) := canonLen p + 2 + 2*stLen p

def unpackP (L : ℕ) : Prog 42 := HashSignHQ.progU L ⨾ .prim (.copy 41 1)
noncomputable def unpack (L : ℕ) := pM (unpackP L) L

theorem lf_unpack (L : ℕ) : (unpackP L).LoopFree := ⟨HashSignHQ.lf_progU _,trivial⟩
theorem cf_unpack (L : ℕ) : (unpackP L).CoinFree := by
  simpa [unpackP,CoinFree,coinFreeB] using HashSignHQ.cf_progU L

theorem unpack_run (L : ℕ) (o u : List Bool) (hl : (pairOut o u).length≤L) :
    (unpack L).run (pairOut o u) = PMF.pure (encodeTuple [o,u]) := by
  rw [unpack,run_pM_law _ (lf_unpack _) _ _ hl,law_eq_run_of_coinFree _ (cf_unpack _),PMF.pure_map]
  have h := HashSignHQ.out_U L o u hl
  have e : Function.update (inputStore (0 : Fin 42) (pairOut o u)) 2 [] = inputStore 0 (pairOut o u) := by
    exact Function.update_eq_self ..
  rw [e] at h
  simpa [unpackP,run_seq,run_prim,Prim.apply,encodeTuple_cons,encodeTuple_nil,ElG.coreT,run_nop] using congrArg PMF.pure h

theorem unpack_cost (L : ℕ) : (unpack L).cost ≤ KM*(L+(4*L+1)+(11*L+1)+(4*L+1)+2*(5*L+2)+2)^2 := by
  apply (cost_pM_le _ (lf_unpack L) L).trans (le_of_eq ?_)
  simp only [unpackP,HashSignHQ.progU,pcount,HashSignLoops.pcount_revN,HashSignLoops.pcount_ddN,pcount_frmN]
  ring

theorem other (p : LamportCanonU.Pattern) (s : Store 42) (i : Fin 42) (ha : i≠30) (hb : i≠41) :
    run (LamportCanonU.test p) s i = s i := by
  induction p generalizing s with
  | nil =>
    simp only [LamportCanonU.test,run_ifBlank]; split_ifs <;>
      simp [LamportCanonU.acceptP,LamportCanonU.failP,run_putW,run_prim,Prim.apply,hb]
  | cons a p ih =>
    cases a with
    | none =>
      simp only [LamportCanonU.test,run_ifBlank]; split_ifs <;>
        simp [LamportCanonU.failP,run_seq,ih,run_prim,Prim.apply,ha,hb]
    | some b =>
      cases b <;> simp only [LamportCanonU.test,run_ifBlank,run_ifBit] <;> split_ifs <;>
        simp [LamportCanonU.failP,run_seq,ih,run_prim,Prim.apply,ha,hb]

/-- One word per pair of consecutive Lamport positions. -/
def slot (n : ℕ) : ℕ → Prog 42
  | 0 => .prim (.clear 41)
  | k+1 => .ifBlank 4 (rdN 41 12 39 (n+1))
      (.prim (.tail 4) ⨾ .ifBlank 4 (rdN 41 12 39 (n+1))
        (.prim (.tail 4) ⨾ dropL 12 (2*n+1) ⨾ slot n k))

theorem slot_run (n : ℕ) (ss : List (List Bool)) (j : ℕ) (s : Store 42)
    (hw : ∀ z∈ss,z.length=n) (hj : j<2*ss.length) (h4 : s 4=List.replicate j true)
    (h12 : s 12=encodeTuple ss) (h39 : s 39=[]) (h41 : s 41=[]) :
    run (slot n ss.length) s 41 = ss.getD (j/2) [] := by
  induction ss generalizing j s with
  | nil => simp at hj
  | cons x xs ih =>
    have hx := hw x (by simp)
    have hrest : ∀ z∈xs,z.length=n := fun z hz => hw z (by simp [hz] : z∈x::xs)
    have hrd (u : Store 42) (hu : u 12=encodeTuple (x::xs)) (h39' : u 39=[]) (h41' : u 41=[]) :
        run (rdN 41 12 39 (n+1)) u 41=x := by
      rw [run_rdN (by decide) (by decide) (by decide) x (encodeTuple xs) _ _ (by rw [hu,encodeTuple_cons])
        h39' (by omega)]
      simp [h41']
    cases j with
    | zero => simp [slot,run_ifBlank,h4,hrd s h12 h39 h41]
    | succ j =>
      simp only [List.length_cons,slot,run_ifBlank,h4,List.replicate_succ,List.cons_ne_nil,ite_false,
        run_seq,run_prim,Prim.apply,Function.update_self,List.tail_cons]
      cases j with
      | zero => simpa [h4] using hrd (Function.update s 4 []) (by simpa using h12)
                  (by simpa using h39) (by simpa using h41)
      | succ j =>
        simp only [List.replicate_succ,List.cons_ne_nil,ite_false,run_seq,run_prim,Prim.apply,
          Function.update_self,List.tail_cons,Function.update_idem,run_dropL]
        have e : (s 12).drop (2*n+1)=encodeTuple xs := by
          rw [h12,encodeTuple_cons]; exact List.drop_left' (by rw [length_frame,hx])
        have hg : (j+1+1)/2 = j/2+1 := by omega
        rw [hg,List.getD_cons_succ]
        apply ih _ _ hrest (by simp at hj;omega) <;> simp_all

theorem lf_slot (n : ℕ) : ∀ k,(slot n k).LoopFree
  | 0 => trivial
  | k+1 => ⟨lf_rdN ..,trivial,lf_rdN ..,trivial,lf_dropL ..,lf_slot n k⟩

theorem cf_slot (n k : ℕ) : (slot n k).CoinFree := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := cf_rdN (41 : Fin 42) 12 39 (n+1)
    have d := cf_dropL (12 : Fin 42) (2*n+1)
    simp only [CoinFree] at *
    simp [slot,coinFreeB,h,d,ih]

theorem count_slot (n k : ℕ) : pcount (slot n k)=k*(18*n+26)+1 := by
  induction k with
  | zero => simp [slot,pcount]
  | succ k ih =>
    simp only [slot,pcount,pcount_rdN,pcount_dropL,ih]
    ring

def B (p : Params) := 4*(N p+1)

def extract (p : Params) : Prog 42 :=
  .prim (.clear 41) ⨾ rdL 2 39 (B p) [3,4,5,6] ⨾ rdL 1 39 (B p) [10,12] ⨾ slot p.len p.msgLen

def guard (p : Params) : Prog 42 :=
  .prim (.copy 30 1) ⨾ LamportCanonU.test (LamportCanonU.schema p) ⨾
    .ifBlank 41 (.prim (.clear 41)) (extract p)

theorem lf_guard (p : Params) : (guard p).LoopFree :=
  ⟨trivial,LamportCanonU.lf_test _,trivial,trivial,lf_rdL ..,lf_rdL ..,lf_slot ..⟩
theorem cf_guard (p : Params) : (guard p).CoinFree := by
  have a := LamportCanonU.cf_test (LamportCanonU.schema p)
  have b := cf_rdL (2 : Fin 42) 39 (B p) [3,4,5,6]
  have c := cf_rdL (1 : Fin 42) 39 (B p) [10,12]
  have d := cf_slot p.len p.msgLen
  simp only [CoinFree] at *
  simp [guard,extract,coinFreeB,a,b,c,d]

noncomputable def checkM (p : Params) := parseM [1,2] (guard p) (B p) (B p)

theorem check_run (p : Params) (o u : List Bool) (hl : o.length + u.length ≤ N p)
    (good : Canon p o → ∃ s, u=encSt s ∧ InvSt p s) :
    ∀ j, (∀ s, u=encSt s → s.2.1=j) →
      (checkM p).run (encodeTuple [o,u]) = PMF.pure (postN p j o) := by
  intro j hj
  have lw : (encodeTuple [o,u]).length < B p := by simp [PRFMAC.length_two,B]; omega
  let s : Store 42 := ld [1,2] [o,u]
  let sc := Function.update s 30 o
  let st := run (LamportCanonU.test (LamportCanonU.schema p)) sc
  have ha := LamportCanonU.test_schema p sc
  have at' : ∀ i : Fin 42,i≠30 → i≠41 → st i = s i := by
    intro i hi hi'; simpa [st,sc,hi] using other (LamportCanonU.schema p) sc i hi hi'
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
    rw [if_neg (by simp [h41]),postN,if_pos hc]
    let a := Function.update st 41 []
    let ws := LamportTapeHandler.words v
    let b := Function.update (updApp a [3,4,5,6] ws) 2 []
    let c := Function.update (updApp b [10,12] [m,encodeTuple ss]) 1 []
    have h0 : a 2=encSt v := by simp (disch := decide) [a,at',s,ld,updApp]
    have h39 : a 39=[] := by simp (disch := decide) [a,at',s,ld,updApp]
    have hvlen : (encodeTuple ws).length < B p := by
      change (encSt v).length < _
      dsimp [B]; omega
    have h1 : run (rdL 2 39 (B p) [3,4,5,6]) a=b := by
      apply run_rdL (by decide) _ _ ws [] _ rfl (by decide) (by decide)
        (fun _ h => (LamportTapeHandler.component_le _ _ h).trans_lt hvlen) _ h39
      simpa [ws,LamportTapeHandler.words,encSt,unary] using h0
    have h2 : run (rdL 1 39 (B p) [10,12]) b=c := by
      apply run_rdL (by decide) _ _ [m,encodeTuple ss] [] _ rfl (by decide) (by decide)
        (fun z hz => (LamportTapeHandler.component_le _ _ hz).trans_lt (by dsimp [B];omega))
      · simp (disch := decide) [b,ws,LamportTapeHandler.words,updApp,a,at',s,ld]
      · simp [b,ws,LamportTapeHandler.words,updApp,h39]
    have hslot : run (slot p.len ss.length) c 41 = ss.getD (v.2.1/2) [] := by
      apply slot_run _ _ _ _ hw (by rw [hs];exact hv.pos)
      all_goals simp (disch := decide) [c,b,ws,LamportTapeHandler.words,updApp,a,at',s,ld,unary]
    rw [extract,run_seq,run_prim]
    change PMF.pure (run _ (run (rdL 2 39 (B p) [3,4,5,6]) a) 41) = _
    rw [h1,run_seq,h2,← hs,hslot]
    have hm' := decodeArgs_encodeTuple [m,encodeTuple ss]
    change decodeArgs 2 _ = _ at hm'
    simp [post,hm',← hs,decodeArgs_encodeTuple,hj v rfl]
  · have h41 : st 41=[] := ha.2.mpr hc
    simp [h41,run_prim,Prim.apply,postN,hc]

def safeP (L : ℕ) : Prog 42 :=
  .ifBlank 0 (putW 41 (encodeTuple [[],[]])) (unpackP L)

theorem lf_safe (L : ℕ) : (safeP L).LoopFree := ⟨loopFree_putW ..,lf_unpack _⟩
theorem cf_safe (L : ℕ) : (safeP L).CoinFree := by
  have a := coinFree_putW (41 : Fin 42) (encodeTuple [[],[]])
  have b := cf_unpack L
  simp only [CoinFree] at *
  simp [safeP,coinFreeB,a,b]

noncomputable def decodeM (L : ℕ) := pM (safeP L) L

theorem safe_run (L : ℕ) (o u : List Bool) (hl : (pairOut o u).length ≤ L) :
    (decodeM L).run (pairOut o u) = PMF.pure (encodeTuple [o,u]) := by
  have h := unpack_run L o u hl
  rw [unpack,run_pM_law _ (lf_unpack _) _ _ hl,law_eq_run_of_coinFree _ (cf_unpack _),PMF.pure_map] at h
  rw [decodeM,run_pM_law _ (lf_safe _) _ _ hl,law_eq_run_of_coinFree _ (cf_safe _),PMF.pure_map]
  simpa [safeP,run_ifBlank,inputStore,pairOut] using h

theorem safe_nil (L : ℕ) : (decodeM L).run [] = PMF.pure (encodeTuple [[],[]]) := by
  rw [decodeM,run_pM_law _ (lf_safe _) _ _ (by simp),law_eq_run_of_coinFree _ (cf_safe _),PMF.pure_map]
  simp [safeP,run_ifBlank,inputStore,run_putW]

noncomputable def machine (p : Params) :=
  (truncMP (N p)).andThenLin ((decodeM (N p)).andThenLin (checkM p))

theorem machine_run (p : Params) (o : List Bool) (v : St) (hv : InvSt p v) :
    (machine p).run (pairOut o (encSt v)) = PMF.pure (postN p v.2.1 o) := by
  rw [machine,Machine.run_andThenLin,run_truncMP,PMF.pure_bind]
  by_cases hl : (pairOut o (encSt v)).length ≤ N p
  · simp only [Glue.cut,hl,ite_true,id_eq,Machine.run_andThenLin,safe_run _ _ _ hl,PMF.pure_bind]
    exact check_run p o _ (by rw [length_pairOut] at hl;omega) (fun _ => ⟨v,rfl,hv⟩) _
      (fun s h => (encSt_pos h).symm)
  · have hc : ¬ Canon p o := by
      intro hc
      apply hl
      rw [length_pairOut,canon_length hc,N]
      have := length_encSt_le p v hv; omega
    simp only [Glue.cut,hl,ite_false,Machine.run_andThenLin,safe_nil,PMF.pure_bind]
    have he : ¬ Canon p [] := by
      intro h
      have hh := canon_length h
      simp [canonLen] at hh
    have h := check_run p [] [] (by simp) (fun h => False.elim (he h)) 0 (by
      intro s h
      have hh := congrArg List.length h
      rw [length_encSt] at hh
      simp at hh)
    simpa [postN,he,hc] using h

def checkCost (p : Params) :=
  let b := B p
  KM*(b+2*(8*b+2)+1+(5*canonLen p+4)+1+1+1+
    (4*(8*b+2)+1)+(2*(8*b+2)+1)+(p.msgLen*(18*p.len+26)+1)+2)^2

theorem check_cost (p : Params) : (checkM p).cost ≤ checkCost p := by
  apply (cost_parseM_le [1,2] (lf_guard p) _ _).trans
  unfold checkCost
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  have h := LamportCanonU.count_test (LamportCanonU.schema p)
  rw [LamportCanonU.schema_length] at h
  simp only [guard,extract,pcount,pcount_rdL,count_slot,List.length_nil,List.length_cons]
  omega

def factor (p : Params) := 500000*((KM+6*3^42*65*241)*(3*N p+6)^2) *
    (500000*(KM*(N p+(4*N p+1)+(11*N p+1)+(4*N p+1)+2*(5*N p+2)+6)^2)*checkCost p)

theorem machine_cost (p : Params) : (machine p).cost ≤ factor p := by
  have hd : (decodeM (N p)).cost ≤ KM*(N p+(4*N p+1)+(11*N p+1)+(4*N p+1)+2*(5*N p+2)+6)^2 := by
    apply (cost_pM_le _ (lf_safe _) _).trans
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    simp only [safeP,unpackP,HashSignHQ.progU,pcount,HashSignLoops.pcount_revN,
      HashSignLoops.pcount_ddN,pcount_frmN,pcount_putW,PRFMAC.length_two,List.length_nil]
    omega
  apply (Machine.cost_andThenLin_le_mul ..).trans
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (cost_truncMP _))
    ((Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hd) (check_cost p)))

end Foundations.LamportPostU
