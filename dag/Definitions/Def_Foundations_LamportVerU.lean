import Definitions.Def_Foundations_LamportEntryU

/-! # Uniform verification of Lamport signatures on honest public keys -/
namespace Foundations.LamportVerU
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open Foundations.Lamport Foundations.GlueP Foundations.ElGamalM Foundations.GGMHM
open Foundations.LamportEntryU

def W (p : Params) := p.msgLen*(2*p.len+1)
def flag (b : Bool) (xs : List (List Bool)) := b :: encodeTuple xs

def fallback (p : Params) (k : ℕ) := LamportMap.state (owPw p k) (flag false (dummy p)) (dummy p) []

def schema (p : Params) := LamportCanonU.fields (List.replicate p.len none) p.msgLen

theorem fits_iff (p : Params) (σ : List Bool) : LamportCanonU.FitsWord (schema p) σ ↔ ValidSig p σ := by
  rw [schema,LamportCanonU.match_fields]
  constructor
  · rintro ⟨ss,rfl,hl,hw⟩
    exact ⟨ss,hl ▸ decodeArgs_encodeTuple ss,fun x hx => (LamportCanonU.wild ..).mp (hw x hx)⟩
  · rintro ⟨ss,hd,hw⟩
    exact ⟨ss,(decodeArgs_spec hd).symm,decodeArgs_length hd,fun x hx => (LamportCanonU.wild ..).mpr (hw x hx)⟩

def goodP (p : Params) (k : ℕ) : Prog 42 :=
  LamportSelect.rounds p.len p.msgLen ⨾ .prim (.copy 2 8) ⨾ .prim (.cons 2 true) ⨾ .prim (.clear 41) ⨾
    entry (owPw p k) p.len (cap (owPw p k) p.len p.msgLen (W p+1))

def route (p : Params) (k : ℕ) : Prog 42 :=
  .prim (.copy 30 3) ⨾ LamportCanonU.test (schema p) ⨾ .ifBlank 41 (putW 41 (fallback p k)) (goodP p k)

abbrev ins : List (Fin 42) := [9,1,2,3]
def startP (p : Params) (k : ℕ) : Prog 42 :=
  .ifBlank 0 (putW 41 (fallback p k)) (parseP ins (route p k) (prepVBound p+1))

theorem lf_good (p : Params) (k : ℕ) : (goodP p k).LoopFree :=
  ⟨lf_rep _ (LamportSelect.round_lf _) _,trivial,trivial,trivial,lf ..⟩
theorem cf_good (p : Params) (k : ℕ) : (goodP p k).CoinFree := by
  have h := cf_rep 8 (LamportSelect.round_cf (2*p.len+1)) p.msgLen
  have h' := cf (owPw p k) p.len (cap (owPw p k) p.len p.msgLen (W p+1))
  simp only [CoinFree] at *
  simp [goodP,LamportSelect.rounds,coinFreeB,h,h']
theorem lf_route (p : Params) (k : ℕ) : (route p k).LoopFree :=
  ⟨trivial,LamportCanonU.lf_test _,loopFree_putW ..,lf_good ..⟩
theorem cf_route (p : Params) (k : ℕ) : (route p k).CoinFree := by
  have a := LamportCanonU.cf_test (schema p)
  have b := coinFree_putW (41 : Fin 42) (fallback p k)
  have c := cf_good p k
  simp only [CoinFree] at *
  simp [route,coinFreeB,a,b,c]
theorem lf_start (p : Params) (k : ℕ) : (startP p k).LoopFree :=
  ⟨loopFree_putW ..,lf_parseP _ (lf_route ..) _⟩
theorem cf_start (p : Params) (k : ℕ) : (startP p k).CoinFree := by
  have a := cf_rdL (0 : Fin 42) 39 (prepVBound p+1) ins
  have b := coinFree_putW (41 : Fin 42) (fallback p k)
  have c := cf_route p k
  simp only [CoinFree] at *
  simp [startP,parseP,coinFreeB,a,b,c]

noncomputable def startM (p : Params) (k : ℕ) := pM (startP p k) (prepVBound p)

theorem start_nil (p : Params) (k : ℕ) : (startM p k).run [] = PMF.pure (fallback p k) := by
  rw [startM,run_pM_law _ (lf_start ..) _ _ (by simp),law_eq_run_of_coinFree _ (cf_start ..),PMF.pure_map]
  simp [startP,run_ifBlank,inputStore,run_putW]

theorem valid_length (p : Params) (ys : List (List Bool)) (m σ : List Bool) (hk : ys.length=2*p.msgLen)
    (hw : ∀ x∈ys,x.length=p.len) (hm : m.length=p.msgLen) (h : ValidSig p σ) :
    (encodeTuple [sigPw p,encodeTuple ys,m,σ]).length=prepVBound p := by
  obtain ⟨ss,hd,hs⟩ := h
  rw [← decodeArgs_spec hd,PRFMAC.length_four,Glue.length_encodeTuple_eq _ _ hw,hk,hm,
    Glue.length_encodeTuple_eq _ _ hs,decodeArgs_length hd,prepVBound]

theorem route_good (p : Params) (k : ℕ) (ys ss : List (List Bool)) (m : List Bool) (s : Store 42)
    (hk : ys.length=2*p.msgLen) (hw : ∀ x∈ys,x.length=p.len) (hm : m.length=p.msgLen)
    (hs : ss.length=p.msgLen) (hss : ∀ x∈ss,x.length=p.len)
    (h1 : s 1=encodeTuple ys) (h2 : s 2=m) (h3 : s 3=encodeTuple ss)
    (empty : ∀ i : Fin 42,i∈[4,5,7,8,39] → s i=[]) :
    run (goodP p k) s 41=LamportMap.state (owPw p k) (flag true (targets p ys m)) ss [] := by
  have hr := LamportSelect.run_rounds p.len m ys s (by omega) hw h1 h2
  rw [hm] at hr
  have he : selectKeys ys m=targets p ys m := by simp [selectKeys,targets,hm]
  have ht := Glue.length_encodeTuple_eq _ p.len (targets_words p ys hk hw m)
  rw [length_targets] at ht
  rw [goodP,run_seq,hr,run_seq,run_prim,run_seq,run_prim,run_seq,run_prim]
  apply entry_run _ _ _ _ _ _ _ (by simp [flag,W,ht]) hs hss <;>
    simp (disch := decide) [Prim.apply,flag,he,h3,empty]

open Classical in
theorem check_raw (p : Params) (k : ℕ) (ys : List (List Bool)) (m σ : List Bool) (hk : ys.length=2*p.msgLen)
    (hw : ∀ x∈ys,x.length=p.len) (hm : m.length=p.msgLen)
    (hL : (encodeTuple [sigPw p,encodeTuple ys,m,σ]).length≤prepVBound p) :
    let xs := [sigPw p,encodeTuple ys,m,σ]
    (startM p k).run (encodeTuple xs) =
      PMF.pure (if h : ValidSig p σ then
        LamportMap.state (owPw p k) (flag true (targets p ys m)) ((decodeArgs p.msgLen σ).getD []) []
        else fallback p k) := by
  classical
  let ws := [sigPw p,encodeTuple ys,m,σ]
  let s := ld ins ws
  let sc := Function.update s 30 σ
  let st := run (LamportCanonU.test (schema p)) sc
  change (startM p k).run (encodeTuple ws) = _
  rw [startM,run_pM_law _ (lf_start ..) _ _ hL,law_eq_run_of_coinFree _ (cf_start ..),PMF.pure_map,
    startP,run_ifBlank,if_neg (by simp [inputStore,ws,encodeTuple_cons])]
  have hrd : run (rdL 0 39 (prepVBound p+1) ins) (inputStore 0 (encodeTuple ws))=s := by
    rw [run_rdL (by decide) _ ins ws [] _ rfl (by decide) (by decide)
      (fun z hz => Nat.lt_succ_of_le ((LamportTapeHandler.component_le _ _ hz).trans hL))
      (by simp [inputStore]) (by rfl)]
    funext i
    simp [s,ld,ins,ws,updApp,inputStore,Function.update_apply]
    split_ifs <;> simp_all
  rw [parseP,run_seq,hrd]
  change PMF.pure (run (route p k) s 41) = _
  rw [route,run_seq,run_seq]
  change PMF.pure (run (.ifBlank 41 _ _) st 41) = _
  have ht := LamportCanonU.test_correct (schema p) sc
  have at' : ∀ i : Fin 42,i≠30 → i≠41 → st i = s i := by
    intro i hi hi'; simpa [st,sc,hi] using LamportPostU.other (schema p) sc i hi hi'
  by_cases h : ValidSig p σ
  · obtain ⟨ss,hd,hss⟩ := h
    have hv := (fits_iff p σ).mpr ⟨ss,hd,hss⟩
    have ha : st 41=[true] := ht.1.mpr hv
    rw [run_ifBlank,if_neg (by simp [ha]),dif_pos (show ValidSig p σ from ⟨ss,hd,hss⟩),hd]
    apply congrArg PMF.pure
    apply route_good _ _ _ _ _ _ hk hw hm (decodeArgs_length hd) hss
    · simp (disch := decide) [at',s,ld,updApp,ws,ins]
    · simp (disch := decide) [at',s,ld,updApp,ws,ins]
    · simp (disch := decide) [at',s,ld,updApp,ws,ins,decodeArgs_spec hd]
    · intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl|rfl|rfl|rfl <;> simp (disch := decide) [at',s,ld,updApp,ws,ins]
  · have ha : st 41=[] := ht.2.mpr (fun e => h ((fits_iff p σ).mp e))
    simp [run_ifBlank,ha,h,run_putW]

def decideP : Prog 42 :=
  .ifBit 1 (.prim (.tail 1) ⨾ .prim (.eq 1 2 7) ⨾ frmN 41 7 1)
    (putW 41 (encodeTuple [[false]]))

theorem lf_decide : decideP.LoopFree := ⟨⟨trivial,trivial,lf_frmN ..⟩,loopFree_putW ..⟩
theorem cf_decide : decideP.CoinFree := by rfl

noncomputable def endM (p : Params) := parseM [1,2] decideP (4*W p+5) (4*W p+5)

theorem end_run (p : Params) (b : Bool) (T ys : List (List Bool))
    (hT : (encodeTuple T).length=W p) (hys : (encodeTuple ys).length=W p) :
    (endM p).run (encodeTuple [flag b T,encodeTuple ys]) =
      PMF.pure (encodeTuple [[b && decide (ys=T)]]) := by
  have hl : (encodeTuple [flag b T,encodeTuple ys]).length<4*W p+5 := by simp [PRFMAC.length_two,flag,hT,hys];omega
  rw [endM,run_parseM _ (by unfold Reserved;decide) _ lf_decide cf_decide _ _ _ rfl
    (fun _ h => (LamportTapeHandler.component_le _ _ h).trans_lt hl) hl.le]
  cases b
  · simp [decideP,run_ifBit,ld,updApp,flag,run_putW,hd]
  · simp only [decideP,run_ifBit]
    rw [if_pos (by simp [ld,updApp,flag,hd]),run_seq,run_prim,run_seq,run_prim,
      run_frmN (by decide) _ _ (by simp [Prim.apply])]
    by_cases he : ys=T
    · simp [Prim.apply,ld,updApp,flag,he,encodeTuple_single]
    · have hne : encodeTuple T ≠ encodeTuple ys := fun h => he (encodeTuple_injective h).symm
      simp [Prim.apply,ld,updApp,flag,he,hne,encodeTuple_single]

noncomputable def tailM (p : Params) (k : ℕ) (G : Machine) :=
  (mapper G (owPw p k) p.len p.msgLen (W p+1)).andThenLin (endM p)

theorem tail_run (p : Params) (k : ℕ) (g : Impl IterOneWay.sig) (f : List Bool → List Bool)
    (hf : Computes (owParams k p.len) g f) (hfl : ∀ x : List Bool,x.length=p.len → (f x).length=p.len)
    (b : Bool) (T ss : List (List Bool)) (hT : (encodeTuple T).length=W p)
    (hs : ss.length=p.msgLen) (hw : ∀ z∈ss,z.length=p.len) :
    (tailM p k (g.machine IterOneWay.Alg.eval)).run (LamportMap.state (owPw p k) (flag b T) ss []) =
    PMF.pure (encodeTuple [[b && decide (ss.map f=T)]]) := by
  rw [tailM,Machine.run_andThenLin,mapper_run p k g f hf hfl _ _ _ _ (by simp [flag,hT]) hs hw,
    PMF.pure_bind,end_run _ _ _ _ hT]
  rw [Glue.length_encodeTuple_eq _ p.len,List.length_map,hs,W]
  intro z hz;obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz; exact hfl u (hw u hu)

noncomputable def machine (p : Params) (k : ℕ) (G : Machine) :=
  (truncMP (prepVBound p)).andThenLin ((startM p k).andThenLin (tailM p k G))

theorem machine_run (p : Params) (k : ℕ) (g : Impl IterOneWay.sig) (f : List Bool → List Bool)
    (hf : Computes (owParams k p.len) g f) (hfl : ∀ x : List Bool,x.length=p.len → (f x).length=p.len)
    (ys : List (List Bool)) (m σ : List Bool) (hk : ys.length=2*p.msgLen)
    (hw : ∀ z∈ys,z.length=p.len) (hm : m.length=p.msgLen) :
    (machine p k (g.machine IterOneWay.Alg.eval)).run (encodeTuple [sigPw p,encodeTuple ys,m,σ]) =
    PMF.pure (encodeTuple [verifyOut p.len f ys m σ]) := by
  classical
  have hD : ∀ z∈dummy p,z.length=p.len := by simp [dummy]
  have hfb : (tailM p k (g.machine IterOneWay.Alg.eval)).run (fallback p k)=
      PMF.pure (encodeTuple [[false]]) := by
    apply tail_run p k g f hf hfl false (dummy p) (dummy p) _ (by simp [dummy]) hD
    rw [Glue.length_encodeTuple_eq _ _ hD]; simp [W,dummy]
  rw [machine,Machine.run_andThenLin,run_truncMP,PMF.pure_bind,Machine.run_andThenLin]
  by_cases hV : ValidSig p σ
  · have hL := valid_length p ys m σ hk hw hm hV
    rw [Glue.cut,if_pos hL.le,id_eq,check_raw p k ys m σ hk hw hm hL.le,dif_pos hV,PMF.pure_bind]
    obtain ⟨ss,hd,hss⟩ := hV
    have hl := decodeArgs_length hd
    rw [hd,Option.getD_some,tail_run p k g f hf hfl true _ _ _ hl hss]
    · have ha : Accepts p.len f ys m σ ↔ ss.map f=targets p ys m := by
        rw [accepts_iff p _ _ _ _ _ hm]
        simp [hd];exact fun _ => hss
      by_cases he : ss.map f=targets p ys m <;> simp_all [verifyOut]
    · simp [W,Glue.length_encodeTuple_eq _ _ (targets_words p ys hk hw m),length_targets]
  · have hn : ¬ Accepts p.len f ys m σ := by
      intro h;obtain ⟨ss,hd,hss,_⟩ := (accepts_iff p _ _ _ _ _ hm).mp h
      exact hV ⟨ss,hd,hss⟩
    rw [verifyOut_eq_false _ _ _ _ _ hn,Glue.cut]
    split_ifs with hL
    · rw [id_eq,check_raw p k ys m σ hk hw hm hL,dif_neg hV,PMF.pure_bind,hfb]
    · rw [start_nil,PMF.pure_bind,hfb]

theorem det (p : Params) (k : ℕ) (G : Machine) (h : G.Deterministic) : (machine p k G).Deterministic := by
  apply Carry.deterministic_andThenLin
  · exact deterministic_boundedM _ (cf_truncP _) _
  apply Carry.deterministic_andThenLin
  · exact Kit.deterministic_machineC (.prog (startP p k)) (cf_start p k) _ _ _
  apply Carry.deterministic_andThenLin
  · exact mapper_det G h (owPw p k) p.len p.msgLen (W p+1) 
  · exact det_parse _ _ _ _ cf_decide

def entryCount (pw : List Bool) (n b : ℕ) :=
  (8*(n+1)+4)+(pw.length+1)+(2*(5*b+2)+1)+(4*(5*b+2)+1)

def startCount (p : Params) (k : ℕ) :=
  let pw := owPw p k
  let n := p.len
  let v := p.msgLen
  let fb := clock pw n v (W p+1)
  let good := (v*(6*(2*n+1)+6)+1)+3+entryCount pw n (cap pw n v (W p+1))
  1+(fb+1)+(4*(8*(prepVBound p+1)+2)+1)+(1+(5*W p+4)+1+(fb+1)+good)

theorem count_start (p : Params) (k : ℕ) : pcount (startP p k) ≤ startCount p k := by
  have hw : ∀ x∈dummy p,x.length=p.len := by simp [dummy]
  have hd : (encodeTuple (dummy p)).length=W p := by
    rw [Glue.length_encodeTuple_eq _ _ hw];simp [dummy,W]
  have fb : (fallback p k).length ≤ clock (owPw p k) p.len p.msgLen (W p+1) := by
    have h := LamportMap.state_length (owPw p k) (flag false (dummy p)) (dummy p) [] p.len p.msgLen
      (by simp [dummy]) hw (by simp)
    simpa only [fallback,clock,LamportMap.bound,flag,List.length_cons,hd] using h
  have hm := LamportCanonU.count_test (schema p)
  have hp : (schema p).length=W p := by simp [schema,LamportCanonU.fields_length,W]
  rw [hp] at hm
  simp only [startP,parseP,route,goodP,pcount,pcount_rdL,pcount_putW,LamportSelect.count_rounds,
    count,startCount,entryCount,ins,List.length_cons,List.length_nil]
  omega

def beginCost (p : Params) (k : ℕ) := KM*(prepVBound p+startCount p k+1)^2
def endCost (p : Params) :=
  let b := 4*W p+5
  KM*(b+2*(8*b+2)+pcount decideP+2)^2

theorem begin_cost (p : Params) (k : ℕ) : (startM p k).cost ≤ beginCost p k := by
  apply (cost_pM_le _ (lf_start p k) _).trans
  unfold beginCost;gcongr;exact count_start p k
theorem end_cost (p : Params) : (endM p).cost ≤ endCost p := by
  simpa [endM,endCost] using cost_parseM_le [1,2] lf_decide (4*W p+5) (4*W p+5)

end Foundations.LamportVerU
