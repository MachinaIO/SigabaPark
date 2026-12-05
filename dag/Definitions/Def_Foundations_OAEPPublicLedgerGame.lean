import Definitions.Def_Foundations_OAEPExposureLedger
import Definitions.Def_Foundations_OAEPTrackedChecks

/-! Replace the sparse checksum service by a public transcript search.
Only public checksum queries enter the search log. Challenge coins and
messages serve as a proof journal for replay rejection. -/
namespace Foundations.OAEPPublicLedgerGame
open SigabaNeo Cslib ROM OAEPPlusROM OAEPChecksumClient OAEPCheckCommands OAEPChecksumSearch
open OAEPHonestChecks OAEPPlantedReplay OAEPExposureLedger

abbrev Ledger := Issued × List Word

def represent (sa : Bool) (w : Widths) (t : Table w) (G H F : Word → Word) (s : Ledger) :=
  (images sa G H (checksum w t) F s.1,masked w t (checks sa s.1++s.2),t)

def hashPort (w : Widths) (t : Table w) (raw : Word → Word) (x : Word) (s : Ledger) : Word × Ledger :=
  if OAEPChecksumTables.tagged x then
    (rawAt w t x,(s.1,x::s.2))
  else (if x.length≤(params w).maxInput then raw x else [],s)

noncomputable def publicPort (sa : Bool) (w : Widths) (t : Table w) (G H F raw : Word → Word)
    (bit : Bool) (q : Fin 3 × Word) (s : Ledger) : PMF (Word × Ledger) :=
  if q.1=2 then PMF.pure (hashPort w t raw q.2 s) else
    if q.1=0 then match decodeArgs 2 q.2 with
      | some [m,n] => if m.length=w.msg ∧ n.length=w.msg then
          (uniformWord w.seed).map fun r =>
            let msg := if bit then n else m
            (F (word sa G H (checksum w t) r msg),((r,msg)::s.1,s.2))
        else PMF.pure ([],s)
      | _ => PMF.pure ([],s)
    else PMF.pure ((if q.2∈images sa G H (checksum w t) F s.1 then []
      else PKE.encResult (search sa w G H (checksum w t) F s.2 q.2)),s)

private theorem readAt (w : Widths) (t : Table w) (k : OAEPTrackedChecks.K w)
    (x : Word) (f : Word → Word × List Word) :
    eval (OAEPTrackedChecks.exposed w) (k,t) (OAEPChecksumClient.readAt w x f) =
      PMF.pure ((f (rawAt w t x)).1,(f (rawAt w t x)).2,
        (if h : x.length≤(params w).maxInput then
          let i := OAEPBoundedEager.key _ x h
          Function.update k i (some (t i)) else k),t) := by
  by_cases fit : x.length≤(params w).maxInput <;>
    simp [OAEPChecksumClient.readAt,rawAt,fit,eval,OAEPTrackedChecks.exposed,attach]

private theorem rawLog (w : Widths) (t : Table w) (a b : List Word) (x : Word) :
    masked w t (a++x::b)=
      if h : x.length≤(params w).maxInput then
        let i := OAEPBoundedEager.key _ x h
        Function.update (masked w t (a++b)) i (some (t i)) else masked w t (a++b) := by
  have move : masked w t (a++x::b)=masked w t (x::(a++b)) := by
    funext j;simp [masked,List.mem_append,or_left_comm,or_assoc]
  rw [move]
  split
  next h =>
    let i := OAEPBoundedEager.key (params w).maxInput x h
    simpa only [i,OAEPBoundedEager.code_key] using insert w t (a++b) i
  next h =>
    funext j
    have short : (OAEPBoundedEager.code (params w).maxInput j).length≤(params w).maxInput := by
      change (List.ofFn j.2).length≤_;simp;exact Nat.le_of_lt_succ j.1.isLt
    have diff : OAEPBoundedEager.code (params w).maxInput j≠x := by intro eq;rw [eq] at short;contradiction
    simp [masked,diff]

private theorem hash_law (sa : Bool) (w : Widths) (t : Table w) (G H F raw : Word → Word)
    (x : Word) (s : Ledger) :
    let p := hashPort w t raw x s
    PMF.pure (p.1,represent sa w t G H F p.2) =
      eval (OAEPTrackedChecks.exposed w) (represent sa w t G H F s).2
        (hashReq w raw x (represent sa w t G H F s).1) := by
  match x with
  | false::true::xs =>
    rw [hashReq,readAt]
    simp [hashPort,represent,OAEPChecksumTables.tagged,rawLog]
  | [] | true::_ | [false] | false::false::_ => rfl

private theorem enc_law (sa : Bool) (w : Widths) (t : Table w) (G H F : Word → Word)
    (m r : Word) (hm : m.length=w.msg) (hr : r.length=w.seed) (s : Ledger) :
    PMF.pure (F (word sa G H (checksum w t) r m),represent sa w t G H F ((r,m)::s.1,s.2)) =
      eval (OAEPTrackedChecks.exposed w) (represent sa w t G H F s).2
        (enc sa w G H F m r (represent sa w t G H F s).1) := by
  let a := key sa r m
  have fit : a.length≤(params w).maxInput := by cases sa <;> simp [a,key,params,hm,hr] <;> omega
  let i := OAEPBoundedEager.key _ a fit
  have upd := insert w t (checks sa s.1++s.2) i
  simp only [i,OAEPBoundedEager.code_key] at upd
  have c : checksum w t (if sa then m++r else r++m)=(rawAt w t a).take w.tag := by
    change (if h : a.length≤_ then tag w (t (OAEPBoundedEager.key _ a h)) else _)=_
    simp [rawAt,fit,tag]
  have body : word sa G H (checksum w t) r m =
      word sa G H (fun _ => (rawAt w t a).take w.tag) r m := by
    cases sa <;> simp [word,oaep,saep] at c ⊢ <;> rw [c]
  rw [enc,readAt]
  simp only [represent,images,checks,List.map_cons,List.cons_append,Prod.fst,Prod.snd]
  change PMF.pure (_,(_::_,masked w t (a::(checks sa s.1++s.2)),t))=_
  rw [upd]
  simp [a,fit,body,checks] at *

private theorem dec_law (sa : Bool) (w : Widths) (t : Table w) (G H F I : Word → Word)
    (y : Word) (seen : List Word) (k : OAEPTrackedChecks.K w) :
    eval (OAEPTrackedChecks.exposed w) (k,t) (dec sa w G H F I y seen)=
      (eval (OAEPTrackedChecks.sparse w) k (dec sa w G H F I y seen)).map
        (fun z => (z.1,z.2.1,z.2.2,t)) := by
  have validCheck (addr tag msg : Word) :
      eval (OAEPTrackedChecks.exposed w) (k,t) (validate w addr tag msg seen)=
        (eval (OAEPTrackedChecks.sparse w) k (validate w addr tag msg seen)).map
          (fun z => (z.1,z.2.1,z.2.2,t)) := by
    by_cases fit : addr.length≤(params w).maxInput <;>
      simp [validate,fit,eval,OAEPTrackedChecks.exposed,OAEPTrackedChecks.sparse,FOFalsePositive.lazy,attach]
  by_cases replay : y∈seen
  · simp [dec,replay,eval]
  by_cases legal : (I y).length=w.msg+w.tag+w.seed ∧ F (I y)=y
  · simp only [dec,replay,ite_false,legal,ite_true];exact validCheck .. 
  · simp [dec,replay,legal,eval]

def valid (w : Widths) (s : Ledger) := ∀ rm∈s.1,rm.1.length=w.seed ∧ rm.2.length=w.msg

theorem port (sa : Bool) (w : Widths) (t : Table w) (G H F I raw : Word → Word)
    (inv : ∀ x : Word,x.length=w.msg+w.tag+w.seed → I (F x)=x) (b : Bool)
    (q : Fin 3 × Word) (s : Ledger) (hs : valid w s) :
    ((publicPort sa w t G H F raw b q s).map (fun z => (z.1,represent sa w t G H F z.2)))=
      handler (choose sa w G H F I raw b) (OAEPTrackedChecks.exposed w) q (represent sa w t G H F s) := by
  unfold publicPort handler choose
  split
  · simp only [PMF.pure_map,PMF.pure_bind];exact hash_law .. 
  split
  · generalize decodeArgs 2 q.2 = args
    match args with
    | some [m,n] =>
      by_cases ok : m.length=w.msg ∧ n.length=w.msg
      · simp only [ok,and_self,ite_true,PMF.map_comp,PMF.bind_map,PMF.map,PMF.bind_bind,Function.comp_def,PMF.pure_bind]
        apply Probability.PMF.bind_congr_on_support;intro r hr
        exact enc_law _ _ _ _ _ _ _ _ (by split <;> simp_all) (BitString.length_of_mem_support_uniformList hr) _
      · simp [ok,eval]
    | none | some [] | some [_] | some (_::_::_::_) => simp [eval]
  · rw [PMF.pure_bind,PMF.pure_map,dec_law]
    have h := decryption sa w t G H F I inv s.1 hs s.2 q.2
    rw [show eval (OAEPTrackedChecks.sparse w) (represent sa w t G H F s).2.1
       (dec sa w G H F I q.2 (represent sa w t G H F s).1)=_ from h,PMF.pure_map] <;> rfl

theorem preserves (sa : Bool) (w : Widths) (t : Table w) (G H F raw : Word → Word)
    (b : Bool) (q : Fin 3 × Word) (s : Ledger) (hs : valid w s) (y : Word) (z : Ledger)
    (hz : (y,z)∈(publicPort sa w t G H F raw b q s).support) : valid w z := by
  have unchanged (o : Word) (h : (y,z)∈(PMF.pure (o,s)).support) : valid w z := by
    have eq := (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h)).2
    rwa [eq]
  unfold publicPort at hz
  split at hz
  · have eq : z=(hashPort w t raw q.2 s).2 := (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hz)).2
    rw [eq];cases tag : OAEPChecksumTables.tagged q.2 <;> simpa [hashPort,tag,valid] using hs
  split at hz
  · generalize decodeArgs 2 q.2=args at hz
    match args with
    | some [m,n] =>
      by_cases ok : m.length=w.msg ∧ n.length=w.msg
      · simp only [ok,ite_true] at hz
        obtain ⟨r,hr,h⟩ := (PMF.mem_support_map_iff ..).mp hz
        rw [←(Prod.mk.inj h).2]
        intro rm mem
        rcases List.mem_cons.mp mem with rfl|old
        · exact ⟨BitString.length_of_mem_support_uniformList hr,by dsimp only;split <;> simp_all⟩
        · exact hs _ old
      · simp only [ok,ite_false] at hz;exact unchanged _ hz
    | none | some [] | some [_] | some (_::_::_::_) => exact unchanged _ hz
  · exact unchanged _ hz

theorem run (sa : Bool) (w : Widths) (t : Table w) (G H F I raw : Word → Word)
    (inv : ∀ x : Word,x.length=w.msg+w.tag+w.seed → I (F x)=x) (b : Bool) (A : Machine 3) (arg : Word) :
    (A.runWith (publicPort sa w t G H F raw b) arg ([],[])).map (fun z => (z.1,represent sa w t G H F z.2)) =
      A.runWith (handler (choose sa w G H F I raw b) (OAEPTrackedChecks.exposed w)) arg
        (represent sa w t G H F ([],[])) :=
  ProbOracleComp.runWith_map_state_of_invariant _ _ _ (valid w) (preserves sa w t G H F raw b)
    (port sa w t G H F I raw inv b) _ _ (by simp [valid])

end Foundations.OAEPPublicLedgerGame
