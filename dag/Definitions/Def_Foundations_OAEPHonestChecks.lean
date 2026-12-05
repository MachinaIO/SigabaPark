import Definitions.Def_Foundations_OAEPChecksumDecryptionLaw
/-! # Honest fixed-mask CCA game and its adaptive exposed comparison
The honest services sample the challenge seed, encrypt with the eager
checksum, decrypt with the inverse, and answer all three ports. Only
the checksum service is random here. All other hash replies are fixed. -/
namespace Foundations.OAEPHonestChecks
open SigabaNeo Cslib Cslib.Probability ROM OAEPPlusROM OAEPCheckCommands OAEPChecksumClient
open OAEPChecksumDecryptionLaw
open scoped ENNReal

def rawAt (w : Widths) (T : X w → R w) (q : Word) :=
  if h : q.length≤(params w).maxInput then List.ofFn (T (OAEPBoundedEager.key _ q h)) else []
def sumAt (w : Widths) (T : X w → R w) (payload : Word) := (rawAt w T (false::true::payload)).take w.tag

theorem readAt_law (w : Widths) (T : X w → R w) (q : Word) (f : Word → Word × List Word) :
    eval (eagerH (commit w) (fun c : Claim w => c.map Prod.fst) none) T (readAt w q f) =
    PMF.pure ((f (rawAt w T q)).1,(f (rawAt w T q)).2,T) := by
  by_cases h : q.length≤(params w).maxInput <;>
    simp [readAt,rawAt,h,eval,eagerH,FOFalsePositive.eager,attach]

theorem validation (w : Widths) (T : X w → R w) (q v m : Word) (seen : List Word)
    (h : q.length≤(params w).maxInput) :
    eval (eagerH (commit w) (fun c : Claim w => c.map Prod.fst) none) T (validate w q v m seen) =
      PMF.pure (PKE.encResult (if v=(rawAt w T q).take w.tag then some m else none),seen,T) := by
  simp [validate,rawAt,h,eval,eagerH,FOFalsePositive.eager,FOFalsePositive.check,attach,tag,commit,eq_comm]

def honestDec (sa : Bool) (w : Widths) (G H F I : Word → Word) (T : X w → R w)
    (y : Word) (seen : List Word) :=
  if y∈seen then [] else PKE.encResult (if (I y).length=w.msg+w.tag+w.seed ∧ F (I y)=y then
    OAEPChecksumSearch.read sa w G H (sumAt w T) (I y) else none)

theorem dec_law (sa : Bool) (w : Widths) (G H F I : Word → Word) (T : X w → R w)
    (y : Word) (seen : List Word) :
    eval (eagerH (commit w) (fun c : Claim w => c.map Prod.fst) none) T (dec sa w G H F I y seen) =
      PMF.pure (honestDec sa w G H F I T y seen,seen,T) := by
  by_cases replay : y∈seen
  · simp [honestDec,dec,replay,eval]
  by_cases legal : (I y).length=w.msg+w.tag+w.seed ∧ F (I y)=y
  · let o := operands sa w G H (I y)
    have hl := lengths sa w G H (I y) legal.1
    change o.1.length=w.seed ∧ o.2.1.length=w.msg at hl
    have fit : (OAEPChecksumSearch.key sa o.1 o.2.1).length≤(params w).maxInput := by
      cases sa <;> simp [OAEPChecksumSearch.key,params,hl.1,hl.2] <;> omega
    simp only [dec,honestDec,replay,ite_false,legal,ite_true]
    change eval _ T (validate w (OAEPChecksumSearch.key sa o.1 o.2.1) o.2.2 o.2.1 seen)=_
    rw [validation _ _ _ _ _ _ fit,parsed sa w G H (sumAt w T) (I y) legal.1]
    cases sa <;> rfl
  · simp [honestDec,dec,replay,legal,eval]

def fullRaw (w : Widths) (raw : Word → Word) (T : X w → R w) (q : Word) :=
  match q with
  | false::true::_ => rawAt w T q
  | _ => if q.length≤(params w).maxInput then raw q else []

noncomputable def honest (sa : Bool) (w : Widths) (G H F I raw : Word → Word) (bit : Bool)
    (q : Fin 3 × Word) (st : List Word × (X w → R w)) : PMF (Word × List Word × (X w → R w)) :=
  if q.1=2 then PMF.pure (fullRaw w raw st.2 q.2,st) else
    if q.1=0 then
      match decodeArgs 2 q.2 with
      | some [m,n] => if m.length=w.msg ∧ n.length=w.msg then
          (uniformWord w.seed).map fun r =>
            let y := F (OAEPChecksumSearch.word sa G H (sumAt w st.2) r (if bit then n else m))
            (y,y::st.1,st.2)
        else PMF.pure ([],st)
      | _ => PMF.pure ([],st)
    else PMF.pure (honestDec sa w G H F I st.2 q.2 st.1,st)

theorem service_law (sa : Bool) (w : Widths) (G H F I raw : Word → Word) (bit : Bool) :
    handler (choose sa w G H F I raw bit) (eagerH (commit w) (fun c : Claim w => c.map Prod.fst) none) =
      honest sa w G H F I raw bit := by
  funext q st
  obtain ⟨seen,T⟩ := st
  unfold handler choose honest
  split
  · simp only [PMF.pure_bind]
    unfold hashReq fullRaw
    generalize q.2 = addr
    match addr with
    | false::true::_ => exact readAt_law .. 
    | [] | true::_ | [false] | false::false::_ => rfl
  split
  · generalize decodeArgs 2 q.2 = args
    match args with
    | some [m,n] =>
      by_cases ok : m.length=w.msg ∧ n.length=w.msg
      · simp only [ok,true_and,ite_true,PMF.bind_map,Function.comp_apply]
        rw [←PMF.bind_pure_comp]
        apply Probability.PMF.bind_congr_on_support;intro r _
        dsimp only [Function.comp_apply]
        unfold enc
        rw [readAt_law]
        cases sa <;> rfl
      · simp [ok,eval]
    | none | some [] | some [_] | some (_::_::_::_) => simp [eval]
  · rw [PMF.pure_bind];exact dec_law ..

theorem honest_to_exposed (sa : Bool) (w : Widths) (G H F I raw : Word → Word) (bit : Bool)
    (A : Machine 3) (arg : Word) :
    let st : List Word × K w := ([],fun _ => none)
    CloseTo ((A.runWith (handler (choose sa w G H F I raw bit) (FOFalsePositive.lazy (coins w)
        (commit w) (fun c : Claim w => c.map Prod.fst) none)) arg st).map Prod.fst)
      ((complete (coins w) st).bind fun t => (A.runWith (honest sa w G H F I raw bit) arg t).map Prod.fst)
      (A.time*((2:ℝ≥0∞)^w.tag)⁻¹) := by
  have h := coupled sa w G H F I raw bit A arg
  dsimp only at h ⊢
  rwa [service_law] at h
end Foundations.OAEPHonestChecks
