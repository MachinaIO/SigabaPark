import Definitions.Def_Foundations_OAEPCheckCommands
import Definitions.Def_Foundations_OAEPBoundedEager
import Definitions.Def_Foundations_OAEPPlantedReplay

/-! # Honest checksum validation versus exposed validation in three-port CCA
The two mask functions are fixed. A random checksum function supplies
full-width public answers and short private tags. Challenge encryption
draws a seed and reads one checksum, decryption tests its claimed tag,
and a replay is rejected before the inverse is evaluated. -/
namespace Foundations.OAEPChecksumClient
open SigabaNeo Cslib Cslib.Probability ROM OAEPPlusROM OAEPCheckCommands
open scoped ENNReal

abbrev X (w : Widths) := OAEPBoundedEager.Key (params w).maxInput
abbrev R (w : Widths) := Fin (params w).outLen → Bool
abbrev Claim (w : Widths) := Option (X w × Word)
abbrev Req (w : Widths) := Action (X w) (R w) (Claim w) (List Word)
noncomputable def coins (w : Widths) := Probability.PMF.uniformOfFintype (R w)
def tag (w : Widths) (r : R w) := (List.ofFn r).take w.tag
def commit (w : Widths) (x : X w) (r : R w) : Claim w := some (x,tag w r)

theorem spread (w : Widths) (x : X w) (c : Claim w) :
    (coins w).toOuterMeasure {r | commit w x r=c}≤((2:ℝ≥0∞)^w.tag)⁻¹ := by
  cases c with
  | none => simp [commit]
  | some p =>
    obtain ⟨y,t⟩ := p
    by_cases h : x=y
    · subst y
      have eq : (coins w).map (tag w)=uniformWord w.tag := by
        have width : w.tag≤(params w).outLen := by simp [params]
        change ((Probability.PMF.uniformOfFintype (Fin (params w).outLen → Bool)).map
          (fun r => (List.ofFn r).take w.tag)) = _
        have m := BitString.uniformList_take width
        simpa [uniformWord,BitString.uniformList,PMF.map_comp,Function.comp_def] using m
      have ev := congrArg (fun μ : PMF Word => μ.toOuterMeasure {t}) eq
      rw [PMF.toOuterMeasure_map_apply,PMF.toOuterMeasure_apply_singleton] at ev
      change (coins w).toOuterMeasure {r | some (x,tag w r)=some (x,t)}≤_
      simpa [Set.preimage] using ev.trans_le (BitString.uniformList_apply_le w.tag t)
    · simp [commit,h]

def readAt (w : Widths) (addr : Word) (f : Word → Word × List Word) : Req w :=
  if h : addr.length≤(params w).maxInput then
    .inr ⟨.inl (OAEPBoundedEager.key _ addr h),fun r => f (List.ofFn r)⟩
  else .inl (f [])

def validate (w : Widths) (addr t msg : Word) (seen : List Word) : Req w :=
  if h : addr.length≤(params w).maxInput then
    .inr ⟨.inr (some (OAEPBoundedEager.key _ addr h,t)),fun ok =>
      (PKE.encResult (if (show Bool from ok) then some msg else none),seen)⟩
  else .inl (PKE.encResult none,seen)

def enc (sa : Bool) (w : Widths) (G H F : Word → Word) (m r : Word) (seen : List Word) : Req w :=
  readAt w (OAEPChecksumSearch.key sa r m) fun raw =>
    let y := F (OAEPChecksumSearch.word sa G H (fun _ => raw.take w.tag) r m)
    (y,y::seen)

def dec (sa : Bool) (w : Widths) (G H F I : Word → Word) (y : Word) (seen : List Word) : Req w :=
  if y∈seen then .inl ([],seen) else
    let x := I y
    if x.length=w.msg+w.tag+w.seed ∧ F x=y then
      let s := x.take (w.msg+w.tag)
      let endBits := x.drop (w.msg+w.tag)
      let r := if sa then endBits else OTP.xorWord endBits (H s)
      let u := if sa then OTP.xorWord s (G r) else OTP.xorWord (s.take w.msg) (G r)++s.drop w.msg
      let m := u.take w.msg
      validate w (OAEPChecksumSearch.key sa r m) (u.drop w.msg) m seen
    else .inl (PKE.encResult none,seen)

def hashReq (w : Widths) (raw : Word → Word) (q : Word) (seen : List Word) : Req w :=
  match q with
  | false::true::_ => readAt w q (fun ans => (ans,seen))
  | _ => .inl (if q.length≤(params w).maxInput then raw q else [],seen)

noncomputable def choose (sa : Bool) (w : Widths) (G H F I raw : Word → Word) (bit : Bool)
    (q : Fin 3 × Word) (seen : List Word) : PMF (Req w) :=
  if q.1=2 then PMF.pure (hashReq w raw q.2 seen) else
    if q.1=0 then
      match decodeArgs 2 q.2 with
      | some [m,n] => if m.length=w.msg ∧ n.length=w.msg then
          (uniformWord w.seed).map fun r => enc sa w G H F (if bit then n else m) r seen
        else PMF.pure (.inl ([],seen))
      | _ => PMF.pure (.inl ([],seen))
    else PMF.pure (dec sa w G H F I q.2 seen)

theorem coupled (sa : Bool) (w : Widths) (G H F I raw : Word → Word) (bit : Bool)
    (A : Machine 3) (arg : Word) :
    let service := choose sa w G H F I raw bit
    let E := commit w
    let D := fun c : Claim w => c.map Prod.fst
    let st : List Word × FOFalsePositive.Cache (X w) (R w) := ([],fun _ => none)
    CloseTo ((A.runWith (handler service (FOFalsePositive.lazy (coins w) E D none)) arg st).map Prod.fst)
      ((complete (coins w) st).bind fun t =>
        (A.runWith (handler service (eagerH E D none)) arg t).map Prod.fst)
      (A.time*((2:ℝ≥0∞)^w.tag)⁻¹) := by
  intro service E D st
  have h := (adaptive (coins w) E D none _ (spread w) service A arg st).map Prod.fst
  simpa only [PMF.map,PMF.bind_bind,PMF.pure_bind,Function.comp_def,PMF.bind_const] using h
end Foundations.OAEPChecksumClient
