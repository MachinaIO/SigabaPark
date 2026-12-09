import Definitions.Def_Foundations_BonehFranklinKDFHybrid
import Definitions.Def_Foundations_BonehFranklinExtraction

/-! # Single-index master-free Boneh–Franklin simulator
A guessed first-lookup index programs one identity to the public DBDH base
point. Every other entry keeps an independent mask. Legitimate off-target
extraction uses [a]G1 and this mask. At the selected challenge the simulator
feeds the supplied twist header and target word straight to the installed
KDF and cipher. Both public and internal queries use the same cache.
-/
namespace Foundations.BonehFranklin.IndexedSimulator
open SigabaNeo Cslib Pairing ROM
abbrev CP := Certified.Params

structure Ticket where
  masterBase : Word
  masterTwist : Word
  specialBase : Word
  header : Word
  target : Word
def ticket (P : CP) (a β ρ z : ℕ) : Ticket :=
  ⟨P.val.g1 a,P.val.g2 a,P.val.g1 β,P.val.g2 ρ,P.val.gt z⟩

abbrev Cache (P : CP) := List (Word × Option (Fin P.val.q))
structure State (P : CP) where
  native : IBE.GameState := {}
  cache : Cache P := []
  stopped : Bool := false
  schemeLog : List Word := []
  publicLog : List Word := []
def record (P : CP) (pub : Bool) (i : Word) (s : State P) :=
  if pub then {s with publicLog:=i::s.publicLog} else {s with schemeLog:=i::s.schemeLog}

noncomputable def get (P : CP) (idx : ℕ) (i : Word) (s : State P) : PMF (Option (Fin P.val.q) × State P) :=
  match s.cache.lookup i with
  | some v => PMF.pure (v,s)
  | none =>
    let save := fun v => (v,{s with cache:=(i,v)::s.cache})
    if s.cache.length=idx then PMF.pure (save none)
    else (BLSGroupROM.uniformScalar P).map fun r => save (some r)

def point (P : CP) (d : Ticket) : Option (Fin P.val.q) → Word
  | none => d.specialBase
  | some r => P.val.g1 r.val
def extraction (P : CP) (d : Ticket) (r : Fin P.val.q) :=
  P.val.curve.encPoint (P.val.curve.smul r.val (readPoint P.val d.masterBase))
noncomputable def body (d : Ticket) (C : Components) (m : Word) :=
  (KDF.eval C.kdfParams C.kdf d.header d.target).bind fun k =>
    (Cipher.enc C.cipherParams C.cipher k m).map fun ct => encodeTuple [d.header,ct]

noncomputable def dispatch (P : CP) (p : IBE.Params) (d : Ticket)
    (extractKey : Fin P.val.q → Word) (enc : Word → PMF Word)
    (idx : ℕ) (bit : Bool) (q : Fin 3 × Word) (s : State P) : PMF (Word × State P) :=
  if s.stopped then PMF.pure ([],s)
  else if q.1=2 then
    let st := record P true q.2 s
    if IBE.IsId p q.2 then (get P idx q.2 st).map fun z => (point P d z.1,z.2)
    else PMF.pure ([],st)
  else if q.1=0 then
    if IBE.IsId p q.2 ∧ q.2∉s.native.targets then
      (get P idx q.2 (record P false q.2 s)).map fun z => match z.1 with
        | none => ([],{z.2 with stopped:=true})
        | some r => (extractKey r,{z.2 with native:={s.native with keyed:=s.native.keyed++[q.2]}})
    else PMF.pure ([],s)
  else match IBE.parsePrivate q.2 with
    | some (i,m,j,n) =>
      if s.native.challenged=false ∧ IBE.IsId p i ∧ IBE.IsId p j ∧ IBE.IsMsg p m ∧
        IBE.IsMsg p n ∧ m.length=n.length ∧ i∉s.native.keyed ∧ j∉s.native.keyed then
        let chosen := if bit then j else i
        (get P idx chosen (record P false chosen s)).bind fun z => match z.1 with
          | some _ => PMF.pure ([],{z.2 with stopped:=true})
          | none => (enc (if bit then n else m)).map fun c =>
              (c,{z.2 with native:={s.native with challenged:=true,targets:=[i,j]}})
      else PMF.pure ([],s)
    | none => PMF.pure ([],s)

noncomputable def oracle (P : CP) (p : IBE.Params) (C : Components) (d : Ticket) :=
  dispatch P p d (extraction P d) (body d C)

noncomputable def experiment (P : CP) (p : IBE.Params) (C : Components) (d : Ticket)
    (idx : ℕ) (bit : Bool) (A : Machine 3) :=
  A.runWith (oracle P p C d idx bit) (encodeTuple [IBE.paramsWord p,d.masterTwist]) {}

theorem key_eq (P : CP) (a β ρ z r : Fin P.val.q) :
    extraction P (ticket P a β ρ z) r =
      P.val.curve.encPoint (P.val.curve.smul a.val (readPoint P.val (P.val.g1 r.val))) := by
  have dec (v : Fin P.val.q) : readPoint P.val (P.val.g1 v.val)=BLSArithmetic.point P v.val := by
    rw [Extraction.read_eq];exact BLSExtraction.read_encoded P _ (BLSArithmetic.point_reduced P _)
  simp only [extraction,ticket,dec,BLSArithmetic.scalar_point,Nat.mul_comm]

/-- Only cyclic twist composition and target periodicity are needed to
identify the supplied real DBDH word with the honest pairing input. -/
theorem challenge_eq (P : CP) (a β ρ : Fin P.val.q) (C : Components) (m : Word)
    (twist : ∀ u v : Fin P.val.q, P.val.smul2 u.val (P.val.smul2 v.val P.val.gen2) =
      P.val.smul2 (u.val*v.val%P.val.q) P.val.gen2)
    (period : ∀ n, P.val.pow P.val.gtGen n = P.val.pow P.val.gtGen (n%P.val.q)) :
    body (ticket P a β ρ (a.val*β.val*ρ.val%P.val.q)) C m =
      (KDF.eval C.kdfParams C.kdf (P.val.g2 ρ.val) (P.val.encGT
        (P.val.pair (readPoint P.val (P.val.g1 β.val)) (P.val.smul2 ρ.val (P.val.smul2 a.val P.val.gen2))))).bind
        (fun k => (Cipher.enc C.cipherParams C.cipher k m).map fun ct => encodeTuple [P.val.g2 ρ.val,ct]) := by
  have dec : readPoint P.val (P.val.g1 β.val)=BLSArithmetic.point P β.val := by
    rw [Extraction.read_eq];exact BLSExtraction.read_encoded P _ (BLSArithmetic.point_reduced P _)
  have hp := (Params.primes_of_check P.property.1).2.pos
  rw [dec,twist]
  have bil := P.property.2 β (⟨ρ.val*a.val%P.val.q,Nat.mod_lt _ hp⟩ : Fin P.val.q)
  change P.val.pair (BLSArithmetic.point P β.val)
    (P.val.smul2 (ρ.val*a.val%P.val.q) P.val.gen2) = P.val.pow P.val.gtGen (β.val*(ρ.val*a.val%P.val.q)) at bil
  rw [bil,period (β.val*(ρ.val*a.val%P.val.q)),Nat.mul_mod_mod]
  simp only [body,ticket,Params.gt]
  rw [show a.val*β.val*ρ.val=β.val*(ρ.val*a.val) by ring]

/-- The real ticket induces the complete adaptive reference experiment with
the same guess and stopping rule. The reference computes keys using the
master scalar and computes its KDF target by pairing. -/
theorem adaptive_real (P : CP) (p : IBE.Params) (C : Components) (A : Machine 3)
    (a β ρ : Fin P.val.q) (idx : ℕ) (b : Bool)
    (twist : ∀ u v : Fin P.val.q, P.val.smul2 u.val (P.val.smul2 v.val P.val.gen2) =
      P.val.smul2 (u.val*v.val%P.val.q) P.val.gen2)
    (period : ∀ n, P.val.pow P.val.gtGen n = P.val.pow P.val.gtGen (n%P.val.q)) :
    experiment P p C (ticket P a β ρ (a.val*β.val*ρ.val%P.val.q)) idx b A =
      A.runWith (dispatch P p (ticket P a β ρ (a.val*β.val*ρ.val%P.val.q))
        (fun r => P.val.curve.encPoint (P.val.curve.smul a.val (readPoint P.val (P.val.g1 r.val))))
        (fun m => (KDF.eval C.kdfParams C.kdf (P.val.g2 ρ.val) (P.val.encGT
          (P.val.pair (readPoint P.val (P.val.g1 β.val))
            (P.val.smul2 ρ.val (P.val.smul2 a.val P.val.gen2))))).bind
          (fun k => (Cipher.enc C.cipherParams C.cipher k m).map fun ct => encodeTuple [P.val.g2 ρ.val,ct]))
        idx b) (encodeTuple [IBE.paramsWord p,P.val.g2 a.val]) {} := by
  unfold experiment oracle
  rw [funext (key_eq P a β ρ ⟨_,Nat.mod_lt _ (Params.primes_of_check P.property.1).2.pos⟩),
    funext (fun m => challenge_eq P a β ρ C m twist period)]
  rfl

theorem marked_query (P : CP) (p : IBE.Params) (C : Components) (d : Ticket)
    (idx : ℕ) (b : Bool) (s : State P) (i : Word) (ok : IBE.IsId p i)
    (active : s.stopped=false) (special : s.cache.lookup i=some none) :
    oracle P p C d idx b (2,i) s=PMF.pure (d.specialBase,record P true i s) := by
  simp [oracle,dispatch,record,get,special,active,ok,point]

end Foundations.BonehFranklin.IndexedSimulator
