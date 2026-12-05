import Definitions.Def_Foundations_OPRFOneMoreSerialSpace
import Definitions.Def_Foundations_ROMReachableReplay

/-! # Per-request coupling for the inlined one-more reducer
The only digest codec requirement is that the source returns the ROM word unchanged.
Malformed packets and solve requests use precisely the ordinary challenger decoder. -/
namespace Foundations.OPRFOneMoreSerialCoupling
open SigabaNeo Cslib ROM OPRFOneMoreClient OPRFOneMoreTapeView OPRFOneMoreTargetDriver
open OPRFOneMoreSerialSpace OPRFOneMoreCacheCapacity OPRFOneMoreHashTransaction
open OPRFOneMoreNativePorts OPRFOneMoreCacheTapes FSCacheTape ROMReachableReplay
variable {G : Type} [DecidableEq G]

noncomputable def full (C : Codec G Word) (R : BLSRecognition.Message C.group) (U : PMF G)
    (power : G → G) (K w ell : ℕ) :=
  ROMStatefulDriver.host (plan C R (capacity K) K (limit K) w ell) w (oracle C U power)
noncomputable def physical (C : Codec G Word) (R : BLSRecognition.Message C.group) (U : PMF G)
    (power : G → G) (K w ell : ℕ) (q : Fin 3 × Word) :=
  full C R U power K w ell (q.1.castSucc.castSucc,q.2)

private theorem sameLookup (x : Word) (l : List (Word × G)) :
    @List.lookup _ _ (instBEqOfDecidableEq) x l = l.lookup x := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    by_cases h : x=z.1
    · subst x;simp [List.lookup]
    · have left : @BEq.beq Word instBEqOfDecidableEq x z.1=false := by letI : BEq Word := instBEqOfDecidableEq;exact beq_eq_false_iff_ne.mpr h
      have right : (x==z.1)=false := beq_eq_false_iff_ne.mpr h
      simp [List.lookup,left,right,ih]

private theorem takeLaw (C : Codec G Word) (fallback : G) (f : Frame G) (x : Word) (g : G) (gs : List G) (bank : f.bank=g::gs) :
    OPRFOneMoreStateDriver.take fallback x (typed f)=((alloc C f x g gs).1,typed (alloc C f x g gs).2) := by
  unfold OPRFOneMoreStateDriver.take typed alloc next
  simp only [sameLookup,bank]
  cases f.cache.first.lookup x <;> rfl

def Solves (f : Frame G) : Frame G := {f with ledger:={f.ledger with solves:=f.ledger.solves+1}}
private theorem solved (C : Codec G Word) (K n : ℕ) (f : Frame G) (h : Fits C K n f) : Fits C K n (Solves f) :=
  {h with valid := {h.valid with split:=h.valid.split}}

private theorem point {Z S T : Type} (u : Z → S) (v : Z → T) (ok : Z → Prop)
    (w : Word) (z : Z) (h : ok z) (p : PMF (Word × S)) (q : PMF (Word × T))
    (hp : p=PMF.pure (w,u z)) (hq : q=PMF.pure (w,v z)) :
    ∃ d : PMF (Word × Z),p=d.map (liftState u) ∧ q=d.map (liftState v) ∧ ∀ r∈d.support,ok r.2 :=
  ⟨PMF.pure (w,z),by simpa [liftState] using hp,by simpa [liftState] using hq,by simpa using h⟩

set_option maxHeartbeats 1200000 in
theorem coupling (C : Codec G Word) (R : BLSRecognition.Message C.group) (U : PMF G) (power : G → G)
    (fallback : G) (K w ell : ℕ) (width : ∀ a,(C.group a).length=w) (hw : w≤K) (he : ell≤K)
    (digest : ∀ y,C.digest y=y) :
    Coupling K (physical C R U power K w ell) (OPRFOneMoreStateDriver.host C (uniformWord ell) power fallback)
      (raw C) typed (Fits C K) := by
  refine ⟨fun n f h => weaken C K n f h,?_⟩
  intro n f q h len
  have wid (v : G) := (width v).le.trans hw
  obtain ⟨ht,hd,pack⟩ := space C K (n+1) f h wid
  have hm := h.valid.count.le.trans (show f.cache.first.length≤K by have := h.first;omega)
  have second : f.cache.second.length≤K := by have := h.second;omega
  have small : K≤limit K := by unfold limit;nlinarith
  obtain ⟨o,z⟩ := q
  change z.length≤K at len
  have room := (pack z len).1
  change (encodeTuple [OPRFOneMoreDriverPorts.store C f.tab f.cache f.bank,z]).length≤capacity K at room
  have prior := weaken C K n f h
  fin_cases o
  · obtain ⟨g,gs,bank⟩ : ∃ g gs,f.bank=g::gs := by cases e : f.bank with
      | nil => have := h.left;rw [e] at this;simp at this
      | cons g gs => exact ⟨g,gs,rfl⟩
    let a := alloc C f z g gs
    obtain ⟨fit,_,_⟩ := allocated C K n f h wid z len g gs bank
    apply point (raw C) typed (Fits C K n) (C.group a.1) a.2 fit
    · have step := OPRFOneMoreTargetHash.first C R (capacity K) K (limit K) w ell U power width f.tab f.cache h.valid.represents h.valid.covered z g gs hm (len.trans small) ht f.ledger
      dsimp only [physical,full,OPRFOneMoreSerialSpace.raw,a,alloc]
      rw [bank]
      exact step (by rwa [←bank])
    · simp [OPRFOneMoreStateDriver.host,decode,OPRFOneMoreStateDriver.port,takeLaw C fallback f z g gs bank,a]
  · cases val : decode C 1 z with
    | none =>
      apply point (raw C) typed (Fits C K n) [] f prior
      · exact OPRFOneMoreTargetHash.malformed C R _ _ _ _ _ U power z _ _ val room
      · simp [OPRFOneMoreStateDriver.host,val,OPRFOneMoreStateDriver.port]
    | some req =>
      have shape : ∃ x v,req=Sum.inr (Sum.inl (x,v)) := by
        simp only [decode,show (1:Fin 3)≠0 from by decide,ite_false,ite_true] at val
        split at val <;> simp_all
        rename_i x b _
        cases hx : C.parse b <;> simp_all
        exact ⟨_,_,val.symm⟩
      obtain ⟨x,v,rfl⟩ := shape
      have canon := OPRFOneMoreTargetHash.canonical C z x v val
      have key : (secondKey C.group x v).length≤K := by simpa only [secondKey,←canon] using len
      have hx : x.length≤K := by rw [canon,PRFMAC.length_two] at len;omega
      obtain ⟨g,gs,bank⟩ : ∃ g gs,f.bank=g::gs := by cases e : f.bank with
        | nil => have := h.left;rw [e] at this;simp at this
        | cons g gs => exact ⟨g,gs,rfl⟩
      let a := (alloc C f x g gs).2
      obtain ⟨fit,inside,space'⟩ := allocated C K n f h wid x hx g gs bank
      let d := OPRFOneMoreClient.secondLaw (uniformWord ell) a.cache x v
      let update := fun r : Word × Cache Word G Word => (r.1,{a with cache:=r.2})
      refine ⟨d.map update,?_,?_,?_⟩
      · have step := OPRFOneMoreTargetHash.second C R (capacity K) K (limit K) w ell U power width f.tab f.cache h.valid.represents h.valid.covered x g v gs hm (hx.trans small) ht second (he.trans small) (key.trans small) hd f.ledger z val (by simpa only [←bank] using room)
        rw [PMF.map_comp]
        dsimp only [physical,full,OPRFOneMoreSerialSpace.raw,update,a,alloc,liftState,d,Function.comp_apply]
        rw [bank]
        exact step
      · change OPRFOneMoreStateDriver.port C (uniformWord ell) power fallback (decode C 1 z) (typed f)=_
        simp only [val,OPRFOneMoreStateDriver.port,takeLaw C fallback f x g gs bank,PMF.map_comp]
        apply congrArg (fun fn => d.map fn)
        funext r
        simp [liftState,typed,update,a,digest]
      · intro r hr
        obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
        exact inserted C K n a fit x v hx inside space' ell he y hy
  · have step := OPRFOneMoreTargetTransactions.solveStep C R (capacity K) K (limit K) w ell U power (fun g => (width g).le)
      z (raw C f).1 f.ledger room (fun a ha => (pack a (ha.trans hw)).2)
    cases val : C.parse z with
    | none =>
      apply point (raw C) typed (Fits C K n) [] f prior
      · dsimp only [physical,full,Solves,OPRFOneMoreSerialSpace.raw] at *
        simp only [oracle,show (1:Fin 2)≠0 from by decide,ite_false,val,PMF.pure_map] at step
        exact step
      · simp [OPRFOneMoreStateDriver.host,decode,val,OPRFOneMoreStateDriver.port]
    | some v =>
      apply point (raw C) typed (Fits C K n) (C.group (power v)) (Solves f) (solved _ _ _ _ prior)
      · dsimp only [physical,full,Solves,OPRFOneMoreSerialSpace.raw] at *
        simp only [oracle,show (1:Fin 2)≠0 from by decide,ite_false,val,PMF.pure_map] at step
        exact step
      · simp [OPRFOneMoreStateDriver.host,decode,val,OPRFOneMoreStateDriver.port,typed,Solves]

end Foundations.OPRFOneMoreSerialCoupling
