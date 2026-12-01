import Definitions.Def_Foundations_DHROMDecisionAdversary
import Definitions.Def_Foundations_LamportGenU
import Definitions.Def_Foundations_FDHChallengeCache

/-! # Simultaneous public ROM and live interactive DH tests
The last virtual channel is a genuine uniform lazy ROM. Other channels issue
the corresponding live tests to the DH challenger. The attacker's ordinary
input remains the sampled challenge pair. -/
namespace Foundations.DHROMDecisionHash
open SigabaNeo SigabaNeo.Inline Cslib ROM ROMKDF CacheEncoding DLog DHSigncryptionROM
open SigncryptionAEPorts CSM MRoutine
variable {k : ℕ}

def route (j : Fin (k+1)) : Option (Fin k) := if ok : j.val<k then some ⟨j.val,ok⟩ else none
def space (h : ROM.Params) (T : ℕ) := storeCap h T T
def swapWidth (h : ROM.Params) (T : ℕ) := 2*space h T+2*T+3
noncomputable def localM (h : ROM.Params) (T : ℕ) :=
  (LamportGenU.swapM (swapWidth h T)).andThenLin (HashHandler.machine h T T)
noncomputable def native (h : ROM.Params) (A : Machine (k+1)) :=
  DHROMDecisionAdversary.machine route (fun _ => localM h A.time)
    (space h A.time) (h.outLen+1) A (enc A.time empty)

noncomputable def host {U : Type} (hh : Word → StateT State PMF Word)
    (O : Fin k × Word → StateT U PMF Word) (q : Fin (k+1) × Word) (s : State × U) : PMF (Word × State × U) :=
  match route q.1 with
  | none => (hh q.2 s.1).map fun (z : Word × State) => (z.1,z.2,s.2)
  | some j => (O (j,q.2) s.2).map fun (z : Word × U) => (z.1,s.1,z.2)

theorem localLaw (h : ROM.Params) (T : ℕ) (q : Word) (s : State) (hq : q.length≤T)
    (good : BoundedHost.Good h T T s) :
    (localM h T).run (encodeTuple [enc T s,q])=
      (BoundedHost.hash h T q s).map (fun r => encodeTuple [r.1,enc T r.2]) := by
  have hs := size h T T s good
  rw [localM,Machine.run_andThenLin,LamportGenU.swap_run,PMF.pure_bind]
  · exact HashHandler.law _ _ _ _ _ (by omega) good
  simp [GGM.length_encodeTuple',swapWidth,space];omega

theorem run {U : Type} (h : ROM.Params) (A : Machine (k+1)) (O : Fin k × Word → StateT U PMF Word)
    (input : Word) (u : U) (capO : ∀ q v,∀ r∈(O q v).support,r.1.length≤1) :
    (native h A).runWith O input u=
      (A.runWith (host (ROM.hash h true) O) input (empty,u)).map (fun z => (z.1,z.2.2)) := by
  let T := A.time
  let S := space h T
  let L := h.outLen+1
  let H := ports (route (k:=k)) (fun _ => localM h T) (T+S+L+1) T L
  let F := BoundedHost.hash h T
  let J := host F O
  have rep (j : Fin (k+1)) (q : Word) (s : State) (hq : q.length≤T) (hs : BoundedHost.Good h T T s) :
      Relay.FwdRuns O (H j) (Inline.layout q [] (enc T s)) (fun v =>
        (J (j,q) (s,v)).map fun z => (Inline.layout q z.1 (enc T z.2.1),z.2.2)) := by
    let D : Step (k+1) := fun _ w _ => (F w s).map (Prod.map id (enc T))
    have z := physicalAt route (fun _ => localM h T) D O T S L
      (fun rq v r hr => (capO rq v r hr).trans (by dsimp [L];omega)) j q (enc T s) hq (size _ _ _ _ hs)
      (fun _ => by simpa [D,F,PMF.map_comp,Function.comp_def] using localLaw h T q s hq hs)
      (by
        intro r hr
        obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
        obtain ⟨ok,l⟩ := BoundedHost.step h T T q s hq hs w hw
        exact ⟨l.trans (by dsimp [L];omega),size _ _ _ _ ok⟩)
    convert z using 1
    funext v
    cases e : route j <;> simp [J,host,joint,e,D,PMF.map_comp,Function.comp_def]
  have keep (j : Fin (k+1)) (q : Word) (s : State) (v : U) (hq : q.length≤T)
      (hs : BoundedHost.Good h T T s) (r : Word × State × U) (hr : r∈(J (j,q) (s,v)).support) :
      BoundedHost.Good h T T r.2.1 ∧ r.1.length≤L := by
    dsimp only [J,host] at hr
    split at hr
    · obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
      obtain ⟨ok,l⟩ := BoundedHost.step h T T q s hq hs w hw
      exact ⟨ok,l.trans (by dsimp [L];omega)⟩
    · obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
      exact ⟨hs,(capO _ _ w hw).trans (by dsimp [L];omega)⟩
  have eq := InlineFwd.runWith_fwdMachine H A (enc T empty) _ L O (enc T) (BoundedHost.Good h T T) J
    (fun j => Finset.single_le_sum (fun a _ => Nat.zero_le ((H a).time)) (Finset.mem_univ j)) rep keep
    empty (BoundedHost.initial ..) rfl input u
  apply eq.trans
  apply congrArg (PMF.map _)
  symm
  have bd := (Turing.MultiTapePTM.query_bounds_runOracle A.machine A.time input).1
  apply PKE.runWith_congr_budget _ J (fun s => s.1.publicLog.length) T _ _
    (bd.of_le (by intro e;rcases e with _|_ <;> simp)) (empty,u) (by simp [empty,T])
  · intro q s active
    cases e : route q.1 <;> simp [J,host,e,F,BoundedHost.hash,active]
  · intro q s r hr
    unfold host at hr
    split at hr
    · obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
      simp [hash_logged h _ _ _ hw]
    · obtain ⟨w,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
      simp

noncomputable def experiment (h : ROM.Params) (G : GroupDesc) (e : ℕ → ℕ → Fin k → ℕ) (A : Machine (k+1)) :=
  G.expLaw.bind fun a => G.expLaw.bind fun b =>
    (A.runWith (host (ROM.hash h true) (DHROMDecisionAdversary.decision G (e a b)))
      (encodeTuple [G.elt a,G.elt b]) (empty,())).map (fun r => (r.1,shared G a b))

theorem game (h : ROM.Params) (G : GroupDesc) (e : ℕ → ℕ → Fin k → ℕ) (A : Machine (k+1)) :
    challenge G e (native h A)=experiment h G e A := by
  unfold challenge experiment
  apply congrArg (PMF.bind _)
  funext a
  apply congrArg (PMF.bind _)
  funext b
  rw [show (fun (q : Fin k × Word) (s : Unit) => PMF.pure (test G (e a b q.1) q.2,s))=
    DHROMDecisionAdversary.decision G (e a b) from rfl,run h A _ _ ()]
  · change ((PMF.map _ _).bind _) = _
    rw [PMF.bind_map]
    rfl
  intro q u r hr
  rw [DHROMDecisionAdversary.decision,PMF.mem_support_pure_iff] at hr
  subst r
  unfold test
  split <;> simp [encBit]
end Foundations.DHROMDecisionHash
