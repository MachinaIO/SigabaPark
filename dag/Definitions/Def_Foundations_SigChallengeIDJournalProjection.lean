import Definitions.Def_Foundations_SigChallengeIDResponseJournal
import Definitions.Def_Foundations_SchnorrIDC_SimOracle

/-! # Pointwise oracle refinement while retaining the terminal journal

The active game and the public challenge-response session handler agree
on every clean state. The prover continuation is always the empty word
until consumed. The public lemma permits a whole-run projection retaining
both the captured pair and the primitive signing journal.
-/
namespace Foundations.SigChallengeIDJournalProjection
open SigabaNeo Cslib SigChallengeID SigChallengeIDGuard SigChallengeIDActiveCalls SigChallengeIDSession
open SigChallengeIDResponseJournal (reference erase)
theorem slot_clean {s : ID.GameState} (hs : Clean s) {i : ℕ} {w : W}
    (h : s.provers.getD i none = some w) : w=[] := by
  rw [List.getD_eq_getElem?_getD] at h
  cases he : s.provers[i]? with
  | none => simp [he] at h
  | some t =>
    have eq : t=some w := by simpa [he] using h
    exact hs _ (List.mem_of_getElem? (he.trans (congrArg some eq)))

theorem first (p : ID.Params) (pw : W) (n B : ℕ) (G S V : Machine) (hv : V.Deterministic)
    (sk : W) : ID.prove1 p (impl p pw n B G S V hv) sk = PMF.pure ([],[]) := by
  change ((GlueP.wordMP _).run _ |>.map _ |>.map _) = _
  rw [GlueP.run_wordMP,PMF.pure_map,PMF.pure_map]
  change PMF.pure (((decodeTuple 2 (encodeTuple [[],[]])).getD 0 []),
    ((decodeTuple 2 (encodeTuple [[],[]])).getD 1 [])) = _
  rw [show 2 = ([[],[]] : List W).length from rfl,decodeTuple_encodeTuple]; rfl

theorem step (p : ID.Params) (I : Impl ID.sig) (atk : ID.Attack) (noEav : atk.eavesdrop=false)
    (n : ℕ) (vk sk : W) (sign : W → PMF W) (decision : W → W → PMF W)
    (f : ID.prove1 p I sk=PMF.pure ([],[]))
    (u : ∀ t, ID.verify1 p I vk t=(uniformWord n).map (fun c => (c,c)))
    (r : ∀ c, ID.prove2 p I sk [] c=if c.length=n then sign c else PMF.pure [])
    (d : ∀ c z, ID.verify2 p I vk c z=decision c z)
    (q : Fin 6 × W) (s : ID.GameState) (hs : Clean s) :
    handler atk n sign decision q s = ID.oracle p I atk vk sk q s := by
  rcases q with ⟨i,x⟩
  fin_cases i <;> simp (config:={decide:=true}) only [handler,ID.oracle,Prod.fst,Prod.snd,
    noEav,Bool.false_and,Bool.false_eq_true,ite_false,ite_true,f,u,d,PMF.pure_map,PMF.map_comp]
  · split
    · unfold prove
      cases hq : decodeArgs 2 x with
      | none => rfl
      | some xs =>
        rcases xs with _|⟨idx,_|⟨c,_|⟨w,ws⟩⟩⟩ <;> try rfl
        cases hi : ID.decodeIndex idx with
        | none => simp [hi]
        | some j =>
          cases hp : s.provers.getD j none with
          | none => simp only [hi,hp]
          | some w => simp only [hi,hp,slot_clean hs hp,r]
    · rfl
  · rfl
  · rfl


theorem clean_step (atk : ID.Attack) (n : ℕ) (sig : W → PMF W) (dec : W → W → PMF W)
    (q : Fin 6 × W) (s : ID.GameState) (hs : Clean s) :
    ∀ x ∈ (handler atk n sig dec q s).support, Clean x.2 := by
  unfold handler prove SigChallengeIDSession.finish
  repeat' split
  all_goals intro x hx
  all_goals first
    | obtain ⟨u,hu,rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
    | obtain rfl := (PMF.mem_support_pure_iff ..).1 hx
  all_goals first
    | exact hs
    | intro w hw; rcases List.mem_append.mp hw with old|last; exact hs _ old;simpa using last
    | intro w hw;rcases List.mem_or_eq_of_mem_set hw with old|bad;exact hs _ old;contradiction

theorem whole (p : ID.Params) (I : Impl ID.sig) (atk : ID.Attack) (he : atk.eavesdrop=false) (n : ℕ)
    (vk sk : W) (sig : W → PMF W) (dec : W → W → PMF W)
    (f : ID.prove1 p I sk=PMF.pure ([],[]))
    (u : ∀ t, ID.verify1 p I vk t=(uniformWord n).map (fun c => (c,c)))
    (r : ∀ c, ID.prove2 p I sk [] c=if c.length=n then sig c else PMF.pure [])
    (d : ∀ c z, ID.verify2 p I vk c z=dec c z)
    (A : Machine atk.channels.length) (input : W) :
    A.runWith (fun q => reference atk n sig dec (atk.channels.get q.1,q.2)) input ({},none,[]) =
      (A.runWith (SigChallengeIDSigningHistory.handler p I n atk vk sk) input ((({} : MACChallengeIDTrace.Trace),none),[])).map
        (fun y => (y.1,erase y.2)) := by
  let O := SigChallengeIDSigningHistory.handler p I n atk vk sk
  let inv (s : SigChallengeIDSigningHistory.Journal) := Clean s.1.1.game
  have eq (s : SigChallengeIDSigningHistory.Journal) (hs : inv s) (q : Fin atk.channels.length × W) :=
    (step p I atk he n vk sk sig dec f u r d (atk.channels.get q.1,q.2) s.1.1.game hs).symm
  apply SchnorrID.runWith_stateMap_inv O (fun q => reference atk n sig dec (atk.channels.get q.1,q.2))
    erase inv _ _ (A.machine.runOracle A.time input) ((({} : MACChallengeIDTrace.Trace),none),[]) (by simp [inv,Clean])
  · intro q s hs
    exact SigChallengeIDResponseJournal.projected p I atk n vk sk sig dec q s (eq s hs q)
  · intro q s hs y hy
    obtain ⟨b,hb,rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    obtain ⟨a,ha,rfl⟩ := (PMF.mem_support_map_iff ..).1 hb
    obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
    change x ∈ (ID.oracle p I atk vk sk (atk.channels.get q.1,q.2) s.1.1.game).support at hx
    rw [eq s hs q] at hx
    exact clean_step atk n sig dec _ s.1.1.game hs x hx

end Foundations.SigChallengeIDJournalProjection
