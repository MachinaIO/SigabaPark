import Definitions.Def_Foundations_AuthenticatedRejection
import Definitions.Def_Foundations_StreamCipher_Reduction

/-! Boneh–Shoup Theorem 9.1, pp. 363–365. The rejection wrapper maintains the
history of successful encryption replies. This includes empty ciphertexts;
malformed requests and one-time overuse leave the history unchanged. -/
namespace Foundations.RejectionRouter
open SigabaNeo AuthenticatedRejection

def rejectWord (cs : History) (w : List Bool) : List Bool :=
  if w ∈ cs then [] else [false]

/-- A valid left-or-right request is forwarded verbatim to the CPA oracle. -/
noncomputable def cpaRequest (p : Cipher.Params) (w : List Bool) : Option (List Bool) :=
  (CPACipher.lorPair p false w).map (fun _ => w)

/-- Shared routing rules. The host parameter is a one-channel encryption oracle.
The private ciphertext log is independent of the host's own state. -/
noncomputable def route {σ : Type} (one : Bool) (request : List Bool → Option (List Bool))
    (host : Fin 1 × List Bool → StateT σ PMF (List Bool)) :
    Fin 2 × List Bool → StateT (History × σ) PMF (List Bool) := fun q (cs,s) =>
  if q.1 = 0 then
    if one ∧ cs ≠ [] then PMF.pure ([], cs, s) else
      match request q.2 with
      | some w => (host (0,w) s).map fun x => (x.1,x.1 :: cs,x.2)
      | none => PMF.pure ([],cs,s)
  else PMF.pure (rejectWord cs q.2,cs,s)

/-- Same local transitions, with the honest encryption distribution exposed. -/
noncomputable def localOracle (p : Cipher.Params) (impl : Impl AE.sig) (one b : Bool)
    (k : List Bool) : Fin 2 × List Bool → StateT History PMF (List Bool) := fun q cs =>
  if q.1 = 0 then
    if one ∧ cs ≠ [] then PMF.pure ([],cs) else
      match CPACipher.lorPair p b q.2 with
      | some m => (AE.enc p impl k m).map fun c => (c,c :: cs)
      | none => PMF.pure ([],cs)
  else PMF.pure (rejectWord cs q.2,cs)

theorem forget_flag (p : Cipher.Params) (impl : Impl AE.sig) (one b : Bool) (k : List Bool)
    (q : Fin 2 × List Bool) (cs : History) (flag : Bool) :
    ((oracle p impl one b true k q (cs,flag)).map fun y => (y.1,y.2.1)) =
      localOracle p impl one b k q cs := by
  unfold oracle localOracle AE.ccaOracle
  by_cases he : q.1 = 0
  · simp only [he, ite_true]
    split
    · simp [mark,validReply,he]
    · cases hh : CPACipher.lorPair p b q.2 <;> simp [mark,validReply,he,PMF.map_comp,Function.comp_def]
  · simp only [he, ite_false, rejectWord]
    split
    · simp [mark,validReply]
    · simp only [PMF.map_comp,Function.comp_def]
      have e : (fun x => ((mark true flag q (AE.decAnswerIn p x, cs)).1, cs)) =
          (fun _ : List Bool × List Bool => ([false],cs)) := by
        funext x
        by_cases h : AE.AcceptsMsg p x <;> simp [mark,validReply,he,AE.decAnswerIn,h]
      change PMF.map (fun x => ((mark true flag q (AE.decAnswerIn p x, cs)).1, cs))
        (AE.dec p impl k q.2) = _
      rw [e]
      exact PMF.map_const _ _

theorem request_eq (p : Cipher.Params) (b : Bool) (w : List Bool) :
    cpaRequest p w = (CPACipher.lorPair p b w).map (fun _ => w) := by
  unfold cpaRequest CPACipher.lorPair
  split
  · split <;> rfl
  · rfl

/-- Local routing reproduces the reject hybrid with a CPA host. -/
theorem cpa_step (p : Cipher.Params) (impl : Impl AE.sig) (one b : Bool) (k : List Bool)
    (q : Fin 2 × List Bool) (cs : History) :
    route one (cpaRequest p) (CPACipher.cpaOracle p (AE.enc p impl k) b) q (cs,()) =
      (localOracle p impl one b k q cs).map (fun x => (x.1,x.2,())) := by
  unfold route localOracle
  by_cases he : q.1 = 0
  · simp only [he,ite_true]
    split
    · simp
    · rw [request_eq p b]
      cases hh : CPACipher.lorPair p b q.2 with
      | none => simp
      | some m => simp [CPACipher.cpaOracle,hh,PMF.map_comp,Function.comp_def]
  · simp [he]

/-- CI hosts accept single messages and keep their own ciphertext log. On all
reachable states the two logs coincide, including repeated and empty replies. -/
theorem ci_step (p : Cipher.Params) (impl : Impl AE.sig) (one b : Bool) (k : List Bool)
    (q : Fin 2 × List Bool) (cs : History) :
    route one (CPACipher.lorPair p b) (AE.ciOracle p impl k) q (cs,cs) =
      (localOracle p impl one b k q cs).map (fun x => (x.1,x.2,x.2)) := by
  unfold route localOracle
  by_cases he : q.1 = 0
  · simp only [he,ite_true]
    split
    · simp
    · cases hh : CPACipher.lorPair p b q.2 with
      | none => simp
      | some m =>
        have hm : Cipher.IsMsg p m := by
          unfold CPACipher.lorPair at hh
          split at hh
          · split at hh <;> simp_all
            split at hh <;> simp_all
          · simp at hh
        simp [AE.ciOracle,hm,PMF.map_comp,Function.comp_def]
  · simp [he]

noncomputable def localGame (p : Cipher.Params) (impl : Impl AE.sig) (one b : Bool)
    (A : Machine 2) := (uniformWord p.keyLen).bind fun k =>
  A.runWith (localOracle p impl one b k) (Cipher.paramsWord p) []

theorem local_project (p : Cipher.Params) (impl : Impl AE.sig) (one b : Bool) (A : Machine 2) :
    (game p impl one b true A).map (fun x => (x.1,x.2.1)) = localGame p impl one b A := by
  rw [game, PMF.map_bind,localGame]
  apply congrArg _
  funext k
  exact CSKit.runWith_forget _ _ (forget_flag p impl one b k) _ [] false

theorem cpa_run (p : Cipher.Params) (impl : Impl AE.sig) (one b : Bool) (k : List Bool)
    (A : Machine 2) :
    A.runWith (route one (cpaRequest p) (CPACipher.cpaOracle p (AE.enc p impl k) b))
      (Cipher.paramsWord p) ([],()) =
    (A.runWith (localOracle p impl one b k) (Cipher.paramsWord p) []).map
      (fun x => (x.1,x.2,())) :=
  OneShot.runWith_relabel _ _ (fun cs => (cs,())) (cpa_step p impl one b k) _ []

theorem ci_run (p : Cipher.Params) (impl : Impl AE.sig) (one b : Bool) (k : List Bool)
    (A : Machine 2) :
    A.runWith (route one (CPACipher.lorPair p b) (AE.ciOracle p impl k))
      (Cipher.paramsWord p) ([],[]) =
    (A.runWith (localOracle p impl one b k) (Cipher.paramsWord p) []).map
      (fun x => (x.1,x.2,x.2)) :=
  OneShot.runWith_relabel _ _ (fun cs => (cs,cs)) (ci_step p impl one b k) _ []

end Foundations.RejectionRouter
