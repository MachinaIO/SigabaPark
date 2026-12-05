import Definitions.Def_Foundations_PKEAuthenticatedHeader
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation

/-! Full adaptive experiments for fixed-width associated data. Forwarded
encryption uses the ordinary PKE query format. Only fresh ciphertexts are
submitted for ordinary decryption. Malformed tuples preserve both logs. -/
namespace Foundations.PKE.HeaderRelay
open SigabaNeo Cslib AuthenticatedHeader
abbrev W := List Bool
variable (p src : Params) (I : Impl sig) (D : ℕ)
def Domain := ∀ d m : W, d.length = D → IsMsg p m → IsMsg src (pack d m)

noncomputable def admit (q : W) : Option (W × W × W) := do
  let [m,v,d] ← decodeArgs 3 q | none
  if IsMsg p m ∧ IsMsg p v ∧ m.length=v.length ∧ d.length=D then some (m,v,d) else none

theorem admissible {q m v d : W} (h : admit p D q=some (m,v,d)) :
    IsMsg p m ∧ IsMsg p v ∧ m.length=v.length ∧ d.length=D := by
  unfold admit at h
  cases hh : decodeArgs 3 q with
  | none => simp [hh] at h
  | some l =>
    obtain _|⟨a,_|⟨b,_|⟨z,_|⟨c,l⟩⟩⟩⟩ := l <;> simp [hh] at h
    obtain ⟨hg,rfl,rfl,rfl⟩ := h; exact hg

noncomputable def decFields (q : W) : Option (W × W) := do
  let [c,d] ← decodeArgs 2 q | none
  if d.length=D then some (c,d) else none

theorem dec_width {q c d : W} (h : decFields D q = some (c,d)) : d.length=D := by
  unfold decFields at h
  cases hh : decodeArgs 2 q with
  | none => simp [hh] at h
  | some l =>
    obtain _|⟨a,_|⟨b,_|⟨z,l⟩⟩⟩ := l <;> simp [hh] at h
    obtain ⟨hg,rfl,rfl⟩ := h; exact hg

def merge (L : Log) := (L,L.map Prod.fst)
noncomputable def oracle (pk sk : W) (single bit : Bool) (q : Fin 2 × W) (L : Log) : PMF (W × Log) :=
  if q.1=encOp then
    if single ∧ L≠[] then PMF.pure ([],L) else
    match admit p D q.2 with
    | none => PMF.pure ([],L)
    | some (m,v,d) => (enc src I pk (pack d (if bit then v else m))).map fun c => (c,L++[(c,d)])
  else match decFields D q.2 with
    | none => PMF.pure ([],L)
    | some (c,d) => (actual p src I L d sk c).map (·,L)

noncomputable def handler {S : Type} (O : Fin 2 × W → StateT S PMF W) (single : Bool)
    (q : Fin 2 × W) (s : Log × S) : PMF (W × Log × S) :=
  if q.1=encOp then
    if single ∧ s.1≠[] then PMF.pure ([],s) else
    match admit p D q.2 with
    | none => PMF.pure ([],s)
    | some (m,v,d) => (O (encOp,encodeTuple [pack d m,pack d v]) s.2).map fun r => (r.1,s.1++[(r.1,d)],r.2)
  else match decFields D q.2 with
    | none => PMF.pure ([],s)
    | some (c,d) => if (c,d)∈s.1 then PMF.pure ([],s)
      else if c∈s.1.map Prod.fst then PMF.pure (encResult none,s)
      else (O (decOp,c) s.2).map fun r => (unpack p d r.1,s.1,r.2)

theorem normalize (h : Domain p src D) (d w : W) (hw : d.length=D) :
    unpack p d (encResult (decodeResult src w)) = unpack p d w := by
  cases w with
  | nil => rfl
  | cons a z =>
    cases a
    · rfl
    · by_cases hz : IsMsg src z
      · simp [decodeResult,hz,encResult]
      · have hbad : ¬ (z.take d.length=d ∧ IsMsg p (z.drop d.length)) := by
          rintro ⟨he,hm⟩
          have hp := h d _ hw hm
          have ez : pack d (z.drop d.length) = z := (congrArg (· ++ z.drop d.length) he.symm).trans (List.take_append_drop ..)
          rw [ez] at hp
          exact hz hp
        simp [decodeResult,hz,unpack,encResult,hbad]

private theorem forward_enc (h : Domain p src D) (pk m v d : W) (bit : Bool)
    (hm : IsMsg p m) (hv : IsMsg p v) (he : m.length=v.length) (hd : d.length=D) :
    encAnswer src I bit pk (encodeTuple [pack d m,pack d v]) =
      some (enc src I pk (pack d (if bit then v else m))) := by
  have hl : (pack d m).length=(pack d v).length := by simp [pack,he]
  have ha := CPACipher.decodeArgs_encodeTuple [pack d m,pack d v]
  cases bit <;> simp [encAnswer,show decodeArgs 2 (encodeTuple [pack d m,pack d v])=_ from ha,
    h d _ hd hm,h d _ hd hv,hl]

theorem step (h : Domain p src D) (hc : Correct src I) {pk sk : W}
    (hk : (pk,sk)∈(keyGen src I).support) (single bit : Bool) (q : Fin 2 × W)
    (L : Log) (hL : Witnessed src I pk D L) :
    handler p D (ccaOracle src I single bit pk sk) single q (merge L) =
    (oracle p src I D pk sk single bit q L).map fun r => (r.1,merge r.2) := by
  by_cases he : q.1=encOp
  · simp only [handler,oracle,he,ite_true,merge]
    by_cases hs : single ∧ L≠[]
    · simp [hs]
    · simp only [hs,ite_false]
      cases ha : admit p D q.2 with
      | none => simp
      | some a =>
        obtain ⟨m,v,d⟩ := a
        obtain ⟨hm,hv,hlen,hd⟩ := admissible p D ha
        have hh : ¬(single ∧ L.map Prod.fst ≠ []) := by simpa using hs
        simp [ccaOracle,hs,hh,forward_enc p src I D h pk m v d bit hm hv hlen hd,PMF.map_comp,Function.comp_def]
  · simp only [handler,oracle,he,ite_false,merge]
    cases ha : decFields D q.2 with
    | none => simp
    | some a =>
      obtain ⟨c,d⟩ := a
      have hd := dec_width D ha
      dsimp only
      rw [← decrypt_query p src I hc hk hd hL]
      by_cases hm : (c,d)∈L
      · simp [simulated,hm]
      · by_cases hr : c ∈ L.map Prod.fst
        · simp [simulated,hm,hr]
        · simp [simulated,hm,hr,ccaOracle,decOp,encOp,decrypt,PMF.map_comp,Function.comp_def,normalize p src D h d _ hd]

theorem preserve (h : Domain p src D) (pk sk : W) (single bit : Bool) (q : Fin 2 × W) (L : Log)
    (hL : Witnessed src I pk D L) (a : W) (R : Log) (hr : (a,R) ∈ (oracle p src I D pk sk single bit q L).support) :
    Witnessed src I pk D R := by
  unfold oracle at hr
  split at hr
  · split at hr
    · exact (Prod.mk.inj ((PMF.mem_support_pure_iff ..).mp hr)).2.symm ▸ hL
    · split at hr
      next => exact (Prod.mk.inj ((PMF.mem_support_pure_iff ..).mp hr)).2.symm ▸ hL
      next m v d ha =>
        obtain ⟨c,hc,eq⟩ := (PMF.mem_support_map_iff ..).mp hr
        cases eq
        obtain ⟨hm,hv,_,hd⟩ := admissible p D ha
        intro z d' hz
        rcases List.mem_append.mp hz with hz|hz
        · exact hL z d' hz
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hz)
          exact ⟨hd,_,h _ _ hd (by split <;> assumption),hc⟩
  · split at hr
    next => exact (Prod.mk.inj ((PMF.mem_support_pure_iff ..).mp hr)).2.symm ▸ hL
    next =>
      obtain ⟨v,_,eq⟩ := (PMF.mem_support_map_iff ..).mp hr
      cases eq; exact hL

theorem adaptive (h : Domain p src D) (hc : Correct src I) {pk sk : W}
    (hk : (pk,sk)∈(keyGen src I).support) (single bit : Bool) (A : Machine 2) (x : W) :
    A.runWith (handler p D (ccaOracle src I single bit pk sk) single) x (merge []) =
      (A.runWith (oracle p src I D pk sk single bit) x []).map fun r => (r.1,merge r.2) := by
  symm
  apply ProbOracleComp.runWith_map_state_of_invariant _ _ merge (Witnessed src I pk D)
    (preserve p src I D h pk sk single bit) (fun q s hs => (step p src I D h hc hk single bit q s hs).symm)
  simp [Witnessed]

end Foundations.PKE.HeaderRelay
