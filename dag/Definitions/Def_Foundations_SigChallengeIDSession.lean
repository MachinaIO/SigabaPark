import Definitions.Def_Foundations_SigChallengeIDActiveCalls
import Definitions.Def_Foundations_CramerShoup_Kit

/-! # Public session management for active challenge–response security

The simulator receives signing and decision interfaces, a uniform challenge
length, and the public/weak attack flags. Its five operations implement the
phase boundary and interleaved session indices of Attack Game 18.3. It
requires neither a signing key nor access to any prover state.
-/
namespace Foundations.SigChallengeIDSession
open SigabaNeo Cslib SigChallengeID SigChallengeIDGuard SigChallengeIDActiveCalls

abbrev Reply := PMF (W × ID.GameState)
def Clean (s : ID.GameState) : Prop := ∀ w, some w ∈ s.provers → w=[]

private theorem open_clean {s : ID.GameState} (hs : Clean s) :
    Clean { s with provers := s.provers ++ [some []] } := by
  intro w hw
  rcases List.mem_append.mp hw with h|h
  · exact hs _ h
  · simpa using h

private theorem close_clean {s : ID.GameState} (hs : Clean s) (i : ℕ) :
    Clean {s with provers := s.provers.set i none} := by
  intro w hw
  rcases List.mem_or_eq_of_mem_set hw with hh|hh
  · exact hs _ hh
  · contradiction

private theorem slot_clean {s : ID.GameState} (hs : Clean s) {i : ℕ} {w : W}
    (h : s.provers.getD i none = some w) : w=[] := by
  rw [List.getD_eq_getElem?_getD] at h
  cases he : s.provers[i]? with
  | none => simp [he] at h
  | some t =>
    have eq : t=some w := by simpa [he] using h
    exact hs _ (List.mem_of_getElem? (he.trans (congrArg some eq)))

noncomputable def prove (n : ℕ) (sign : W → PMF W) (req : W) (s : ID.GameState) : Reply :=
  let fail := PMF.pure ([],s)
  match decodeArgs 2 req with
  | some [idx,c] =>
    match ID.decodeIndex idx with
    | some i =>
      match s.provers.getD i none with
      | some _ => (if c.length=n then sign c else PMF.pure []).map
          (fun z => (z,{s with provers := s.provers.set i none}))
      | none => fail
    | none => fail
  | _ => fail

noncomputable def finish (decision : W → W → PMF W) (req : W) (s : ID.GameState) : Reply :=
  let fail := PMF.pure ([],s)
  match decodeArgs 2 req with
  | some [idx,z] =>
    match ID.decodeIndex idx with
    | some i =>
      match s.verifiers.getD i none with
      | some (c,attempt) =>
        (decision c z).map (fun b => (encBit (b == encBit true),
          {s with verifiers := s.verifiers.set i none, won := s.won || (attempt && b == encBit true)}))
      | none => fail
    | none => fail
  | _ => fail

noncomputable def handler (atk : ID.Attack) (n : ℕ) (sign : W → PMF W) (decision : W → W → PMF W)
    (q : Fin 6 × W) (s : ID.GameState) : Reply :=
  if q.1=1 then
    if atk.probeProver && !s.impersonating then PMF.pure (encodeTuple [unary s.provers.length,[]],
      {s with provers := s.provers ++ [some []]}) else PMF.pure ([],s)
  else if q.1=2 then
    if atk.probeProver && !s.impersonating then prove n sign q.2 s else PMF.pure ([],s)
  else if q.1=3 then PMF.pure ([],{s with impersonating := true})
  else if q.1=4 then
    if ID.mayOpenVerifier atk s then (uniformWord n).map (fun c =>
      (encodeTuple [unary s.verifiers.length,c],
        { s with verifiers := s.verifiers ++ [some (c,s.impersonating)]
                 attempts := if s.impersonating then s.attempts+1 else s.attempts})) else PMF.pure ([],s)
  else if q.1=5 then finish decision q.2 s else PMF.pure ([],s)

private theorem first (p : ID.Params) (pw : W) (n B : ℕ) (G S V : Machine) (hv : V.Deterministic)
    (sk : W) : ID.prove1 p (impl p pw n B G S V hv) sk = PMF.pure ([],[]) := by
  change ((GlueP.wordMP _).run _ |>.map _ |>.map _) = _
  rw [GlueP.run_wordMP,PMF.pure_map,PMF.pure_map]
  change PMF.pure (((decodeTuple 2 (encodeTuple [[],[]])).getD 0 []),
    ((decodeTuple 2 (encodeTuple [[],[]])).getD 1 [])) = _
  rw [show 2 = ([[],[]] : List W).length from rfl,decodeTuple_encodeTuple]; rfl

private theorem preserve (atk : ID.Attack) (n : ℕ) (sign : W → PMF W) (decision : W → W → PMF W)
    (q : Fin 6 × W) (s : ID.GameState) (hs : Clean s) :
    ∀ x ∈ (handler atk n sign decision q s).support, Clean x.2 := by
  unfold handler prove finish
  repeat' split
  all_goals intro x hx
  all_goals first
    | obtain ⟨u,hu,rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
    | obtain rfl := (PMF.mem_support_pure_iff ..).1 hx
  all_goals first | exact hs | exact open_clean hs | exact close_clean hs _

private theorem step (p : ID.Params) (I : Impl ID.sig) (atk : ID.Attack) (noEav : atk.eavesdrop=false)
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

noncomputable def simulate (atk : ID.Attack) (n : ℕ) (sign : W → PMF W) (decision : W → W → PMF W)
    (A : Machine atk.channels.length) (input : W) :=
  A.runWith (fun q => handler atk n sign decision (atk.channels.get q.1,q.2)) input {}

theorem simulation (p : ID.Params) (pw : W) (n keys : ℕ) (G S V : Machine) (hv : V.Deterministic)
    (atk : ID.Attack) (he : atk.eavesdrop=false) (vk sk : W) (hk : sk.length≤keys) (hvlen : vk.length≤keys)
    (A : Machine atk.channels.length) (input : W) :
    let B := cap p pw n keys S.time
    let I := impl p pw n B G S V hv
    A.runWith (fun q => ID.oracle p I atk vk sk (atk.channels.get q.1,q.2)) input {} =
      simulate atk n (fun c => output S (encodeTuple [pw,sk,c]))
        (fun c z => if (encodeTuple [ID.paramsWord p,vk,c,z]).length≤B then output V (encodeTuple [pw,vk,c,z])
          else PMF.pure []) A input := by
  intro B I
  symm
  apply CSKit.runWith_congr_inv _ _ Clean _ _ _ (by simp [Clean])
  intro s hs q
  exact ⟨step p I atk he n vk sk _ _ (first ..) (fun t => fresh _ _ _ _ _ _ _ _ _ _)
    (fun c => (calls p pw n keys G S V hv sk c [] hk).1)
    (fun c z => (calls p pw n keys G S V hv vk c z hvlen).2)
    (atk.channels.get q.1,q.2) s hs,preserve _ _ _ _ _ _ hs⟩

end Foundations.SigChallengeIDSession
