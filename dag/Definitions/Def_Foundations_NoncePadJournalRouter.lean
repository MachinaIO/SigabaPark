import Definitions.Def_Foundations_NoncePadJournalJob
import Definitions.Def_Foundations_NoncePadCandidate

/-! Parse arbitrary raw machine requests, reject malformed encodings and create
the nonce or pair membership job for the native journal gate. -/
namespace Foundations.NoncePadJournalRouter
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM ElGamalM
open NoncePadJournalJob
def shapes (p : NonceMAC.Params) (T : ℕ) (sign : Bool) :=
  if sign then (p.msgLens.sort (·≤·)).map fun m => [m,p.nonceLen] else NoncePadCandidate.shapes p T
def raw (sign : Bool) (m t v : W) := encodeTuple (if sign then [m,v] else [m,t,v])
def valid (p : NonceMAC.Params) (sign : Bool) (q : W) (m t v : W) :=
  NonceMAC.IsMsg p m ∧ NonceMAC.IsNonce p v ∧ (sign=true → t=[]) ∧ q=raw sign m t v
noncomputable def route (p : NonceMAC.Params) (sign : Bool) (q : W) : Job :=
  if sign then match decodeArgs 2 q with
    | some [m,v] => if NonceMAC.IsMsg p m ∧ NonceMAC.IsNonce p v then job true m [] v else denied
    | _ => denied
  else match decodeArgs 3 q with
    | some [m,t,v] => if NonceMAC.IsMsg p m ∧ NonceMAC.IsNonce p v then job false m t v else denied
    | _ => denied
theorem grammar (p : NonceMAC.Params) (T : ℕ) (sign : Bool) (q : W) (hq : q.length≤T) :
    ((shapes p T sign).any fun ns => RejectionAdmission.acceptsPattern (NonceRouteGrammar.pattern ns) q)=true ↔
      ∃ m t v,valid p sign q m t v := by
  cases sign
  · simpa [shapes,valid,raw] using NoncePadCandidate.admitted p T q hq
  · simp only [shapes,ite_true,List.any_eq_true,List.mem_map,Finset.mem_sort,NonceRouteGrammar.match_frames]
    constructor
    · rintro ⟨_,⟨l,hl,rfl⟩,xs,sz,rfl⟩
      rcases xs with _|⟨m,_|⟨v,_|⟨z,zs⟩⟩⟩ <;> simp at sz
      exact ⟨m,[],v,by change m.length∈p.msgLens;rw [sz.1];exact hl,sz.2,fun _ => rfl,rfl⟩
    · rintro ⟨m,t,v,hm,hv,_,rfl⟩
      exact ⟨_,⟨m.length,hm,rfl⟩,[m,v],by simp [show v.length=p.nonceLen from hv],rfl⟩
theorem valid_route (p : NonceMAC.Params) (b : Bool) (q m t v : W) (ok : valid p b q m t v) :
    route p b q=job b m t v := by
  obtain ⟨hm,hv,empty,rfl⟩ := ok
  cases b
  · simp [route,raw,show decodeArgs 3 (encodeTuple [m,t,v])=some [m,t,v] from CPACipher.decodeArgs_encodeTuple [m,t,v],hm,hv]
  · have et := empty rfl;subst t;simp [route,raw,show decodeArgs 2 (encodeTuple [m,v])=some [m,v] from CPACipher.decodeArgs_encodeTuple [m,v],hm,hv]
theorem invalid_route (p : NonceMAC.Params) (b : Bool) (q : W) (no : ¬∃ m t v,valid p b q m t v) :
    route p b q=denied := by
  cases b
  · cases e : decodeArgs 3 q with
    | none => simp [route,e]
    | some xs =>
      rcases xs with _|⟨m,_|⟨t,_|⟨v,_|⟨x,xs⟩⟩⟩⟩ <;> simp [route,e]
      rintro hm hv;exfalso;exact no ⟨m,t,v,hm,hv,by simp,(EtM.decodeArgs_some e).2.symm⟩
  · cases e : decodeArgs 2 q with
    | none => simp [route,e]
    | some xs =>
      rcases xs with _|⟨m,_|⟨v,_|⟨x,xs⟩⟩⟩ <;> simp [route,e]
      rintro hm hv;exfalso;exact no ⟨m,[],v,hm,hv,fun _ => rfl,(EtM.decodeArgs_some e).2.symm⟩

def emb : Fin 6 → Fin 42 := ![0,31,32,33,34,35]
def regs (b : Bool) : List (Fin 42) := if b then [1,3] else [1,2,3]
def build (p : NonceMAC.Params) (T : ℕ) (b : Bool) : Prog 42 :=
  (NonceRouteGrammar.scan (shapes p T b)).map emb ⨾ .ifBit 34
    (rdL 0 39 (T+1) (regs b) ⨾ fields b T) (putW 41 denied.wire)
noncomputable def machine (p : NonceMAC.Params) (T : ℕ) (b : Bool) := boundedM (build p T b) T
private theorem mapping (P : Prog 6) : (P.map emb).LoopFree ↔ P.LoopFree := by induction P <;> simp_all [Prog.map,LoopFree]
theorem flags (p : NonceMAC.Params) (T : ℕ) (b : Bool) : (build p T b).LoopFree ∧ (build p T b).CoinFree := by
  let P := NonceRouteGrammar.scan (shapes p T b)
  have c := coinFree_mapP emb (NonceRouteGrammar.scan_cf (shapes p T b))
  have d := EtMR.cf_seq2 (cf_rdL (0:Fin 42) 39 (T+1) (regs b)) (fields_flags b T).2
  have e := coinFree_putW (41:Fin 42) denied.wire
  refine ⟨⟨(mapping _).2 (NonceRouteGrammar.scan_lf _),⟨lf_rdL ..,(fields_flags ..).1⟩,loopFree_putW ..⟩,?_⟩
  simpa only [build,CoinFree,coinFreeB,Bool.and_eq_true] using And.intro c (And.intro d e)

theorem law (p : NonceMAC.Params) (T : ℕ) (b : Bool) (q : W) (hq : q.length≤T) :
    (machine p T b).run q=PMF.pure (route p b q).wire := by
  rw [machine,run_boundedM _ (flags ..).1 (flags ..).2,List.take_of_length_le (by omega)]
  apply congrArg PMF.pure
  let P := NonceRouteGrammar.scan (shapes p T b)
  let st := (P.map emb).run (inputStore 0 q)
  have inj : Function.Injective emb := by decide
  have keep (i : Fin 42) (h : i≠33) (j : i≠34) : st i=inputStore 0 q i := by
    unfold st;rw [run_map inj]
    by_cases hi : ∃ k,emb k=i
    · obtain ⟨k,rfl⟩ := hi
      rw [inj.extend_apply]
      exact run_eq_of_preserves _ (NonceRouteGrammar.scan_cf _) (NonceRouteGrammar.scan_pres _ k
        (by rintro rfl;exact h rfl) (by rintro rfl;exact j rfl)) _
    · rw [Function.extend_apply' _ _ _ hi]
  have flag : st 34=if (shapes p T b).any (fun ns => RejectionAdmission.acceptsPattern (NonceRouteGrammar.pattern ns) q)
      then [true] else [] := by
    change (P.map emb).run _ (emb 4)=_
    rw [run_map inj,inj.extend_apply,NonceRouteGrammar.scan_run];rfl
  change (if hd (st 34) then (rdL 0 39 (T+1) (regs b) ⨾ fields b T).run st else (putW 41 denied.wire).run st) 41=_
  by_cases ok : ∃ m t v,valid p b q m t v
  · rw [if_pos ((grammar p T b q hq).2 ok)] at flag
    rw [flag,if_pos (by rfl),run_seq]
    obtain ⟨m,t,v,good⟩ := ok
    rw [valid_route _ _ _ _ _ _ good]
    obtain ⟨hm,hv,empty,eq⟩ := good
    have cast : (raw b m t v).length≤T := eq ▸ hq
    cases b
    · simp [raw,GGM.length_encodeTuple'] at cast
      rw [run_rdL (x:=0) (d:=39) (by decide) _ (regs false) [m,t,v] [] st rfl (by decide) (by decide)
        (by intro z hz;simp at hz;rcases hz with rfl|rfl|rfl <;> omega) (by rw [keep 0 (by decide) (by decide)];simpa [raw,inputStore] using eq)
        (by rw [keep 39 (by decide) (by decide)];rfl)]
      apply fields_run <;> first | omega | simp [regs,updApp,keep 1 (by decide) (by decide),keep 2 (by decide) (by decide),keep 3 (by decide) (by decide),keep 6 (by decide) (by decide),keep 9 (by decide) (by decide),keep 10 (by decide) (by decide),keep 41 (by decide) (by decide),inputStore]
    · have et := empty rfl;subst t
      simp [raw,GGM.length_encodeTuple'] at cast
      rw [run_rdL (x:=0) (d:=39) (by decide) _ (regs true) [m,v] [] st rfl (by decide) (by decide)
        (by intro z hz;simp at hz;rcases hz with rfl|rfl <;> omega) (by rw [keep 0 (by decide) (by decide)];simpa [raw,inputStore] using eq)
        (by rw [keep 39 (by decide) (by decide)];rfl)]
      apply fields_run <;> first | omega | simp [regs,updApp,keep 1 (by decide) (by decide),keep 2 (by decide) (by decide),keep 3 (by decide) (by decide),keep 6 (by decide) (by decide),keep 9 (by decide) (by decide),keep 10 (by decide) (by decide),keep 41 (by decide) (by decide),inputStore]
  · rw [if_neg (mt (grammar p T b q hq).1 ok)] at flag
    simp [flag,hd,run_putW,invalid_route p b q ok]
end Foundations.NoncePadJournalRouter
