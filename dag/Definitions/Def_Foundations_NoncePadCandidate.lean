import Definitions.Def_Foundations_NonceRouteGrammar
import Definitions.Def_Foundations_NoncePadTerminal

/-! # Terminal nonce-MAC grammar and strong-forgery replay filter on tapes -/
namespace Foundations.NoncePadCandidate
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open NonceWordFilter (W Signed)
open NoncePadTerminal (packet member)
open RejectionAdmission
def history (s : Signed) := encodeTuple (s.map packet)
def shapes (p : NonceMAC.Params) (T : ℕ) :=
  (p.msgLens.sort (·≤·)).flatMap fun m => (List.range (T+1)).map (fun t => [m,t,p.nonceLen])
def wipe : Prog 6 := .prim (.clear 3) ⨾ .prim (.clear 4)
def program (p : NonceMAC.Params) (T N B : ℕ) : Prog 6 :=
  NonceRouteGrammar.scan (shapes p T) ⨾ .ifBit 4 (wipe ⨾ RejectionTape.program B N) wipe

theorem admitted (p : NonceMAC.Params) (T : ℕ) (w : W) (hw : w.length ≤ T) :
    ((shapes p T).any fun ns => acceptsPattern (NonceRouteGrammar.pattern ns) w)=true ↔
    ∃ m t v : W, NonceMAC.IsMsg p m ∧ NonceMAC.IsNonce p v ∧ w=encodeTuple [m,t,v] := by
  simp only [shapes,List.any_eq_true,List.mem_flatMap,List.mem_map,Finset.mem_sort,List.mem_range,
    NonceRouteGrammar.match_frames]
  constructor
  · rintro ⟨_,⟨m,hm,t,_,rfl⟩,xs,l,rfl⟩
    rcases xs with _|⟨a,_|⟨b,_|⟨v,_|⟨c,cs⟩⟩⟩⟩ <;> simp at l
    exact ⟨a,b,v,by change a.length ∈ p.msgLens;rw [l.1];exact hm,l.2.2,rfl⟩
  · rintro ⟨m,t,v,hm,hv,rfl⟩
    refine ⟨_,⟨m.length,hm,t.length,?_,rfl⟩,[m,t,v],by simp [NonceMAC.IsNonce] at hv; simp [hv],rfl⟩
    simp [GGM.length_encodeTuple'] at hw
    omega

noncomputable def fresh (p : NonceMAC.Params) (q : W) (s : Signed) : Bool :=
  match decodeArgs 3 q with
  | some [m,t,v] => decide (NonceMAC.IsMsg p m ∧ NonceMAC.IsNonce p v ∧ (m,t,v) ∉ s)
  | _ => false

theorem law (p : NonceMAC.Params) (T N B : ℕ) (q : W) (s : Signed) (hq : q.length ≤ T) (hs : s.length ≤ N)
    (hb : ∀ z ∈ s,(packet z).length < B) :
    (program p T N B).run (Inline.layout (m:=3) q [] (history s)) =
      Inline.layout q (if fresh p q s then encBit false else []) (history s) := by
  let x := Inline.layout (m:=3) q [] (history s)
  let P := NonceRouteGrammar.scan (shapes p T)
  let y := P.run x
  have z : wipe.run y=x := by
    funext i
    by_cases h : i=3
    · subst i;simp [wipe,run_prim,Prim.apply,x,Inline.layout]
    by_cases j : i=4
    · subst i;simp [wipe,run_prim,Prim.apply,x,Inline.layout]
    simp only [wipe,run_seq,run_prim,Prim.apply,Function.update_of_ne h,Function.update_of_ne j]
    exact run_eq_of_preserves P (NonceRouteGrammar.scan_cf _) (NonceRouteGrammar.scan_pres _ _ h j) x
  have flag := NonceRouteGrammar.scan_run (shapes p T) x
  change y 4=(if _ then [true] else []) at flag
  have x0 : x 0=q := rfl
  rw [x0] at flag
  change (if hd (y 4) then (wipe ⨾ RejectionTape.program B N).run y else wipe.run y)=_
  by_cases ok : ∃ m t v : W, NonceMAC.IsMsg p m ∧ NonceMAC.IsNonce p v ∧ q=encodeTuple [m,t,v]
  · obtain ⟨m,t,v,hm,hv,rfl⟩ := ok
    rw [if_pos ((admitted p T _ hq).2 ⟨m,t,v,hm,hv,rfl⟩)] at flag
    rw [flag,if_pos (show hd [true]=true from rfl),run_seq,z]
    change (RejectionTape.program B N).run (Inline.layout _ [] (encodeTuple (s.map packet)))=_
    rw [RejectionTape.law B N (s.map packet) (encodeTuple [m,t,v]) (by simpa using hs) (by
      intro w hw;obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw;exact hb _ ha)]
    have dec : decodeArgs 3 (encodeTuple [m,t,v])=some [m,t,v] := CPACipher.decodeArgs_encodeTuple [m,t,v]
    by_cases hit : (m,t,v) ∈ s <;> simp [fresh,dec,RejectionRouter.rejectWord,show encodeTuple [m,t,v] ∈ s.map packet ↔ (m,t,v)∈s from member (m,t,v) s,hm,hv,hit,encBit,history]
  · have no := mt (admitted p T q hq).1 ok
    rw [if_neg no] at flag
    have fr : fresh p q s=false := by
      unfold fresh
      cases eq : decodeArgs 3 q with
      | none => rfl
      | some xs =>
        rcases xs with _|⟨m,_|⟨t,_|⟨v,_|⟨z,zs⟩⟩⟩⟩ <;> try rfl
        have h : ¬(NonceMAC.IsMsg p m ∧ NonceMAC.IsNonce p v) := fun h =>
          ok ⟨m,t,v,h.1,h.2,(EtM.decodeArgs_some eq).2.symm⟩
        by_cases valid : NonceMAC.IsMsg p m <;> simp_all
    simp [flag,hd,z,x,fr]

theorem flags (p : NonceMAC.Params) (T N B : ℕ) :
    (program p T N B).LoopFree ∧ (program p T N B).CoinFree := by
  refine ⟨⟨NonceRouteGrammar.scan_lf _,⟨⟨trivial,trivial⟩,RejectionTape.loopFree ..⟩,trivial,trivial⟩,?_⟩
  have a := NonceRouteGrammar.scan_cf (shapes p T)
  have b := RejectionTape.coinFree B N
  simpa [program,wipe,CoinFree,coinFreeB] using And.intro a b

end Foundations.NoncePadCandidate
