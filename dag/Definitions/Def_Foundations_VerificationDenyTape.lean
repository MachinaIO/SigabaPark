import Definitions.Def_Foundations_NonceRouteGrammar
import Definitions.Def_Foundations_VerificationSelector

/-! # Native verification replay on arbitrary serialized requests and an authenticated signing history -/
namespace Foundations.VerificationDenyTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open VerificationReplay (W Signed)
open RejectionAdmission
def pair (z : W × W) := encodeTuple [z.1,z.2]
def history (s : Signed) := encodeTuple (s.map pair)
def shapes (p : MAC.Params) (T : ℕ) :=
  (p.msgLens.sort (·≤·)).flatMap fun m => (List.range (T+1)).map (fun t => [m,t])
def wipe : Prog 6 := .prim (.clear 3) ⨾ .prim (.clear 4)
def program (p : MAC.Params) (T N B : ℕ) : Prog 6 :=
  NonceRouteGrammar.scan (shapes p T) ⨾ .ifBit 4 (wipe ⨾ RejectionTape.program B N) wipe

theorem admitted (p : MAC.Params) (T : ℕ) (w : W) (hw : w.length ≤ T) :
    ((shapes p T).any fun ns => acceptsPattern (NonceRouteGrammar.pattern ns) w)=true ↔
    ∃ m t : W, MAC.IsMsg p m ∧ w=encodeTuple [m,t] := by
  simp only [shapes,List.any_eq_true,List.mem_flatMap,List.mem_map,Finset.mem_sort,List.mem_range,
    NonceRouteGrammar.match_frames]
  constructor
  · rintro ⟨_,⟨m,hm,t,_,rfl⟩,xs,l,rfl⟩
    rcases xs with _|⟨a,_|⟨b,_|⟨c,cs⟩⟩⟩ <;> simp_all [MAC.IsMsg,HasLen]
    exact ⟨a,l.1 ▸ hm,b,rfl⟩
  · rintro ⟨m,t,hm,rfl⟩
    exact ⟨_,⟨m.length,hm,t.length,by rw [PRFMAC.length_two] at hw;omega,rfl⟩,[m,t],rfl,rfl⟩

theorem mem (s : Signed) (m t : W) : encodeTuple [m,t] ∈ s.map pair ↔ (m,t) ∈ s := by
  constructor
  · intro h
    obtain ⟨⟨u,v⟩,h,e⟩ := List.mem_map.mp h
    have eq := encodeTuple_injective e
    change [u,v]=[m,t] at eq
    simp only [List.cons.injEq,true_and,and_true] at eq
    simpa [eq.1,eq.2] using h
  · intro h;exact List.mem_map.mpr ⟨(m,t),h,rfl⟩

theorem law (p : MAC.Params) (T N B : ℕ) (q : W) (s : Signed) (hq : q.length ≤ T) (hs : s.length ≤ N)
    (hb : ∀ z ∈ s,(pair z).length < B) :
    (program p T N B).run (Inline.layout (m:=3) q [] (history s)) =
      Inline.layout q (if VerificationSelector.fresh p q s then encBit false else []) (history s) := by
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
  by_cases ok : ∃ m t : W, MAC.IsMsg p m ∧ q=encodeTuple [m,t]
  · obtain ⟨m,t,hm,rfl⟩ := ok
    rw [if_pos ((admitted p T _ hq).2 ⟨m,t,hm,rfl⟩)] at flag
    rw [flag,if_pos (show hd [true]=true from rfl),run_seq,z]
    change (RejectionTape.program B N).run (Inline.layout _ [] (encodeTuple (s.map pair)))=_
    rw [RejectionTape.law B N (s.map pair) (encodeTuple [m,t]) (by simpa using hs) (by
      intro w hw;obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw;exact hb _ ha)]
    have dec : decodeArgs 2 (encodeTuple [m,t])=some [m,t] := CPACipher.decodeArgs_encodeTuple [m,t]
    by_cases hit : (m,t) ∈ s <;> simp [VerificationSelector.fresh,dec,RejectionRouter.rejectWord,mem,hm,hit,encBit,history]
  · have no := mt (admitted p T q hq).1 ok
    rw [if_neg no] at flag
    have fr : VerificationSelector.fresh p q s=false := by
      unfold VerificationSelector.fresh
      cases eq : decodeArgs 2 q with
      | none => rfl
      | some xs =>
        rcases xs with _|⟨m,_|⟨t,_|⟨z,zs⟩⟩⟩ <;> try rfl
        have h : ¬MAC.IsMsg p m := fun h => ok ⟨m,t,h,(EtM.decodeArgs_some eq).2.symm⟩
        simp [h]
    simp [flag,hd,z,x,fr]

theorem flags (p : MAC.Params) (T N B : ℕ) :
    (program p T N B).LoopFree ∧ (program p T N B).CoinFree := by
  refine ⟨⟨NonceRouteGrammar.scan_lf _,⟨⟨trivial,trivial⟩,RejectionTape.loopFree ..⟩,trivial,trivial⟩,?_⟩
  have a := NonceRouteGrammar.scan_cf (shapes p T)
  have b := RejectionTape.coinFree B N
  simpa [program,wipe,CoinFree,coinFreeB] using And.intro a b

end Foundations.VerificationDenyTape
