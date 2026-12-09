import Definitions.Def_Foundations_Yao_QueryGuardMachine
import Definitions.Def_Foundations_Impl_Yao_AuthHyb

/-! Appending a fixed third frame allows the obliviousness queue compiler to
handle the two-field authenticity request. The equivalence includes malformed
words: an accepted third field has fixed length, so its boundary is unique. -/
namespace Foundations.Yao.AuthRedQuery
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Garbling GGMHM Turing.MultiTapeTM

def dummy (p : Params) := List.replicate p.inputs false
def extend (p : Params) (q : List Bool) := q ++ frame (dummy p)

theorem frame3 (wf x y : List Bool) :
    encodeTuple [wf,x,y] = encodeTuple [wf,x] ++ frame y := by
  simp [encodeTuple_cons,encodeTuple_nil,List.append_assoc]

theorem canonical (p : Params) (q : List Bool) (f : Circuit) (x : List Bool) :
    authQuery p q = some (f,x) ↔ IsCircuit p f ∧ IsInput p x ∧ q = encodeTuple [encCircuit f,x] := by
  constructor
  · intro h
    have hv := authQuery_valid h
    refine ⟨hv.1,hv.2,?_⟩
    unfold authQuery at h
    split at h
    next wf x' he =>
      split at h
      next f' hf =>
        split at h
        next =>
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
          have he' := (decodeArgs_some he).2
          unfold decodeBy at hf
          split at hf
          next hex =>
            have hw : encCircuit f' = wf := Option.some.inj hf ▸ Classical.choose_spec hex
            simpa [hw] using he'.symm
          next => contradiction
        next => contradiction
      next => contradiction
    next => contradiction
  · rintro ⟨hf,hx,rfl⟩
    simp [authQuery,decodeArgs_encodeTuple' (n := 2) [_,_] rfl,decodeBy_apply,hf,hx]

theorem parse (p : Params) (q : List Bool) :
    OneShotParse.parse p false (extend p q) = authQuery p q := by
  have full (f : Circuit) (x : List Bool) (hf : IsCircuit p f) (hx : IsInput p x) :
      OneShotParse.parse p false (extend p (encodeTuple [encCircuit f,x])) = some (f,x) := by
    rw [extend,← frame3]
    simp [OneShotParse.parse,OneShotParse.args_eq,decodeArgs_encodeTuple' (n := 3) [_,_,_] rfl,
      OneShotParse.circuit_enc,(OneShotParse.shape_iff ..).mpr hf,dummy,show x.length = p.inputs from hx]
  cases ha : authQuery p q with
  | some fx =>
    obtain ⟨f,x⟩ := fx
    obtain ⟨hf,hx,rfl⟩ := (canonical ..).mp ha
    exact full f x hf hx
  | none =>
    cases hp : OneShotParse.parse p false (extend p q) with
    | none => rfl
    | some fx =>
      obtain ⟨f,x,y,hf,hx,hy,he⟩ := (QueryGuardMachine.parse_iff p false (extend p q)).mp
        (by simp [hp])
      rw [extend,frame3] at he
      have hq := List.append_inj_left' he (by simp [Turing.MultiTapeTM.length_frame,dummy,show y.length = p.inputs from hy])
      have hc := (canonical p q f x).mpr ⟨hf,hx,hq⟩
      simp [ha] at hc

def program (p : Params) : Prog 42 := .prim (.copy 41 0) ⨾ NumberKit.emitW 41 (frame (dummy p))
noncomputable def machine (p : Params) (T : ℕ) := pM (program p) T

theorem run_machine (p : Params) (T : ℕ) (q : List Bool) (hq : q.length ≤ T) :
    (machine p T).run q = PMF.pure (extend p q) := by
  have hc := NumberKit.coinFree_emitW (41 : Fin 42) (frame (dummy p))
  rw [machine,run_pM _ (show (program p).LoopFree from ⟨trivial,DHM.lf_emitW ..⟩)
    (show (program p).CoinFree from SchnorrM.SchnorrImpl.cf_seq rfl hc) _ _ hq]
  simp [program,run_seq,run_prim,NumberKit.run_emitW,Prim.apply,inputStore,extend]

theorem cost_machine (p : Params) (T : ℕ) :
    (machine p T).cost ≤ KM*(T+(2*p.inputs+3)+1)^2 := by
  apply (cost_pM_le _ (show (program p).LoopFree from ⟨trivial,DHM.lf_emitW ..⟩) T).trans
  simp [program,pcount,DHM.pcount_emitW,Turing.MultiTapeTM.length_frame,dummy]
  ring_nf; exact le_rfl

end Foundations.Yao.AuthRedQuery
