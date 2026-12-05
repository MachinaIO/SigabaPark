import Definitions.Def_Foundations_NonceIntegrityRequest
import Definitions.Def_Foundations_NonceRouteExchange
import Definitions.Def_Foundations_NonceRouteWorkspace

namespace Foundations.NonceIntegrityHandler
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing CSM NonceRouteWorkspace NonceSealTape
abbrev Wd := List Bool

def scale (p : AEAD.Params) (T R : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig) (ke : Wd) :=
  NonceIntegrityRequest.scale p T E I ke + R + 1
noncomputable def handler (p : AEAD.Params) (T R : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig) (ke : Wd) :=
  let n := scale p T R E I ke
  let C := carrier n
  let P := NonceIntegrityRequest.machine p T E I ke
  let S := NonceRouteReply.machine n
  ExchangeRoutine.routine C (ops:=1) 0 (padded P S) P S (pad_left ..) (pad_right ..) T R
    (4*nn C+4+P.cost+S.cost) false

theorem transaction {σ : Type} (O : Fin 1 × Wd → StateT σ PMF Wd)
    (p : AEAD.Params) (T R : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig) (ke : Wd)
    (q st req flag c log : Wd) (hq : q.length ≤ T) (hs : st.length ≤ scale p T R E I ke)
    (hp : (NonceIntegrityRequest.machine p T E I ke).run (encodeTuple [st,q]) = PMF.pure (encodeTuple [req,encodeTuple [flag,c,log]]))
    (hr : req.length ≤ 16*(scale p T R E I ke+1)) (hf : flag.length ≤ scale p T R E I ke)
    (hc : c.length ≤ scale p T R E I ke) (hl : log.length ≤ scale p T R E I ke) :
    Relay.FwdRuns O (handler p T R E I ke) (Inline.layout q [] st)
      (fun u => (O (0,req) u).map fun (a,v) =>
        (Inline.layout q (if hd flag then encodeTuple [c,a.take R] else []) log,v)) := by
  let n := scale p T R E I ke
  let C := carrier n
  let P := NonceIntegrityRequest.machine p T E I ke
  let S := NonceRouteReply.machine n
  let B := 4*nn C+4+P.cost+S.cost
  have hn : 4096*n ≤ nn C := by rw [show nn C = _ from width_eq n]; omega
  have hpos : 1 ≤ n := by dsimp [n,scale]; omega
  have ha : R ≤ n := by dsimp [n,scale]; omega
  have hT : T+1 ≤ n := by dsimp [n,scale,NonceIntegrityRequest.scale,NonceRoutePrivacy.span]; omega
  change req.length ≤ 16*(n+1) at hr
  change st.length ≤ n at hs
  change flag.length ≤ n at hf
  change c.length ≤ n at hc
  change log.length ≤ n at hl
  have cut : q.take (T+1)=q := List.take_of_length_le (by omega)
  have lim : CommitQuery.limit C R=R := Nat.min_eq_left (by omega)
  let out (a : Wd) := (if hd flag then encodeTuple [c,a.take R] else [],log)
  have h := NonceRouteExchange.step C O 0 (padded P S) P S (pad_left ..) (pad_right ..)
    T R B q st req (encodeTuple [flag,c,log]) (by omega) (by omega)
    (by dsimp [B]; omega) (by have := Machine.time_le_cost P; dsimp [B]; omega)
    (by have := Machine.time_le_cost S; dsimp [B]; omega)
    (by simp [LocalRoutine.input,cut,GGM.length_encodeTuple',B]; omega)
    (by simpa [LocalRoutine.input,cut,P] using hp) (by omega) (by simp [GGM.length_encodeTuple']; omega)
    (fun a => PMF.pure (out a)) (by
      intro a
      simpa only [out,lim,← encodeTuple_cons,PMF.pure_map] using
        NonceRouteReply.law n (a.take R) flag c log ((List.length_take_le ..).trans ha) hf hc hl) (by
      intro a z hz
      obtain rfl : z=out a := by simpa using hz
      have ha' := (List.length_take_le R a).trans ha
      constructor
      · dsimp only [out]; split <;> simp [GGM.length_encodeTuple'] <;> omega
      · change log.length < nn C; omega)
  convert h using 1 <;> try rfl
  funext u
  rw [← PMF.bind_pure_comp]
  apply congrArg (PMF.bind _)
  funext z
  cases z
  simp [out]

end Foundations.NonceIntegrityHandler
