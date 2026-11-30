import Definitions.Def_Foundations_NonceRouteWorkspace
import Definitions.Def_Foundations_NonceRouteExchange

namespace Foundations.NonceRouteHandler
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing CSM NonceRouteWorkspace NonceSealTape
abbrev Wd := List Bool

/-- Bound the saved log, external reply, signing key, signing input and tag. -/
def scale (p : AEAD.Params) (T R : ℕ) (M : NonceMAC.Params) (J : Impl NonceMAC.sig) (km : Wd) :=
  NonceRoutePrivacy.span p T + R + (NonceMAC.paramsWord M).length + km.length +
    (J.machine NonceMAC.Alg.sign).time + 1

noncomputable def handler (p : AEAD.Params) (T R : ℕ) (M : NonceMAC.Params) (J : Impl NonceMAC.sig) (km : Wd) :=
  let n := scale p T R M J km
  let C := carrier n
  let P := NonceRoutePrivacy.pre p T
  let S := NonceRouteSign.machine n M J km
  ExchangeRoutine.routine C (ops:=1) 0 (padded P S) P S (pad_left ..) (pad_right ..) T R
    (4*nn C+4+P.cost+S.cost) false

noncomputable def outcome (M : NonceMAC.Params) (J : Impl NonceMAC.sig) (km a flag d iv log : Wd) :=
  (NonceMAC.sign M J km (encodeTuple [a,d]) iv).map fun t =>
    (if hd flag then encodeTuple [a,t] else [],log)

theorem transaction {σ : Type} (O : Fin 1 × Wd → StateT σ PMF Wd)
    (p : AEAD.Params) (T R : ℕ) (M : NonceMAC.Params) (J : Impl NonceMAC.sig) (km : Wd)
    (q : Wd) (used : List Wd) (req flag d iv log : Wd)
    (hq : q.length ≤ T) (ht : used.length ≤ T) (hu : ∀ w ∈ used,w.length=p.nonceLen)
    (hp : NonceRoutePlan.plan p T used q = (req,encodeTuple [flag,d,iv,log]))
    (hr : req.length ≤ 8*(scale p T R M J km+1))
    (hf : flag.length ≤ scale p T R M J km) (hd : d.length ≤ scale p T R M J km)
    (hi : iv.length ≤ scale p T R M J km) (hl : log.length ≤ scale p T R M J km) :
    Relay.FwdRuns O (handler p T R M J km) (Inline.layout q [] (encodeTuple used))
      (fun u => (O (0,req) u).bind fun (a,v) =>
        (outcome M J km (a.take R) flag d iv log).map fun z => (Inline.layout q z.1 z.2,v)) := by
  let n := scale p T R M J km
  let C := carrier n
  let P := NonceRoutePrivacy.pre p T
  let S := NonceRouteSign.machine n M J km
  let B := 4*nn C+4+P.cost+S.cost
  have hn : 4096*n ≤ nn C := by rw [show nn C = _ from width_eq n]; omega
  have hpos : 1 ≤ n := by dsimp [n,scale]; omega
  have ha : R ≤ n := by dsimp [n,scale]; omega
  have hT : T+1 ≤ n := by dsimp [n,scale,NonceRoutePrivacy.span]; omega
  have hm : (NonceMAC.paramsWord M).length ≤ n := by dsimp [n,scale]; omega
  have hk : km.length ≤ n := by dsimp [n,scale]; omega
  have hj : (J.machine NonceMAC.Alg.sign).time ≤ n := by dsimp [n,scale]; omega
  have hst : (encodeTuple used).length ≤ n := by
    have h := (NonceRouteMachine.storage _ _ hu).le.trans (Nat.mul_le_mul_right _ ht)
    dsimp [n,scale,NonceRoutePrivacy.span,NonceRouteMachine.capacity] at *; omega
  change req.length ≤ 8*(n+1) at hr
  change flag.length ≤ n at hf
  change d.length ≤ n at hd
  change iv.length ≤ n at hi
  change log.length ≤ n at hl
  have hq' : q.take (T+1) = q := List.take_of_length_le (by omega)
  have hlim : CommitQuery.limit C R = R := Nat.min_eq_left (by omega)
  apply NonceRouteExchange.step (out:=fun a => outcome M J km (a.take R) flag d iv log) C O 0 (padded P S) P S (pad_left ..) (pad_right ..)
    T R B q (encodeTuple used) req (encodeTuple [flag,d,iv,log]) (by omega) (by omega)
    (by dsimp [B]; omega) (by have := Machine.time_le_cost P; dsimp [B]; omega)
    (by have := Machine.time_le_cost S; dsimp [B]; omega)
  · simp only [LocalRoutine.input,B,hq',Bool.false_eq_true,ite_false,encodeTuple_cons,encodeTuple_nil,
      List.length_append,length_frame,List.length_nil]; omega
  · simpa [LocalRoutine.input,hq',hp,P] using NonceRoutePlan.run p T used q hq ht hu
  · omega
  · simp [GGM.length_encodeTuple']; omega
  · intro a
    have h := NonceRouteSign.law n M J km (a.take R) flag d iv log
      ((List.length_take_le ..).trans ha) hf hd hi hl hm hk hj
    simpa only [S,hlim,← encodeTuple_cons,outcome,PMF.map_comp,Function.comp_def] using h
  · intro a z hz
    rw [outcome,PMF.support_map] at hz
    obtain ⟨t,ht',rfl⟩ := hz
    have htag := (ElGamalR.length_out1_le J NonceMAC.Alg.sign _ _ t ht').trans hj
    have hlen := (List.length_take_le R a).trans ha
    constructor
    · split <;> simp [GGM.length_encodeTuple'] <;> omega
    · change log.length < nn C; omega

end Foundations.NonceRouteHandler
