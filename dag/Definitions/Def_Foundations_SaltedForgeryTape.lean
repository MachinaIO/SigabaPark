import Definitions.Def_Foundations_SaltedVerificationTape

/-! # Tape transformations for reductions from salted-signature forgeries

A forward request uses fresh private salt, computes its digest and keeps
the salt alongside the base signing request. The extraction stage reads
the attacker's nested candidate, recomputes the digest using the supplied
salt, and emits a candidate in the base signature game's wire format. -/
namespace Foundations.SaltedForgeryTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib CSM TDFExchange
open LinearSigma.Generic (stage stage_run charge cost_stage)
open SaltedSignatureTape (W payload)

def pack (b : ℕ) (mode keepSig : Bool) : Move (cap b) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (if keepSig then Move.read 5 0 (by decide) (by decide) (by decide) else Move.copy 5 4).seq <|
  (Move.copy 6 4).seq <|
  (if mode then (Move.write 7 6 (by decide)).seq <| (Move.write 7 3 (by decide)).seq (Move.write 1 7 (by decide))
   else Move.write 1 3 (by decide)).seq (Move.write 1 5 (by decide))

theorem packed (b : ℕ) (mode keepSig : Bool) (r h sig : W) (hr : r.length≤b) (hh : h.length≤b) (hs : sig.length≤b) :
    (router (pack b mode keepSig).block).run (encodeTuple (if keepSig then [h,r,sig] else [h,r])) =
      PMF.pure (encodeTuple [payload mode r h,if keepSig then sig else r]) := by
  rw [run_move]
  · cases keepSig <;> cases mode <;> simp [pack,payload,Move.seq,Move.read,Move.copy,Move.write,inputStore,
      encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc]
  · cases keepSig <;> simp [GGM.length_encodeTuple',cap] <;> omega
  · cases keepSig <;> cases mode <;> simp [pack,Move.seq,Move.read,Move.copy,Move.write,inputStore,
      encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega

noncomputable def request (mode : Bool) (b k : ℕ) (H : Machine) :=
  (HashBidSalt.commit b k H).andThenLin (router (pack b mode false).block)

theorem requestLaw (mode : Bool) (b k : ℕ) (H : Machine) (m : W)
    (hm : m.length≤b) (hk : k≤b) (ht : H.time≤b) :
    (request mode b k H).run m = (uniformWord k).bind fun r =>
      (H.run (encodeTuple [m,r])).map (fun h => encodeTuple [payload mode r h,r]) := by
  rw [request,Machine.run_andThenLin,HashBidSalt.law _ _ hk _ _ hm,PMF.bind_bind]
  apply Probability.PMF.bind_congr_on_support
  intro r hr
  rw [PMF.bind_map,← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro h hh
  exact packed b mode false r h [] ((BitString.length_of_mem_support_uniformList hr).le.trans hk)
    ((MLoop.length_le_time_of_mem_run _ _ _ hh).trans ht) (by simp)

def unpack (b : ℕ) : Move (cap b) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 4 (by decide) (by decide) (by decide)).seq <|
  (Move.read 6 4 (by decide) (by decide) (by decide)).seq <|
  (Move.copy 7 6).seq <|
  (Move.write 8 3 (by decide)).seq <| (Move.write 8 7 (by decide)).seq <|
  (Move.write 1 8 (by decide)).seq <| (Move.write 1 6 (by decide)).seq (Move.write 1 5 (by decide))

theorem unpacked (b : ℕ) (m sig r : W) (hm : m.length≤b) (hs : sig.length≤b) (hr : r.length≤b) :
    (router (unpack b).block).run (encodeTuple [m,encodeTuple [sig,r]]) =
      PMF.pure (encodeTuple [encodeTuple [m,r],r,sig]) := by
  rw [run_move]
  · simp [unpack,Move.seq,Move.read,Move.copy,Move.write,inputStore,
      encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc]
  · simp [GGM.length_encodeTuple',cap]; omega
  · simp [unpack,Move.seq,Move.read,Move.copy,Move.write,inputStore,
      encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap]; omega

noncomputable def extract (mode : Bool) (b : ℕ) (H : Machine) :=
  stage b (unpack b) H (router (pack b mode true).block)

theorem extractLaw (mode : Bool) (b : ℕ) (H : Machine) (m sig r : W)
    (hm : m.length≤b) (hs : sig.length≤b) (hr : r.length≤b) (ht : H.time≤b) :
    (extract mode b H).run (encodeTuple [m,encodeTuple [sig,r]]) =
      (H.run (encodeTuple [m,r])).map fun h => encodeTuple [payload mode r h,sig] := by
  unfold extract stage
  rw [Machine.run_andThenLin,unpacked b m sig r hm hs hr,PMF.pure_bind,Machine.run_andThenLin,
    encodeTuple_cons,Carry.run_onFirst _ _ _ (encodeTuple [r,sig]) (by simp [GGM.length_encodeTuple',cap,length_frame];omega),
    PMF.bind_map,← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro h hh
  exact packed b mode true r h sig hr ((MLoop.length_le_time_of_mem_run _ _ _ hh).trans ht) hs

theorem requestCost (mode : Bool) (b k : ℕ) (H : Machine) : (request mode b k H).cost ≤
    500000*(charge b (GGMHM.KM*(3*k+2)^2)*(500000*(routeK*(b+1)^4)*(Carry.onFirstFactor (cap b)*H.cost)))*
      (routeK*(b+1)^4) := by
  exact (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (HashBidSalt.cost ..)) (cost_router _ (by cases mode <;> exact of_decide_eq_true rfl)))

theorem extractCost (mode : Bool) (b : ℕ) (H : Machine) :
    (extract mode b H).cost ≤ charge b H.cost * (routeK*(b+1)^4) := by
  apply (cost_stage b _ _ _ _ (by exact of_decide_eq_true rfl) (le_refl H.cost)).trans
  exact Nat.mul_le_mul_left _ (cost_router _ (by cases mode <;> exact of_decide_eq_true rfl))

end Foundations.SaltedForgeryTape
