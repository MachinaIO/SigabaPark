import Definitions.Def_Foundations_CramerShoup_RedPublic

/-! # Tape layouts for the public challenge prefix and symmetric KDF input

The challenge hash is called on the two group coordinates. The cached public
and private data are retained across hashing and group arithmetic. The final
routing step extracts the shared group element for the KDF and the public tag.
-/
namespace Foundations.CSM
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
variable (C : CramerShoup.Comp)

def redContext (r : CramerShoup.Rest) (v w : List Bool) := st C r ++ encodeTuple [v,w]
def redArgs (r : CramerShoup.Rest) (v w pk : List Bool) :=
  [v,w,ex C r.σ,ex C r.τ,ex C r.σ₁,ex C r.τ₁,ex C r.σ₂,ex C r.τ₂,pk,redContext C r v w]
def redHashArg (r : CramerShoup.Rest) (v w : List Bool) := encodeTuple [pwH C,r.s,encodeTuple [v,w]]

def challengeHashFields : Move (Nb C) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.copy 14 4).seq <|
  (Move.read 5 4 (by decide) (by decide) (by decide)).seq <|
  (Move.read 6 4 (by decide) (by decide) (by decide)).seq <|
  (Move.read 7 4 (by decide) (by decide) (by decide)).seq <|
  (Move.read 8 4 (by decide) (by decide) (by decide)).seq <|
  (Move.read 9 4 (by decide) (by decide) (by decide)).seq <|
  (Move.read 10 4 (by decide) (by decide) (by decide)).seq <|
  (Move.read 11 4 (by decide) (by decide) (by decide)).seq <|
  (Move.read 12 4 (by decide) (by decide) (by decide)).seq <|
  (Move.read 13 4 (by decide) (by decide) (by decide)).seq <|
  (Move.copy 15 12).seq <|
  (Move.copy 16 13).seq <|
  (Move.write 17 15 (by decide)).seq <|
  (Move.write 17 16 (by decide)).seq <|
  (Move.literal 18 (pwH C)).seq <|
  (Move.write 19 18 (by decide)).seq <|
  (Move.write 19 5 (by decide)).seq <|
  (Move.write 19 17 (by decide)).seq <|
  (Move.write 1 19 (by decide)).seq <|
  (Move.write 1 12 (by decide)).seq <|
  (Move.write 1 13 (by decide)).seq <|
  (Move.write 1 6 (by decide)).seq <|
  (Move.write 1 7 (by decide)).seq <|
  (Move.write 1 8 (by decide)).seq <|
  (Move.write 1 9 (by decide)).seq <|
  (Move.write 1 10 (by decide)).seq <|
  (Move.write 1 11 (by decide)).seq <|
  (Move.write 1 3 (by decide)).seq <|
  (Move.write 1 14 (by decide))

theorem bounded_challengeHashFields : Bounded (fun C _ => (challengeHashFields C).machine C) := by
  apply bounded_route; intro C
  simp only [challengeHashFields,Move.seq,Move.read,Move.write,Move.copy,Move.literal,Route.seq,
    Route.read,Route.write,Route.copy,Route.literal]; decide

theorem run_challengeHashFields (r : CramerShoup.Rest) (v w pk : List Bool)
    (hs : r.s.length = C.pH.keyLen) (hv : v.length = C.P.width) (hw : w.length = C.P.width)
    (hp : pk.length ≤ 16*Sz C) :
    ((challengeHashFields C).machine C).run (encodeTuple [pk,redContext C r v w]) =
      PMF.pure (encodeTuple (redHashArg C r v w :: redArgs C r v w pk)) := by
  have h : C.pH.keyLen+C.P.width+(pwH C).length+1 ≤ Sz C := by unfold Sz; omega
  rw [Move.run_machine]
  · simp [challengeHashFields,Move.seq,Move.read,Move.write,Move.copy,Move.literal,inputStore,
      redHashArg,redContext,redArgs,st,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc]
  · simp [redContext,st,encodeTuple_cons,encodeTuple_nil,ex,length_toBits,hs,hv,hw,nn,Nb,W,DHM.DHImpl.W]; omega
  · simp [challengeHashFields,Move.seq,Move.read,Move.write,Move.copy,Move.literal,inputStore,
      redContext,st,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,
      ex,length_toBits,hs,hv,hw,Nb,W,DHM.DHImpl.W] <;> omega

def challengeKdfFields : Move (Nb C) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 6 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 7 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 8 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 9 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 10 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 11 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 12 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 13 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 14 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 15 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 16 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 17 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 18 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 19 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 20 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 21 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 22 0 (by decide) (by decide) (by decide)).seq <|
  (Move.literal 23 (pwK C)).seq <|
  (Move.write 24 23 (by decide)).seq <|
  (Move.copy 23 13).seq <|
  (Move.write 24 23 (by decide)).seq <|
  (Move.write 24 8 (by decide)).seq <|
  (Move.write 1 24 (by decide)).seq <|
  (Move.write 1 21 (by decide)).seq <|
  (Move.write 1 22 (by decide)).seq <|
  (Move.write 1 13 (by decide)).seq <|
  (Move.write 1 14 (by decide)).seq <|
  (Move.write 1 3 (by decide))

theorem bounded_challengeKdfFields : Bounded (fun C _ => (challengeKdfFields C).machine C) := by
  apply bounded_route; intro C
  simp only [challengeKdfFields,Move.seq,Move.read,Move.write,Move.copy,Move.literal,Route.seq,
    Route.read,Route.write,Route.copy,Route.literal]; decide

theorem run_challengeKdfFields (tag h2 v2 h1 v1 z v0 wq vq d v w a b a1 b1 a2 b2 pk ctx : List Bool)
    (hfit : Fits C [tag,h2,v2,h1,v1,z,v0,wq,vq,d,v,w,a,b,a1,b1,a2,b2,pk,ctx])
    (hv : v.length = C.P.width) (hz : z.length = C.P.width) :
    ((challengeKdfFields C).machine C).run
      (encodeTuple [tag,h2,v2,h1,v1,z,v0,wq,vq,d,v,w,a,b,a1,b1,a2,b2,pk,ctx]) =
      PMF.pure (encodeTuple [encodeTuple [pwK C,v,z],pk,ctx,v,w,tag]) := by
  have hn := fits_input C hfit (by simp)
  have h := fits_lt C hfit
  have hp : (pwK C).length + C.P.width + 1 ≤ Sz C := by unfold Sz; omega
  have l_tag := h tag (by simp)
  have l_h2 := h h2 (by simp)
  have l_v2 := h v2 (by simp)
  have l_h1 := h h1 (by simp)
  have l_v1 := h v1 (by simp)
  have l_z := h z (by simp)
  have l_v0 := h v0 (by simp)
  have l_wq := h wq (by simp)
  have l_vq := h vq (by simp)
  have l_d := h d (by simp)
  have l_v := h v (by simp)
  have l_w := h w (by simp)
  have l_a := h a (by simp)
  have l_b := h b (by simp)
  have l_a1 := h a1 (by simp)
  have l_b1 := h b1 (by simp)
  have l_a2 := h a2 (by simp)
  have l_b2 := h b2 (by simp)
  have l_pk := h pk (by simp)
  have l_ctx := h ctx (by simp)
  rw [Move.run_machine]
  · simp [challengeKdfFields,Move.seq,Move.read,Move.write,Move.copy,Move.literal,inputStore,
      encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc]
  · exact hn
  · simp [challengeKdfFields,Move.seq,Move.read,Move.write,Move.copy,Move.literal,inputStore,
      encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc] <;> unfold Nb at * <;> omega
end Foundations.CSM
