import Definitions.Def_Foundations_CramerShoup_RedPacketKit
import Definitions.Def_Foundations_CramerShoup_RedStateUpdate
import Definitions.Def_Foundations_CramerShoup_RedWitnessClip

/-! # The shared private packet throughout an adaptive challenge run -/
namespace Foundations.CSM.QueryState
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing PacketCode
variable (C : CramerShoup.Comp)

structure Data where
  witness : Word
  view : Word
  replay : Word
  key : Word
  arg : Word
  pk : Word
  ctx : Word
  v : Word
  w : Word
  tag : Word
  line : Word

def body (nested : Bool) (s : Data) := encodeTuple [if nested then s.arg else s.key,s.pk,s.ctx,s.v,s.w,s.tag]
def seed (nested : Bool) (s : Data) :=
  if nested then encodeTuple [body true s,s.line,s.key] else body false s
def packet (nested : Bool) (s : Data) := Packed.state s.witness s.view s.replay (seed nested s)
def pre (s : Data) := encodeTuple [s.v,s.w,s.tag]
def mass (s : Data) := s.witness.length+s.view.length+s.replay.length+s.key.length+s.arg.length+s.pk.length+
  s.ctx.length+s.v.length+s.w.length+s.tag.length+s.line.length
def Fits (s : Data) := mass s ≤ 128*Sz C

noncomputable def base (r : CramerShoup.Rest) (a b g : ℕ) (k hit last : Word) : Data :=
  let pk := CramerShoup.pkWord C a r
  let v := C.P.elt b
  let w := C.P.elt g
  ⟨hit,PKE.view C.p pk,last,k,[],pk,redContext C r v w,v,w,CramerShoup.zpOf C r b g,[]⟩

noncomputable def nested (r : CramerShoup.Rest) (a b g : ℕ) (z hit last : Word) : Data :=
  let pk := CramerShoup.pkWord C a r
  let v := C.P.elt b
  let w := C.P.elt g
  ⟨hit,PKE.view C.p pk,last,z,encodeTuple [pwK C,v,pairPower C v w r.σ r.τ],pk,
    redContext C r v w,v,w,tagWord C r v w,ex C a⟩

theorem base_packet (r : CramerShoup.Rest) (a b g : ℕ) (k hit last : Word) :
    packet false (base C r a b g k hit last) =
      Packed.state hit (PKE.view C.p (CramerShoup.pkWord C a r)) last (ddhState C r a b g k) := rfl

theorem nested_packet (r : CramerShoup.Rest) (a b g : ℕ) (z hit last : Word) :
    packet true (nested C r a b g z hit last) =
      Packed.state hit (PKE.view C.p (CramerShoup.pkWord C a r)) last (seedState C r a b g z) := rfl

theorem base_fits (r : CramerShoup.Rest) (a b g : ℕ) (k hit last : Word)
    (hs : r.s.length = C.pH.keyLen) (hk : k.length ≤ Sz C)
    (hh : hit.length ≤ pairLen C) (hl : last.length ≤ inspectCap C) : Fits C (base C r a b g k hit last) := by
  simp [Fits,mass,base,CramerShoup.pkWord,PKE.view,redContext,st,ex,CramerShoup.zpOf,encodeTuple_cons,
    encodeTuple_nil,length_toBits,length_elt,hs,W,DHM.DHImpl.W]
  unfold Sz pwE at *; unfold pairLen at hh; unfold inspectCap at hl; omega

theorem nested_fits (r : CramerShoup.Rest) (a b g : ℕ) (k hit last : Word)
    (hs : r.s.length = C.pH.keyLen) (hk : k.length ≤ Sz C)
    (hh : hit.length ≤ pairLen C) (hl : last.length ≤ inspectCap C) : Fits C (nested C r a b g k hit last) := by
  simp [Fits,mass,nested,CramerShoup.pkWord,PKE.view,redContext,st,ex,pairPower,tagWord,powerWord,encodeTuple_cons,
    encodeTuple_nil,length_toBits,length_elt,hs,W,DHM.DHImpl.W]
  unfold Sz pwE at *; unfold pairLen at hh; unfold inspectCap at hl; omega

theorem size (b : Bool) (s : Data) (h : Fits C s) : (packet b s).length ≤ 600*Sz C := by
  unfold Fits mass at h
  have h₁ : 1 ≤ Sz C := by unfold Sz; omega
  cases b <;> simp [packet,Packed.state,seed,body,encodeTuple_cons,encodeTuple_nil] <;> omega

end Foundations.CSM.QueryState
