import Definitions.Def_Foundations_SigmaStoredOrRoute


/-! # Special soundness for two tagged OR responses
Distinct accepting challenges with a common stored public prefix yield a valid
witness in the support of every run of the concrete extractor. -/
set_option maxHeartbeats 300000
set_option maxRecDepth 1024
namespace Foundations.SigmaStoredOrTransfer
open SigabaNeo Cslib SigmaProtocol SigmaStoredOrRoute
attribute [local irreducible] SigmaStoredOrRoute.machine SigmaStoredOrRoute.route
def tagged (chal : Word → Prop) (pre : Word) (verify : Word → Word → Prop)
    (L : ℕ) (c msg : Word) :=
  chal c ∧ (encodeTuple [c,msg]).length≤L ∧ ∃ z, msg=response pre z ∧ verify c z
def good (R : Relation) (p : Params) (J : Impl sig) (y : R.Y) (L : ℕ) (t c msg : Word) :=
  tagged (IsChal p) (encodeTuple [paramsWord R p,R.encY y,t]) (Accepting p J y t) L c msg
open Classical in
noncomputable def finish (R : Relation) (J : Impl sig) (y : R.Y) (L : ℕ) (x : Word) :=
  ((machine (4*L+2) J).run x).map fun w => decide (R.IsWitWord w y)
private theorem pairCap (x y : Word) (L : ℕ) (hx : x.length≤L) (hy : y.length≤L) :
    (encodeTuple [x,y]).length≤4*L+2 := by
  simp only [Tape.Prog.encodeTuple_cons,Tape.Prog.encodeTuple_nil,List.length_append,Turing.MultiTapeTM.length_frame,List.length_nil]
  omega
private theorem measure (M : Machine) (x : Word) (D : PMF Word) (test : Word → Bool)
    (law : M.run x=D) (all : ∀ a∈D.support,test a=true) : (PMF.map test (M.run x)) true=1 := by
  rw [law]
  have same : D.map test=PMF.pure true :=
    (Probability.PMF.map_congr_on_support D test (fun _ => true) all).trans (PMF.map_const ..)
  rw [same,PMF.pure_apply_self]
open Classical in
private theorem payload (R : Relation) (p : Params) (J : Impl sig) (ss : SpecialSound R p J) (y : R.Y)
    (L : ℕ) (t c z d w : Word) (hc : IsChal p c) (hd : IsChal p d) (ne : c≠d)
    (ac : Accepting p J y t c z) (ad : Accepting p J y t d w)
    (fit : (SigmaStoredOrRoute.pair (encodeTuple [paramsWord R p,R.encY y,t]) c z d w).length≤4*L+2) :
    finish R J y L (SigmaStoredOrRoute.pair (encodeTuple [paramsWord R p,R.encY y,t]) c z d w) true=1 := by
  apply measure (machine (4*L+2) J) _ (extract (R:=R) p J y t c z d w) (fun a => decide (R.IsWitWord a y))
    (recover (4*L+2) R p J y t c z d w fit)
  exact fun a ha => decide_eq_true (ss y t c z d w hc hd ne ac ad a ha)
private theorem combine (chal : Word → Prop) (pre : Word) (verify : Word → Word → Prop)
    (F : Word → Prop) (L : ℕ)
    (realize : ∀ c z d w, chal c → chal d → c≠d → verify c z → verify d w →
      (SigmaStoredOrRoute.pair pre c z d w).length≤4*L+2 → F (SigmaStoredOrRoute.pair pre c z d w))
    (c m d n : Word) (h : tagged chal pre verify L c m) (h' : tagged chal pre verify L d n) (ne : c≠d) :
    F (encodeTuple [encodeTuple [c,m],encodeTuple [d,n]]) := by
  obtain ⟨hc,hm,z,rfl,hz⟩ := h
  obtain ⟨hd,hn,w,rfl,hw⟩ := h'
  exact realize c z d w hc hd ne hz hw (pairCap _ _ L hm hn)

open Classical in
theorem accept (R : Relation) (p : Params) (J : Impl sig) (sound : SpecialSound R p J) (y : R.Y) (L : ℕ)
    (t c m d n : Word) (h : good R p J y L t c m) (h' : good R p J y L t d n) (ne : c≠d) :
    finish R J y L (encodeTuple [encodeTuple [c,m],encodeTuple [d,n]]) true=1 :=
  combine (IsChal p) (encodeTuple [paramsWord R p,R.encY y,t]) (Accepting p J y t)
    (fun x => finish R J y L x true=1) L (payload R p J sound y L t) c m d n h h' ne
end Foundations.SigmaStoredOrTransfer
