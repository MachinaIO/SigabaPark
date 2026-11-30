import Definitions.Def_Foundations_CramerShoup_RedPacked

/-! # Installing either actual initializer output in the shared private layout -/
namespace Foundations.CSM.PackSeed
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open SigabaNeo.Lattices.Algo Packed
variable (C : CramerShoup.Comp)

def installed (pk seed : List Bool) := state [] (PKE.view C.p pk) [] seed

private theorem install (nested : Bool) (key pk tail extra : List Bool)
    (hk : key.length < nn C) (hp : pk.length < nn C)
    (hb : (MultiTapeTM.frame key ++ MultiTapeTM.frame pk ++ tail).length < nn C)
    (hv : (PKE.view C.p pk).length ≤ nn C) (hi : (raw nested key pk tail extra).length ≤ nn C) :
    (wide C (pack C nested)).run (raw nested key pk tail extra) =
      PMF.pure (installed C pk (raw nested key pk tail extra)) :=
  run_pack C nested key pk tail extra hk hp hb hv hi

theorem base (r : CramerShoup.Rest) (a b g : ℕ) (k : List Bool) (hs : r.s.length = C.pH.keyLen)
    (hk : k.length ≤ Sz C) :
    (wide C (pack C false)).run (ddhState C r a b g k) =
      PMF.pure (installed C (CramerShoup.pkWord C a r) (ddhState C r a b g k)) := by
  let pk := CramerShoup.pkWord C a r
  let tail := encodeTuple [redContext C r (C.P.elt b) (C.P.elt g),C.P.elt b,C.P.elt g,CramerShoup.zpOf C r b g]
  have eq : ddhState C r a b g k = raw false k pk tail [] := by
    simp [ddhState,raw,pk,tail,encodeTuple_cons,List.append_assoc]
  rw [eq]
  apply install
  all_goals
    simp [raw,pk,tail,CramerShoup.pkWord,redContext,st,ex,CramerShoup.zpOf,PKE.view,encodeTuple_cons,
      encodeTuple_nil,length_elt,length_toBits,hs,W,DHM.DHImpl.W,nn,Nb]
    unfold Sz at *; simp only [pwE] at *; omega

theorem nested_seed (r : CramerShoup.Rest) (a b g : ℕ) (z : List Bool) (hs : r.s.length = C.pH.keyLen)
    (hz : z.length ≤ Sz C) :
    (wide C (pack C true)).run (seedState C r a b g z) =
      PMF.pure (installed C (CramerShoup.pkWord C a r) (seedState C r a b g z)) := by
  let pk := CramerShoup.pkWord C a r
  let key := encodeTuple [pwK C,C.P.elt b,pairPower C (C.P.elt b) (C.P.elt g) r.σ r.τ]
  let tail := encodeTuple [redContext C r (C.P.elt b) (C.P.elt g),C.P.elt b,C.P.elt g,tagWord C r (C.P.elt b) (C.P.elt g)]
  let extra := encodeTuple [ex C a,z]
  have eq : seedState C r a b g z = raw true key pk tail extra := by
    simp [seedState,raw,key,pk,tail,extra,encodeTuple_cons,List.append_assoc]
  rw [eq]
  apply install
  all_goals
    simp [raw,key,pk,tail,extra,CramerShoup.pkWord,redContext,st,ex,PKE.view,encodeTuple_cons,
      encodeTuple_nil,length_elt,length_toBits,hs,W,DHM.DHImpl.W,pairPower,tagWord,powerWord,nn,Nb]
    unfold Sz at *; simp only [pwE] at *; omega

end Foundations.CSM.PackSeed
