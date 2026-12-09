import Definitions.Def_Foundations_IDHostDraw
/-! # Randomized closed replay and extraction from a public input
The program draws all private bits and both banks internally. Input capacities
are computed before seeing the sampled words. -/
namespace Foundations.IDHostRandom
open SigabaNeo Cslib Turing.MultiTapeTM MerkleBounds IDHostCircuit
open SigabaNeo.Tape SigabaNeo.Tape.Prog GGMHM GlueP
open IDNamedFork (C)
structure Arg where
  A : Machine 1
  r : ℕ
  h : ℕ
  L : ℕ
  E : Machine
def size (i : Arg) := i.A.cost+i.r+i.h+i.L+i.E.cost
def cfg (i : Arg) : IDHostExtract.Config :=
  let p : IDCompiledCost.Arg := ⟨i.A,2*i.A.time+2*i.L+2,i.r,i.h⟩
  ⟨p,2*(IDHostSchedule.input.cap p)+2*i.L+2,i.E⟩
noncomputable def draw (i : Arg) := IDHostDraw.stage i.L i.A.time i.r i.h
theorem pc : Poly size (fun i => i.A.cost) := linear (by intro i;unfold size;omega)
theorem pt : Poly size (fun i => i.A.time) := pc.of_le (fun i => Nat.le_add_right _ _)
theorem pr : Poly size Arg.r := linear (by intro i;unfold size;omega)
theorem ph : Poly size Arg.h := linear (by intro i;unfold size;omega)
theorem pl : Poly size Arg.L := linear (by intro i;unfold size;omega)
theorem drawCost : Poly size (fun i => (draw i).bound) := by
  have a := pt;have b := pr;have c := ph;have d := pl
  simp only [draw,IDHostDraw.cost,IDHostDraw.width]
  repeat' first | with_reducible assumption | with_reducible exact const _ | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow
def limit (i : Arg) := 2*(i.A.time+2*(i.r*(2*i.h+1))+i.L)+4
noncomputable def inp : Input Arg size where
  D := fun i => {w : W // w.length ≤ limit i}
  word := fun _ x => x.val
  cap := limit
  fits := fun _ x => x.property
  poly := by have t := pt;have r := pr;have h := ph;have l := pl;unfold limit
             repeat' first | with_reducible assumption | with_reducible exact const _ | with_reducible apply Poly.add | with_reducible apply Poly.mul
noncomputable def repack : Wire inp :=
  let t := root inp
  let pub := t.atField 3
  let src := tupleW [t.atField 0,pub.atField 0]
  (tupleW [src,t.atField 1,t.atField 2]).pair (tupleW [pub.atField 1,pub.atField 2])
theorem fields (i : Arg) (ww : inp.D i) :
    let w := inp.word i ww
    repack.value i ww=encodeTuple [encodeTuple [encodeTuple [nth 0 w,nth 0 (nth 3 w)],nth 1 w,nth 2 w],encodeTuple [nth 1 (nth 3 w),nth 2 (nth 3 w)]] := by
  dsimp only
  have T (us : List (Wire inp)) := tuple_value us i ww
  have V (u : Wire inp) (k : ℕ) := value_at u k i ww
  unfold repack
  change encodeTuple [_,_]=_
  simp only [T,List.map_cons,List.map_nil,V];rfl
noncomputable def machine (i : Arg) := (draw i).M.andThenLin ((repack.gate i).M.andThenLin (IDHostExtract.machine (cfg i)))
theorem srcFits (i : Arg) (s x : W) (hw : s.length=i.A.time) (hx : x.length ≤ i.L) :
    (IDPairLoader.outer s x).length ≤ (cfg i).pass.N := by simp [IDPairLoader.outer,cfg,hw];omega
def sample (i : Arg) (x b : W) (v u : Fin i.r → C i.h) (len : (IDPairLoader.outer b x).length ≤ (cfg i).pass.N) :
    IDHostSchedule.Sample (cfg i).pass := ⟨x,b,v,u,len⟩
def payload (i : Arg) (x b p y : W) (v u : Fin i.r → C i.h) :=
  if cap : (IDPairLoader.outer b x).length ≤ (cfg i).pass.N then
    IDHostPost.args i.r (IDHostExtract.saved (cfg i) (sample i x b v u cap) p y)
  else []
def drawn (i : Arg) (x b p y : W) (v u : Fin i.r → C i.h) :=
  encodeTuple [b,IDChallengeBankTape.answers (List.ofFn v),IDChallengeBankTape.answers (List.ofFn u),encodeTuple [x,p,y]]
end Foundations.IDHostRandom
