import Definitions.Def_Foundations_SAEPBlindedPredictions
import Definitions.Def_Foundations_SAEPBlinderMachine
/-! Sample both blinders on the real encoded RSA instance. For every pair
of in-range draws, the complete native prefix executes the joint predictor
law and keeps the blinding data for the decoder. -/
namespace Foundations.SAEPInstancePredictor
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing ROM
open RSAHashStages RSAHashWires ShamirRoot SAEPBlindedPredictions MerkleBounds
def W (rp : RSA.Params) := 2*rp.primeBits
def initial (rp : RSA.Params) := [rp.primeBits,rp.e.size,W rp,W rp]
def keep : Expr := .cat (.framed (.literal [])) .input
def rewire (w : ℕ) := tuple [.reg 3,.reg 4,.payload w (.reg 0),.payload w (.drop (2*w+1) (.reg 0)),.reg 2]
def size (rp : RSA.Params) := 4*W rp+2
noncomputable def front (rp : RSA.Params) :=
  (route (initial rp) keep).M.andThenLin (Carry.onFirst (SAEPBlinderMachine.machine rp) (1+bytes (initial rp)))
noncomputable def rest (rp : RSA.Params) (P : Machine) :=
  (route (size rp::initial rp) (rewire (W rp))).M.andThenLin (SAEPBlindedPredictions.machine (W rp) rp.e.size P)
noncomputable def driver (rp : RSA.Params) (P : Machine) := (front rp).andThenLin (rest rp P)
def source (rp : RSA.Params) (n y : ℕ) :=
  [unary rp.primeBits,toBits rp.e.size rp.e,toBits (W rp) n,toBits (W rp) y]

theorem front_law (rp : RSA.Params) (n y : ℕ) :
    (front rp).run (RSA.rsaWord rp n y) =
      (SealedTagFreshMachine.distribution (W rp) (W rp)).map
        (fun coins => encodeTuple (coins::source rp n y)) := by
  let ws := source rp n y
  have len : ws.map List.length=initial rp := by simp [ws,source,initial,unary]
  have eqn : RSA.rsaWord rp n y=encodeTuple ws := by
    simp [RSA.rsaWord,RSA.paramsWords,ws,source,W,RSATDF.MachCommon.natWord_eq_toBits]
  have hr : (route (initial rp) keep).M.run (encodeTuple ws)=PMF.pure (MultiTapeTM.frame []++encodeTuple ws) := by
    rw [route_run _ _ _ len];simp [keep,eval,frame_id]
  rw [front,eqn,Machine.run_andThenLin,hr,PMF.pure_bind,Carry.run_onFirst _ _ [] _ (by simp [enc_len,len]),
    SAEPBlinderMachine.machine,SealedTagFreshMachine.core_run]
  rfl

theorem rest_law (rp : RSA.Params) (P : Machine) (n y u v : ℕ) (hn : n<2^(W rp))
    (hy : y<n) (hu : u<n) (hv : v<n) :
    let w := W rp
    let a := SAEPBlindedPredictions.input w n (y*u^rp.e%n)
    let b := SAEPBlindedPredictions.input w n (y*v^rp.e%n)
    let c := ctx w rp.e.size n y u v rp.e
    (rest rp P).run (encodeTuple (encodeTuple [toBits w u,toBits w v]::source rp n y)) =
      (P.run a).bind fun r => (P.run b).map fun s => encodeTuple [s,r,c] := by
  intro w a b c
  let us := toBits w u
  let vs := toBits w v
  let pair := encodeTuple [us,vs]
  let src := pair::source rp n y
  have sl : src.map List.length=size rp::initial rp := by
    simp [src,source,size,initial,pair,us,vs,w,unary,EtMR.len_pair];omega
  have first : payload false w pair=us := by
    change payload false w (MultiTapeTM.frame us++encodeTuple [vs])=us
    simpa only [us,length_toBits] using payload_frame us (encodeTuple [vs])
  have second : payload false w (pair.drop (2*w+1))=vs := by
    change payload false w ((MultiTapeTM.frame us++encodeTuple [vs]).drop (2*w+1))=vs
    rw [show 2*w+1=(MultiTapeTM.frame us).length by simp [us],List.drop_left]
    simpa only [vs,length_toBits,encodeTuple_cons,encodeTuple_nil] using payload_frame vs []
  have hroute := route_run (size rp::initial rp) (rewire w) src sl
  have eq : eval id (encodeTuple src) src (rewire w)=
      encodeTuple (SAEPBlindedImages.words w rp.e.size n y u v rp.e) := by
    simp [rewire,eval_tuple,eval,src,source,first,second,SAEPBlindedImages.words,us,vs,w]
  rw [eq] at hroute
  rw [rest,Machine.run_andThenLin,hroute,PMF.pure_bind]
  exact SAEPBlindedPredictions.law _ _ _ _ _ _ _ hn hy hu hv (Nat.lt_size_self _) P

open scoped ENNReal
theorem prefix_law (rp : RSA.Params) (P : Machine) (n y : ℕ) :
    (driver rp P).run (RSA.rsaWord rp n y)=
      (uniformWord (W rp)).bind fun u => (uniformWord (W rp)).bind fun v =>
        (rest rp P).run (encodeTuple (encodeTuple [u,v]::source rp n y)) := by
  rw [driver,Machine.run_andThenLin,front_law,SealedTagFreshMachine.distribution]
  simp only [PMF.bind_map,PMF.bind_bind,Function.comp_def]

variable {ι : Type} {z f g : ι → ℕ}
private theorem routeBound (a : Poly z f) (b : Poly z g) : Poly z (fun i => RSAHashWires.bound (f i) (g i)) := by
  let steps := (((a.add (const 6)).mul b).add (const 1))
  let states := (((const 60).mul steps).add a).add (const 5)
  let L := a.add (const 1)
  exact ((((((const 2).mul L).add (const 2)).add (steps.mul ((((const 2).mul L).add ((const 2).mul steps)).add (const 5)))).add (((const 2).mul (L.add steps)).add (const 2))).add ((((const 6).mul states).mul (const (3^9))).mul ((const 40).add states)))

theorem uniform : ∃ K d : ℕ,∀ rp : RSA.Params,∀ P : Machine,
    (driver rp P).cost≤K*(rp.primeBits+rp.e.size+P.cost+1)^d := by
  let z := fun i : RSA.Params × Machine => i.1.primeBits+i.1.e.size+i.2.cost
  have l : Poly z (fun i => i.1.primeBits) := linear (by intro i;dsimp [z];omega)
  have e : Poly z (fun i => i.1.e.size) := linear (by intro i;dsimp [z];omega)
  have p : Poly z (fun i => i.2.cost) := linear (by intro i;dsimp [z];omega)
  have w : Poly z (fun i => W i.1) := (MerkleBounds.const 2).mul l
  have base : Poly z (fun i => bytes (initial i.1)) := by
    simp only [initial,bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
    with_reducible repeat' first | exact w | exact l | exact e | apply const | apply Poly.add | apply Poly.mul
  have r₁ : Poly z (fun i => (route (initial i.1) keep).bound) := by
    apply routeBound base
    exact ((MerkleBounds.const (2*0+1)).add base)
  have r₂ : Poly z (fun i => (route (size i.1::initial i.1) (rewire (W i.1))).bound) := by
    apply routeBound
    all_goals simp only [initial,size,bytes,rewire,tuple,width,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
      List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
    all_goals with_reducible repeat' first | exact w | exact l | exact e | apply const | apply Poly.add | apply Poly.mul
  obtain ⟨C,d,draw⟩ := SAEPBlinderMachine.uniform
  have drawCost := ((MerkleBounds.const C).mul ((l.add (MerkleBounds.const 1)).pow d)).of_le
    (fun i : RSA.Params × Machine => draw i.1)
  have sample := (((((MerkleBounds.const 4).mul ((MerkleBounds.const 1).add base)).add
    (MerkleBounds.const 15921400))).mul drawCost).of_le
    (fun i : RSA.Params × Machine => Carry.cost_onFirst_le (SAEPBlinderMachine.machine i.1) (1+bytes (initial i.1)))
  obtain ⟨D,j,predict⟩ := SAEPBlindedPredictions.uniform
  have pc := ((MerkleBounds.const D).mul ((((w.add e).add p).add (MerkleBounds.const 1)).pow j)).of_le
    (fun i : RSA.Params × Machine => predict (W i.1) i.1.e.size i.2)
  have chain (a b : RSA.Params × Machine → Machine) (h : Poly z (fun i => (a i).cost))
      (j : Poly z (fun i => (b i).cost)) : Poly z (fun i => ((a i).andThenLin (b i)).cost) :=
    (((MerkleBounds.const 500000).mul h).mul j).of_le (fun i => Machine.cost_andThenLin_le_mul ..)
  have all : Poly z (fun i => (driver i.1 i.2).cost) := chain _ _
    (chain _ _ (r₁.of_le (fun i => (route _ _).cost)) sample)
    (chain _ _ (r₂.of_le (fun i => (route _ _).cost)) pc)
  obtain ⟨B,j,bd⟩ := all
  exact ⟨B,j,fun rp P => bd (rp,P)⟩
end Foundations.SAEPInstancePredictor
