import Definitions.Def_Foundations_Cascade_PacketRoute
import Definitions.Def_Foundations_HashAuthMachine
import Definitions.Def_Foundations_Impl_GGM_Secure

/-! The one-bit edge of the variable-depth GGM tree. Two bounded tuple routes prepare a PRG
call, preserve the direction bit, and emit the indicated half of its decoded reply. -/
namespace Foundations.VariableTree
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open Cascade.PacketRoute Yao.PrepWriter GlueP GGMHM

def inputBound (p : PRG.Params) (b : ℕ) :=
  2*(PRF.paramsWord (GGM.prfParams p 1 b)).length + 2*p.seedLen+5

def packetBound (p : PRG.Params) := 8*((PRG.paramsWord p).length+p.seedLen+2)
def replyBound (p : PRG.Params) := 4*(p.seedLen+2)

def request (p : PRG.Params) : Writer :=
  tuple [tuple [lit (PRG.paramsWord p), slice 2 0 p.seedLen],slice 3 0 1]

def select (n : ℕ) : Writer :=
  tuple [test 2 0 (slice 1 n n) (slice 1 0 n)]

noncomputable def pre (p : PRG.Params) (b : ℕ) := route (inputBound p b) [1,2,3] (request p)
noncomputable def post (p : PRG.Params) := route (replyBound p) [1,2] (select p.seedLen)

private theorem route_det (N : ℕ) (ins : List (Fin 42)) (w : Writer) :
    (route N ins w).M.Deterministic := by
  apply Kit.deterministic_machineC
  exact SchnorrM.SchnorrImpl.cf_seq (cf_rdL ..) (w.cf 0)

noncomputable def edge (p : PRG.Params) (b : ℕ) (g : Impl PRG.sig) : Impl PRF.sig where
  machine := fun _ => Carry.carry (pre p b).M (HashAuthMachine.decoded (g.machine PRG.Alg.gen))
    (post p).M (packetBound p)
  deterministic := by
    intro a _
    apply Carry.deterministic_andThenLin _ _ (route_det _ _ _)
    apply Carry.deterministic_andThenLin _ _ (Carry.deterministic_onFirst _ ?_ _)
    · exact route_det _ _ _
    · apply Carry.deterministic_andThenLin _ _ (g.deterministic _ rfl)
      exact deterministic_boundedM _ (ElGamalM.cf_dec1P ..) _

/-- All route sizes are linear in input length, branch width and parameter-word length. -/
noncomputable def edgeCost (p : PRG.Params) (b c : ℕ) :=
  500000 * (pre p b).bound * (500000 * (Carry.onFirstFactor (packetBound p) *
    (500000*c*((KM+6*3^42*65*241)*(20*(c+1))^2))) * (post p).bound)

theorem edge_cost (p : PRG.Params) (b : ℕ) (g : Impl PRG.sig) :
    PRF.cost (edge p b g) ≤ edgeCost p b (PRG.cost g) := by
  let M := g.machine PRG.Alg.gen
  have ht : M.time ≤ PRG.cost g := M.time_le_cost
  have hd := cost_boundedM_le (HashAuthMachine.decodeP M.time) (ElGamalM.lf_dec1P ..) M.time
  have hD : (HashAuthMachine.decoded M).cost ≤
      500000*PRG.cost g*((KM+6*3^42*65*241)*(20*(PRG.cost g+1))^2) := by
    apply (Machine.cost_andThenLin_le_mul ..).trans
    apply Nat.mul_le_mul_left
    apply hd.trans
    gcongr
    simp [HashAuthMachine.decodeP,ElGamalM.pcount_dec1P]; omega
  apply (Machine.cost_andThenLin_le_mul ..).trans
  apply Nat.mul_le_mul (Nat.mul_le_mul_left _ (pre p b).cost)
  apply (Machine.cost_andThenLin_le_mul ..).trans
  apply Nat.mul_le_mul _ (post p).cost
  apply Nat.mul_le_mul_left
  exact (Carry.cost_onFirst_le ..).trans (Nat.mul_le_mul_left _ hD)

theorem edge_law (p : PRG.Params) (b : ℕ) (g : Impl PRG.sig) (f : List Bool → List Bool)
    (hf : PRGPar.Computes p g f) (hw : PRG.WellFormed p g) (hL : p.outLen = 2*p.seedLen) :
    GGM.IsGGM p 1 b f (edge p b g) := by
  intro k x hk hx
  obtain ⟨bit,rfl⟩ := List.length_eq_one_iff.mp hx
  let arg := encodeTuple [PRG.paramsWord p,k]
  let raw := encodeTuple [PRF.paramsWord (GGM.prfParams p 1 b),k,[bit]]
  have hi : raw.length ≤ inputBound p b := by simp [raw,inputBound,GGM.length_encodeTuple',hk]; omega
  have ha : (encodeTuple [arg,[bit]]).length ≤ packetBound p := by
    simp [arg,packetBound,GGM.length_encodeTuple',hk]; omega
  have H := PRGPar.length_of_wellFormed hf hw k hk
  have H2 : (f k).length = 2*p.seedLen := H.trans hL
  have hprep : (pre p b).M.run raw = PMF.pure (encodeTuple [arg,[bit]]) := by
    rw [pre,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl hi]
    simp (config := {decide := true}) [request,value_tuple,lit,slice,env,port,ld,updApp,
      Function.update_apply,arg,List.take_of_length_le hk.le]
  have hg : (HashAuthMachine.decoded (g.machine PRG.Alg.gen)).run arg = PMF.pure (f k) := by
    rw [HashAuthMachine.run_decoded]
    exact (Glue.out1_eq_map g PRG.Alg.gen rfl (PRG.paramsWord p) [k]).symm.trans (hf k hk)
  have hz : (encodeTuple [f k,[bit]]).length ≤ replyBound p := by
    simp [replyBound,GGM.length_encodeTuple',H2];omega
  have hpost : (post p).M.run (encodeTuple [f k,[bit]]) =
      PMF.pure (encodeTuple [GGM.halfW p.seedLen bit (f k)]) := by
    rw [post,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl hz]
    have hh : ((f k).drop p.seedLen).length ≤ p.seedLen := by simp [H2];omega
    cases bit <;> simp (config := {decide := true}) [select,value_tuple,test,slice,env,port,ld,updApp,
      Function.update_apply,GGM.halfW,hd,List.take_of_length_le hh]
  have hrun := Carry.run_carry_tuple (pre p b).M (HashAuthMachine.decoded (g.machine PRG.Alg.gen))
    (post p).M (packetBound p) raw arg [[bit]] hprep ha
  unfold PRF.eval PRF.evalWith
  rw [Glue.out1_eq_map _ _ rfl]
  change ((Carry.carry _ _ _ _).run raw).map _ = _
  rw [hrun,hg,PMF.pure_bind,hpost,PMF.pure_map]
  simp [GGM.gstar,PRFMAC.dec1_encodeTuple_single]
end Foundations.VariableTree
