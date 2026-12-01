import Definitions.Def_Foundations_FDHNativeRelay
import Definitions.Def_Foundations_FDHTDFComponents

/-! # Uniform cost of the compiled FDH simulation
All public-key bits, parameter bits and tape-machine descriptions entering the
relay are charged. The constants are independent of the permutation, hash
range, domains, adversary and public key. -/
namespace Foundations.FDHNativeCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing ROM FDHImageProcessor
open GGMHM GlueP ElGamalM MerkleBounds

structure Inputs where
  h : ROM.Params
  pw : Word
  pk : Word
  M : Machine
  A : Machine 2

def size (u : Inputs) := u.h.maxInput+u.h.outLen+u.pw.length+u.pk.length+u.M.cost+u.A.cost
def budget (u : Inputs) := FDHNativeRelay.cap u.h u.pw u.pk u.A.time

theorem processor_cost (u : Inputs) :
    let B := budget u
    let Z := size u + 1
    (processor u.M u.pw u.pk B u.h.maxInput).cost ≤
      250000000000*(KM*(1000*Z)^2)*(KM*(1000*Z)^2)*(4*(24*B+12)+15921400)*
      (500000*u.M.cost*((KM+6*3^42*65*241)*(1000*Z)^2)) := by
  dsimp only
  let Z := size u+1
  let B := budget u
  have ht : u.A.time≤u.A.cost := by unfold Machine.cost;omega
  have hm := u.M.time_le_cost
  have lin : B+u.M.time+u.h.maxInput≤Z := by dsimp [B,budget,FDHNativeRelay.cap,Z,size];omega
  have comp : u.pw.length+u.pk.length≤B := by dsimp [B,budget,FDHNativeRelay.cap];omega
  have pos : 0<Z := Nat.succ_pos _
  have first : (parser (prep u.pw u.pk B) B).cost ≤ KM*(1000*Z)^2 := by
    apply (cost_parseM_le _ (prepFlags ..).1 _ _).trans
    apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
    simp [prep,pcount,pcount_putW,pcount_frmL];omega
  have last : (parser (finish u.h.maxInput) (B+u.M.time)).cost ≤ KM*(1000*Z)^2 := by
    apply (cost_parseM_le _ (endFlags ..).1 _ _).trans
    apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
    simp [finish,pcount,pcount_dropL];omega
  have mid : (HashAuthMachine.decoded u.M).cost≤500000*u.M.cost*((KM+6*3^42*65*241)*(1000*Z)^2) := by
    apply (Machine.cost_andThenLin_le_mul ..).trans
    apply Nat.mul_le_mul_left
    apply (cost_boundedM_le _ (lf_dec1P ..) _).trans
    apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
    rw [pcount_dec1P];omega
  apply (Carry.cost_carry_le ..).trans
  unfold Carry.carryFactor Carry.onFirstFactor
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ first) last)) mid

theorem uniform : ∃ K d : ℕ,∀ u : Inputs,
    (FDHNativeRelay.machine u.h u.pw u.pk u.M u.A).cost≤K*(size u+1)^d := by
  change Poly size _
  let B := budget
  let Z := fun u => size u+1
  have z : Poly size Z := linear fun _ => le_rfl
  have b : Poly size B := linear (by
    intro u
    have : u.A.time≤u.A.cost := by unfold Machine.cost;omega
    dsimp [B,budget,FDHNativeRelay.cap,size];omega)
  have m : Poly size (fun u => u.M.cost) := linear (by intro u;unfold size;omega)
  have a : Poly size (fun u => u.A.cost) := linear (by intro u;unfold size;omega)
  have l : Poly size (fun u => u.h.outLen) := linear (by intro u;unfold size;omega)
  have sq := ((const 1000).mul z).pow 2
  have parse := (const KM).mul sq
  have first := ((const 250000000000).mul parse).mul parse
  have factor := ((const 4).mul (((const 24).mul b).add (const 12))).add (const 15921400)
  have mid := ((const 500000).mul m).mul ((const (KM+6*3^42*65*241)).mul sq)
  have p1 := ((first.mul factor).mul mid).of_le processor_cost
  have n := ((const 4).mul b).add (const 2)
  have p0 := ((const KM).mul (((n.add (((const 8).mul n).add (const 14))).add (const 1)).pow 2)).of_le
    (fun u => by simpa using ROMKDF.SlotTape.cost (4*B u+2) 0)
  obtain ⟨K,d,hK⟩ := ThresholdGSFlatRelayCost.uniform
  apply ((const K).mul (((((a.add l).add p0).add p1).add (const 1)).pow d)).of_le
  intro u
  exact hK ⟨FDHNativeRelay.ports u.h u.pw u.pk u.M u.A.time,u.A,u.h.outLen⟩

theorem tdf (h : ROM.Params) (p : TDF.Params) (i : SigabaNeo.Impl TDF.sig) (pk : Word)
    (allow : Word → Bool) (f inv : Word → Word)
    (law : ∀ x,x.length≤h.outLen → f x∈(TDF.eval p i pk x).support)
    (pres : Winternitz.LenPres h.outLen f) (inverse : Function.LeftInverse inv f)
    (A : Machine 2) (input : Word) :
    (((FDHNativeRelay.machine h (TDF.paramsWord p) pk (i.machine TDF.Alg.eval) A).runWith
      (FDHNativeRelay.rootHost h allow) input empty).map (Prod.map id (FDHROM.visible f))) =
      A.runWith (FDHROM.real h allow inv) input empty := by
  rw [FDHNativeRelay.full h allow _ _ _ f _ _ _ _ (by intro w hw;simp [empty] at hw)]
  · have uni := Winternitz.map_uniformWord_of_bij pres (fun _ _ _ _ e => inverse.injective e)
    exact ProbOracleComp.runWith_map_state _ _ _ (FDHROM.oneStep h allow f inv uni inverse)
      (A.machine.runOracle A.time input) empty
  · intro x hx
    have he := FDHTDFComponents.eval_point p i pk x (f x) (law x hx)
    simp only [TDF.eval,out1,SigabaNeo.Impl.run,PMF.map_comp] at he
    convert he using 2
    funext w
    simp [StreamCipher.dec1,Function.comp_def,TDF.sig,TDF.Alg.eval,TDF.Alg.keyGen]

end Foundations.FDHNativeCost
