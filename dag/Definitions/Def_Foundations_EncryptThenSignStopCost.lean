import Definitions.Def_Foundations_EncryptThenSignStopTape

/-! # Cost and game interpretation of the public signcryption stop test

The compiled test charges the two tape scans, native signature verification
and argument routing. On a protected decryption query it decides exactly the
stopping condition used in the tight confidentiality hop. -/
namespace Foundations.EncryptThenSignStopCost
open SigabaNeo Cslib TDFExchange EncryptThenSignIntegrity EncryptThenSignStopTape
open SigabaNeo.Tape SigabaNeo.Tape.Prog CSM DHM SchnorrM
open LinearSigma.Generic (charge cost_stage)

private theorem weightSeq {n : ℕ} (a b : Move n) :
    (a.seq b).block.weight=a.block.weight+b.block.weight := rfl
private theorem readWeight {n : ℕ} (o i : Fin 42) (h₁ h₂ h₃) :
    ((Move.read o i h₁ h₂ h₃ : Move n).block.weight)=8 := rfl
private theorem writeWeight {n : ℕ} (o i : Fin 42) (h) :
    ((Move.write o i h : Move n).block.weight)=5 := rfl
private theorem literalWeight {n : ℕ} (o : Fin 42) (w : List Bool) :
    ((Move.literal o w : Move n).block.weight)=1 := rfl
private theorem copyWeight {n : ℕ} (o i : Fin 42) :
    ((Move.copy o i : Move n).block.weight)=1 := rfl
private theorem chooseWeight {n : ℕ} (i : Fin 42) (a b : Move n) :
    (Move.choose i a b).block.weight=a.block.weight+b.block.weight+1 := rfl


def routeBound (b : ℕ) := 40018*(8000*(b+1))^4+1038*3^42*(3000000*(b+1))^2

theorem largeRoute {b : ℕ} (r : Route (cap b)) (hw : r.weight≤200) : (router r).cost≤routeBound b := by
  have h := Nat.mul_le_mul_right (cap b+1) hw
  exact mach_cost_leX r.shape (by decide) (cap b) (8000*(b+1)) (3000000*(b+1))
    (by dsimp [cap] at *;omega) (by dsimp [cap] at *;omega)

def firstCharge (b a : ℕ) := 500000*routeBound b*(500000*(Carry.onFirstFactor (cap b)*a))

theorem firstCost (b a : ℕ) (R : Move (cap b)) (op tail : Machine)
    (hw : R.block.weight≤200) (ho : op.cost≤a) :
    (LinearSigma.Generic.stage b R op tail).cost≤firstCharge b a*tail.cost := by
  unfold LinearSigma.Generic.stage firstCharge
  calc
    _ ≤ 500000*routeBound b*(500000*(Carry.onFirstFactor (cap b)*a)*tail.cost) := by
      apply (Machine.cost_andThenLin_le_mul _ _).trans
      apply Nat.mul_le_mul (Nat.mul_le_mul_left _ (largeRoute _ hw))
      exact (Machine.cost_andThenLin_le_mul _ _).trans (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ ((Carry.cost_onFirst_le ..).trans (Nat.mul_le_mul_left _ ho))))
    _ = _ := by ring

def budget (B T verifyCost : ℕ) :=
  let Z := 32*(B+1)
  let h := charge Z (NonceHistoryTape.budget B T)
  firstCharge Z (NonceHistoryTape.budget B T)*(h*(charge Z (RevocationTree.Call.singleCost verifyCost)*(routeK*(Z+1)^4)))

theorem cost (B T : ℕ) (b : Signature.Params) (s : Impl Signature.sig) (pk rid : W) :
    (machine B T b s pk rid).cost ≤ budget B T (s.machine Signature.Alg.verify).cost := by
  let Z := 32*(B+1)
  let M := NonceHistoryTape.machine B T
  let V := RevocationTree.Call.single (s.machine Signature.Alg.verify)
  let E := router (decideStop Z).block
  have hc : E.cost≤routeK*(Z+1)^4 := cost_router _ (by exact of_decide_eq_true rfl)
  have hv := cost_stage Z _ (rotate Z) V E (by exact of_decide_eq_true rfl)
    (RevocationTree.Call.single_cost (s.machine Signature.Alg.verify))
  have hm := cost_stage Z _ (rotate Z) M (LinearSigma.Generic.stage Z (rotate Z) V E) (by exact of_decide_eq_true rfl) (NonceHistoryTape.cost B T)
  let N := LinearSigma.Generic.stage Z (rotate Z) M (LinearSigma.Generic.stage Z (rotate Z) V E)
  have weight (pw pk rid : W) : (arrange Z pw pk rid).block.weight≤200 := by
    simp only [arrange,weightSeq,readWeight,writeWeight,literalWeight,copyWeight,chooseWeight];decide
  have arr := firstCost Z (NonceHistoryTape.budget B T) (arrange Z (Signature.paramsWord b) pk rid) M N (weight _ _ _)
    (NonceHistoryTape.cost B T)
  apply arr.trans
  exact Nat.mul_le_mul_left _ (hm.trans (Nat.mul_le_mul_left _ (hv.trans (Nat.mul_le_mul_left _ hc))))

theorem publicTest (B T : ℕ) (b : Signature.Params) (s : Impl Signature.sig) (K : Keys) (ct : CT) (l : List CT)
    (hb : 1≤B) (hp : (Signature.paramsWord b).length≤B) (hpk : K.pkS.length≤B) (hr : K.r.length≤B)
    (ht : (s.machine Signature.Alg.verify).time≤B) (hc : (wire ct).length≤B)
    (hl : l.length≤T) (hw : ∀ z∈l,(wire z).length≤B)
    (hfull : (encodeTuple (l.map wire)).length≤B) (hcomp : (encodeTuple (l.map Prod.fst)).length≤B)
    (native : (Signature.verify b s K.pkS (encodeTuple [ct.1,K.r]) ct.2).map (fun w => decide (w=[true])) =
      PMF.pure (K.verify K.pkS (ct.1,K.r) ct.2)) :
    (machine B T b s K.pkS K.r).run (encodeTuple [ct.1,ct.2,encodeTuple (l.map wire),encodeTuple (l.map Prod.fst)]) =
      PMF.pure [EncryptThenSignPublicStop.trip K (.inr (.inl ct)) l] := by
  rw [law B T b s K.pkS K.r ct l hb hpk hr hp ht hc hl hw hfull hcomp]
  have h := congrArg (PMF.map (fun v => [decide (ct∉l ∧ ct.1∈l.map Prod.fst) && v])) native
  simpa [PMF.map_comp,Function.comp_def,EncryptThenSignPublicStop.trip] using h
end Foundations.EncryptThenSignStopCost
