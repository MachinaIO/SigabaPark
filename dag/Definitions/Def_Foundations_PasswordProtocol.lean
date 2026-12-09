import Definitions.Def_Foundations_PasswordReachable
import Definitions.Def_Foundations_PasswordChallenge
namespace Foundations.PasswordProtocol
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing MultiTapeTM PasswordMoves PasswordChallenge GlueP GGMHM
noncomputable def implementation (p : ID.Params) (n m : ℕ) (hash : Machine) : Impl ID.sig where
  machine a :=
    if a=ID.Alg.gen then gen p n hash
    else if a=ID.Alg.prove1 then first p n
    else if a=ID.Alg.verify1 then verifier p n m hash
    else if a=ID.Alg.prove2 then lastProver
    else lastVerifier p m
  deterministic a h := by
    fin_cases a <;> first | contradiction | exact deterministic_boundedM _ (shapeDecision _).2 _

private theorem two (I : Impl ID.sig) (a : ID.Alg) (pw : W) (xs : List W) (u v : W)
    (arity : (ID.sig a).outputs.length=2)
    (h : (I.machine a).run (encodeTuple (pw::xs)) = PMF.pure (encodeTuple [u,v])) :
    out2 I a pw xs = PMF.pure (u,v) := by
  simp only [out2,Impl.run,h,PMF.pure_map,arity]
  rw [show 2 = [u,v].length from rfl,decodeTuple_encodeTuple]; rfl

private theorem one (I : Impl ID.sig) (a : ID.Alg) (pw : W) (xs : List W) (v : W)
    (arity : (ID.sig a).outputs.length=1)
    (h : (I.machine a).run (encodeTuple (pw::xs)) = PMF.pure (encodeTuple [v])) :
    out1 I a pw xs = PMF.pure v := by
  simp only [out1,Impl.run,h,PMF.pure_map,arity]
  rw [show 1 = [v].length from rfl,decodeTuple_encodeTuple]; rfl

theorem protocol (p : ID.Params) (n m : ℕ) (hash : Machine) (digest : W → W)
    (law : ∀ w, w.length=n → hash.run w = PMF.pure (digest w))
    (width : ∀ w, w.length=n → (digest w).length=m) :
    PasswordReachable.Protocol p n digest (implementation p n m hash) := by
  constructor
  · have hg := run_gen p n hash digest law
    change ((gen p n hash).run _ |>.map _ |>.map _) = _
    rw [hg,PMF.map_comp,PMF.map_comp]
    congr 1; funext w
    change ((decodeTuple 2 (encodeTuple [digest w,w])).getD 0 [],(decodeTuple 2 (encodeTuple [digest w,w])).getD 1 []) = _
    rw [show 2 = [digest w,w].length from rfl,decodeTuple_encodeTuple]; rfl
  · intro sk hs
    exact two _ _ _ _ _ _ rfl (run_first p sk n hs)
  · intro vk ⟨pw,hl,he⟩ w
    exact two _ _ _ _ _ _ rfl (verifier_run p n m hash digest law width vk w (he ▸ width pw hl))
  · intro sk hs
    exact one _ _ _ _ _ rfl (run_response _)
  · intro vk ⟨pw,hl,he⟩ b z
    exact one _ _ _ _ _ rfl (run_decision p vk z m (he ▸ width pw hl) b)

def genFactor (p : ID.Params) (n : ℕ) :=
  500000*(KM * (paramLen p + (8*((ID.paramsWord p).length+1)+2) + 3*n+(duplicate n).pcount+3)^2)*
    Carry.onFirstFactor (4*n+2)
theorem costGen (p : ID.Params) (n : ℕ) (hash : Machine) :
    (gen p n hash).cost ≤ genFactor p n * hash.cost := by
  have h1 := cost_parseCM_le [(1 : Fin 42)] n (dupShape n).1 ((ID.paramsWord p).length+1) (paramLen p)
  simp at h1
  calc
    _ ≤ _ := Machine.cost_andThenLin_le_mul .. 
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left 500000 h1) (Carry.cost_onFirst_le hash _)
    _ = _ := by simp [genFactor]; ring

def costBound (p : ID.Params) (n m hashCost : ℕ) :=
  let C := KM+6*3^42*65*241
  genFactor p n*hashCost+C*(2*paramLen p+2*n+6)^2+
    wrapperBound p n m * hashCost+C*4^2+C*(2*paramLen p+4*m+20)^2

theorem cost (p : ID.Params) (n m : ℕ) (hash : Machine) :
    ID.cost (implementation p n m hash) ≤ costBound p n m hash.cost := by
  unfold ID.cost
  rw [Fin.sum_univ_five]
  change (gen p n hash).cost + (first p n).cost + (verifier p n m hash).cost +
    lastProver.cost + (lastVerifier p m).cost ≤ _
  have h := costs p n m
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (costGen ..) h.1)
    (verifier_cost ..)) h.2.1) h.2.2

end Foundations.PasswordProtocol
