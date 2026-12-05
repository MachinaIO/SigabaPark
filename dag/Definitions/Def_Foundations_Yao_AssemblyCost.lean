import Definitions.Def_Foundations_Yao_ImplCore
import Definitions.Def_Foundations_HashSign_Uniform

/-! Uniform cost of the three fixed Yao algorithms and the additive machine
assembly. The coefficient and degree are independent of every parameter. -/

namespace Foundations.Yao.AssemblyCost

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Garbling HashSignU

theorem select_uniform : ∃ C e : ℕ, ∀ (enc : Bool) (pw : List Bool) (n v Z : ℕ),
    1 ≤ Z → pw.length ≤ Z → n ≤ Z → v ≤ Z → (Select.machine enc pw n v).cost ≤ C*Z^e := by
  apply Exists.intro; apply Exists.intro
  intro enc pw n v Z hZ hl hn hv
  have h1 := hl.trans (pv (Z := Z))
  have h2 := hn.trans (pv (Z := Z))
  have h3 := hv.trans (pv (Z := Z))
  apply (Select.cost_machine enc pw n v).trans
  unfold Select.inputBound Select.pairLen
  repeat' (first | with_reducible assumption | with_reducible apply pb_pow |
    with_reducible apply pb_mul | with_reducible apply pb_add hZ | exact pc _)

theorem decode_uniform : ∃ C e : ℕ, ∀ (pw : List Bool) (n v Z : ℕ),
    1 ≤ Z → pw.length ≤ Z → n ≤ Z → v ≤ Z → (DecodeMachine.machine pw n v).cost ≤ C*Z^e := by
  apply Exists.intro; apply Exists.intro
  intro pw n v Z hZ hl hn hv
  have h1 := hl.trans (pv (Z := Z))
  have h2 := hn.trans (pv (Z := Z))
  have h3 := hv.trans (pv (Z := Z))
  have h := DecodeMachine.cost_machine pw n v
  dsimp only at h
  rw [DecodeMachine.count_program] at h
  apply h.trans
  unfold DecodeMachine.cap Select.pairLen
  repeat' (first | with_reducible assumption | with_reducible apply pb_pow |
    with_reducible apply pb_mul | with_reducible apply pb_add hZ | exact pc _)

def size (p : Params) (κ : ℕ) := p.secBits+p.inputs+p.gates+p.outputs+κ+1

theorem cost_implCore_uniform : ∃ C e : ℕ, ∀ (p : Params) (κ : ℕ) (G E : Machine) (hd : E.Deterministic),
    Garbling.cost (implCore p κ G E hd) ≤ G.cost+E.cost+C*(size p κ)^e := by
  obtain ⟨a,b,hs⟩ := select_uniform
  obtain ⟨c,d,hD⟩ := decode_uniform
  let K := 6
  refine ⟨((a*K^b+c*K^d)+a*K^b),b+d+b,?_⟩
  intro p κ G E hd
  let Z := size p κ
  have hZ : 1 ≤ Z := by simp [Z,size]
  have hbig : 1 ≤ K*Z := by dsimp [K]; omega
  have hpw : (paramsWord p).length ≤ K*Z := by
    simp [K,Z,size,paramsWord,PRFMAC.length_four,unary]; omega
  have hn : κ+1 ≤ K*Z := by dsimp [K,Z,size]; omega
  have hi : p.inputs+1 ≤ K*Z := by dsimp [K,Z,size]; omega
  have ho : p.outputs ≤ K*Z := by dsimp [K,Z,size]; omega
  have he := hs true (paramsWord p) (κ+1) (p.inputs+1) _ hbig hpw hn hi
  have hd' := hD (paramsWord p) (κ+1) p.outputs _ hbig hpw hn ho
  have hr := hs false (paramsWord p) (κ+1) p.outputs _ hbig hpw hn ho
  rw [Nat.mul_pow,← Nat.mul_assoc] at he hd' hr
  have h := pb_add hZ (pb_add hZ he hd') hr
  dsimp only [Z] at h
  rw [cost_implCore]
  omega

end Foundations.Yao.AssemblyCost
