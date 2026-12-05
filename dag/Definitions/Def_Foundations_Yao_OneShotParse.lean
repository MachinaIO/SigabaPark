import Definitions.Def_Foundations_Yao_ReductionMachine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder

/-! A total, executable recognizer for the Yao challenger's single query.
It rejects noncanonical encodings by re-encoding the candidate at each level. -/

namespace Foundations.Yao.OneShotParse
open SigabaNeo Garbling Turing.MultiTapeTM

def args (n : ℕ) (w : List Bool) : Option (List (List Bool)) :=
  let xs := frames w
  if xs.length = n ∧ encodeTuple xs = w then some xs else none

theorem args_eq (n : ℕ) (w : List Bool) : args n w = decodeArgs n w := by
  by_cases h : ∃ xs : List (List Bool), xs.length = n ∧ encodeTuple xs = w
  · obtain ⟨xs,rfl,rfl⟩ := h
    rw [decodeArgs_encodeTuple]
    simp [args,encodeTuple,frames_encList,encBits]
    exact List.map_id xs
  · have h' := fun (xs : List (List Bool)) => fun hc : xs.length = n ∧ encodeTuple xs = w =>
      h ⟨xs,hc⟩
    simp only [args,decodeArgs,dif_neg h,if_neg (h' _)]

def candidate (gs os : List Bool) : Circuit :=
  ⟨(Decoder.list (Decoder.pair Decoder.unary Decoder.unary)).decode gs,
    (frames os).map List.length⟩

theorem candidate_enc (f : Circuit) :
    candidate (encGates f.gates) (encodeTuple (f.outs.map unary)) = f := by
  cases f with
  | mk gs os =>
    unfold candidate
    congr 1
    · exact Decoder.decode_enc _ gs
    · simp [encodeTuple,frames_encList,encBits,unary,List.map_map,Function.comp_def]

def circuit (w : List Bool) : Option Circuit := do
  let [gs,os] ← args 2 w | none
  let f := candidate gs os
  if encCircuit f = w then some f else none

theorem circuit_enc (f : Circuit) : circuit (encCircuit f) = some f := by
  have hw : encCircuit f = encodeTuple [encGates f.gates,encodeTuple (f.outs.map unary)] := rfl
  unfold circuit
  rw [args_eq,hw,decodeArgs_encodeTuple' (n := 2) [_,_] rfl]
  simp [candidate_enc,hw]

theorem circuit_eq (w : List Bool) : circuit w = decodeBy encCircuit w := by
  by_cases h : ∃ f, encCircuit f = w
  · obtain ⟨f,rfl⟩ := h
    rw [circuit_enc,decodeBy_apply]
  · rw [decodeBy,dif_neg h]
    unfold circuit
    cases hf : args 2 w with
    | none => rfl
    | some fs =>
      rcases fs with _ | ⟨a,_ | ⟨b,_ | fs⟩⟩ <;> try rfl
      simp [show encCircuit (candidate a b) ≠ w from fun he => h ⟨_,he⟩]

def shape (p : Params) (f : Circuit) : Bool :=
  f.gates.length == p.gates && f.gates.all (fun g => decide (g.1 < nW p ∧ g.2 < nW p)) &&
    f.outs.length == p.outputs && f.outs.all (fun o => decide (o < nW p))

theorem shape_iff (p : Params) (f : Circuit) : shape p f = true ↔ IsCircuit p f := by
  simp [shape,IsCircuit,nW,and_assoc]

def parse (p : Params) (b : Bool) (w : List Bool) : Option (Circuit × List Bool) := do
  let [wf,x₀,x₁] ← args 3 w | none
  let f ← circuit wf
  if shape p f && x₀.length == p.inputs && x₁.length == p.inputs then
    some (f,if b then x₁ else x₀)
  else none

theorem parse_valid {p : Params} {b : Bool} {q x : List Bool} {f : Circuit}
    (h : parse p b q = some (f,x)) : IsCircuit p f ∧ IsInput p x := by
  unfold parse at h
  cases he : args 3 q with
  | none => simp [he] at h
  | some ws =>
    rcases ws with _ | ⟨wf,_ | ⟨x₀,_ | ⟨x₁,_ | ws⟩⟩⟩ <;> simp [he] at h
    cases hf : circuit wf with
    | none => simp [hf] at h
    | some g =>
      simp [hf] at h
      cases b <;> simp_all [shape_iff,IsInput] <;> grind

theorem oneShot_eq (p : Params) (ans : Circuit → List Bool → PMF (List Bool)) (b : Bool)
    (op : Fin 1) (q : List Bool) (s : Bool) :
    oneShot p ans b (op,q) s = if s then PMF.pure ([],s) else
      match parse p b q with
      | some (f,x) => (ans f x).map fun c => (c,true)
      | none => PMF.pure ([],s) := by
  cases s <;> try rfl
  unfold oneShot parse
  simp only [Bool.false_eq_true,if_false,args_eq,circuit_eq]
  cases hd : decodeArgs 3 q with
  | none => rfl
  | some ws =>
    rcases ws with _ | ⟨wf,_ | ⟨x₀,_ | ⟨x₁,_ | ws⟩⟩⟩ <;> try rfl
    cases hc : decodeBy encCircuit wf with
    | none => simp [hc]
    | some f =>
      simp [hc,shape_iff,IsInput,and_assoc]
      by_cases hf : IsCircuit p f <;> by_cases hx : x₀.length = p.inputs <;>
        by_cases hy : x₁.length = p.inputs <;>
        simp_all [Bool.and_eq_true,shape_iff]

end Foundations.Yao.OneShotParse
