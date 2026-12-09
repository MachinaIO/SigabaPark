import Definitions.Def_Foundations_Yao_QueryBytes
import Definitions.Def_Foundations_Yao_OneShotSeed

/-! An explicit streaming validator for the complete adversarial one-shot
query grammar. All field counts and both wire bounds are checked. -/
namespace Foundations.Yao.QueryGuard
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Garbling QueryGrammar
open QueryBytes (cell mark index)

def fixed (w : Word) : Prog 42 := w.foldr (fun b rest => bit b ⨾ rest) (nop 0)

theorem fixed_ok (w : Word) : Good (fixed w) (· = w) := by
  induction w with
  | nil => exact empty
  | cons a w ih =>
    apply equivLang (seq (read_bit a) ih)
    intro z; simp [join]

def idx (d cap : ℕ) := ones (2^d-1) ⨾ count (2^(d+1)-1) cap

theorem idx_ok (d cap : ℕ) : Good (idx d cap) (fun w => ∃ a ≤ cap, w = index d a) := by
  have h : 0 < 2^(d+1) := by positivity
  have h' : 2^(d+1)-1+1 = 2^(d+1) := by omega
  have he (a : ℕ) : List.replicate (2^d-1) true ++ gap (2^(d+1)-1) a = index d a := by
    simp only [gap,index,h',← List.append_assoc,← List.replicate_add]
    rw [Nat.add_comm]
  apply equivLang (seq (read_ones _) (read_count (2^(d+1)-1) cap))
  intro w
  constructor
  · rintro ⟨_,_,rfl,⟨a,ha,rfl⟩,rfl⟩; exact ⟨a,ha,he _⟩
  · rintro ⟨a,ha,rfl⟩; exact ⟨_,_,rfl,⟨a,ha,rfl⟩,(he a).symm⟩

def gates (p : Params) := iter (0 : Fin 42) (idx 3 (nW p-1) ⨾ idx 2 (nW p-1)) p.gates
def outs (p : Params) := iter (0 : Fin 42) (idx 2 (nW p-1)) p.outputs
def inputs (p : Params) := iter (0 : Fin 42) (bit true ⨾ any) p.inputs ⨾ fixed (mark 0)

theorem gate_ok (p : Params) : Good (idx 3 (nW p-1) ⨾ idx 2 (nW p-1))
    (fun w => ∃ g : ℕ × ℕ, (g.1 < nW p ∧ g.2 < nW p) ∧ w = QueryBytes.gate g) := by
  apply equivLang (seq (idx_ok 3 (nW p-1)) (idx_ok 2 (nW p-1)))
  have hw : 0 < nW p := by unfold nW; omega
  intro w
  constructor
  · rintro ⟨_,_,⟨a,ha,rfl⟩,⟨b,hb,rfl⟩,rfl⟩; exact ⟨(a,b),⟨by simpa using (show a < nW p by omega),by simpa using (show b < nW p by omega)⟩,rfl⟩
  · rintro ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩; exact ⟨_,_,⟨a,by omega,rfl⟩,⟨b,by omega,rfl⟩,rfl⟩

theorem inputs_ok (p : Params) : Good (inputs p) (fun w => ∃ x, IsInput p x ∧ w = QueryBytes.input x) := by
  have hc : Good (bit true ⨾ any) (fun w => ∃ b : Bool, True ∧ w = cell 1 b) := by
    apply equivLang (seq (read_bit true) read_any)
    intro w; simp [join,cell]
  apply equivLang (seq (repeat_read hc p.inputs) (fixed_ok _))
  intro w; simp [join,IsInput,QueryBytes.input,QueryBytes.enc]

def fields (p : Params) := gates p ⨾ fixed (mark 1) ⨾ outs p ⨾ fixed (mark 1) ⨾ fixed (mark 0)
def core (p : Params) := fields p ⨾ inputs p ⨾ inputs p

theorem fields_ok (p : Params) : Good (fields p)
    (fun w => ∃ f : Circuit, IsCircuit p f ∧ w = QueryBytes.body f) := by
  have hw : 0 < nW p := by unfold nW; omega
  have ho : Good (idx 2 (nW p-1)) (fun w => ∃ o, o < nW p ∧ w = index 2 o) := by
    apply equivLang (idx_ok 2 (nW p-1))
    intro w; simp only [show ∀ o, o ≤ nW p-1 ↔ o < nW p by intro o; omega]
  apply equivLang (seq (repeat_read (gate_ok p) p.gates) (seq (fixed_ok _)
    (seq (repeat_read ho p.outputs) (seq (fixed_ok _) (fixed_ok _)))))
  intro w
  constructor
  · rintro ⟨_,_,⟨gs,hg,hv,rfl⟩,⟨_,_,rfl,⟨_,_,⟨os,ho,hu,rfl⟩,⟨_,_,rfl,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩
    exact ⟨⟨gs,os⟩,⟨hg,hv,ho,hu⟩,by simp [QueryBytes.body,List.append_assoc]⟩
  · rintro ⟨f,⟨hg,hv,ho,hu⟩,rfl⟩
    exact ⟨_,_,⟨f.gates,hg,hv,rfl⟩,⟨_,_,rfl,⟨_,_,⟨f.outs,ho,hu,rfl⟩,⟨_,_,rfl,rfl,rfl⟩,rfl⟩,rfl⟩,
      by simp [QueryBytes.body,List.append_assoc]⟩

theorem core_ok (p : Params) : Good (core p) (fun w =>
    ∃ f x y, IsCircuit p f ∧ IsInput p x ∧ IsInput p y ∧ w = encodeTuple [encCircuit f,x,y]) := by
  apply equivLang (seq (fields_ok p) (seq (inputs_ok p) (inputs_ok p)))
  intro w
  constructor
  · rintro ⟨_,_,⟨f,hf,rfl⟩,⟨_,_,⟨x,hx,rfl⟩,⟨y,hy,rfl⟩,rfl⟩,rfl⟩
    exact ⟨f,x,y,hf,hx,hy,(List.append_assoc ..).symm.trans (QueryBytes.query ..).symm⟩
  · rintro ⟨f,x,y,hf,hx,hy,rfl⟩
    exact ⟨_,_,⟨f,hf,rfl⟩,⟨_,_,⟨x,hx,rfl⟩,⟨y,hy,rfl⟩,rfl⟩,(QueryBytes.query ..).trans (List.append_assoc ..)⟩

end Foundations.Yao.QueryGuard
