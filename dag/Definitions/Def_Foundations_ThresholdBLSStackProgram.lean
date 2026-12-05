import Definitions.Def_Foundations_ThresholdBLSStackTape

/-! A fixed sequence of saved-field calls, with run and cost composition
independent of the dimensions selected at runtime. -/
namespace Foundations.ThresholdBLSStackProgram
open SigabaNeo SigabaNeo.Tape.Prog Cslib ShamirRoot MerkleBounds ThresholdBLSBudgetRules ThresholdBLSStackTape
structure Cmd (ι : Type) where
  input : ι → Term
  stage : ι → ℕ → Stage
def Valid {ι : Type} (c : Cmd ι) (i : ι) (s : State) (y : Word) : Prop :=
  ∀ L,((c.input i).value s).length≤L → ((c.stage i L).M.run ((c.input i).value s))=PMF.pure y
inductive Steps {ι : Type} (i : ι) : List (Cmd ι) → State → State → Prop where
  | nil (s) : Steps i [] s s
  | cons {cs c s t y} (ok : Valid c i s y) (next : Steps i cs (push y s) t) : Steps i (c::cs) s t

noncomputable def compile {ι : Type} (i : ι) (out : Term) : List (Cmd ι) → ℕ → Stage
  | [],B => project B out
  | c::cs,B => Cascade.PacketChain.chain (call B (c.input i) (c.stage i)) (compile i out cs)
theorem run {ι : Type} (i : ι) (out : Term) (cs : List (Cmd ι)) (s t : State) (h : Steps i cs s t) (B : ℕ)
    (hb : (store s).length≤B) : ((compile i out cs B).M.run (store s))=PMF.pure (out.value t) := by
  induction h generalizing B with
  | nil _ => exact project_run B out _ hb
  | @cons cs c s t y ok _ ih =>
    apply Cascade.PacketChain.pure_chain _ _ _ _ (call_pure B _ _ s y hb (fun L hL =>
      ok L ((Cascade.PacketRoute.field_len _ _ (.head _)).trans hL)))
    exact fun fit => ih _ fit

def Bounded {ι : Type} (z : ι → ℕ) (c : Cmd ι) : Prop :=
  Poly z (fun i => (c.input i).weight) ∧ ∀ b : ι → ℕ,Poly z b → Poly z (fun i => (c.stage i (b i)).bound)
theorem cost {ι : Type} (z b : ι → ℕ) (out : Term) (cs : List (Cmd ι)) (h : ∀ c∈cs,Bounded z c) (hb : Poly z b) :
    Poly z (fun i => (compile i out cs (b i)).bound) := by
  induction cs generalizing b with
  | nil => exact project_cost b _ hb (MerkleBounds.const out.weight)
  | cons c cs ih =>
    apply series (call_cost b c.input c.stage hb (h c (.head _)).1 (h c (.head _)).2)
    exact fun L hL => ih L (fun c hc => h c (.tail _ hc)) hL

theorem read_cost {ι : Type} {z : ι → ℕ} {n : ℕ} (hn : n≤30) (r : Fin n) (b : ι → ℕ) (hb : Poly z b) :
    Poly z (fun i => (readField hn r (b i)).bound) := by
  simp [readField,Cascade.PacketRoute.route,Cascade.PacketRoute.field,Yao.PrepWriter.slice]
  with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
theorem init_cost {ι : Type} {z : ι → ℕ} (b : ι → ℕ) (hb : Poly z b) :
    Poly z (fun i => (init (b i)).bound) := by
  unfold init Cascade.PacketRoute.route
  change Poly z (fun i => GGMHM.KM*(b i+2*(8*(b i+1)+2)+2*((2*(0+6*b i+5)+1)+
    ((2*(0+6*b i+5)+1)+(Yao.PrepWriter.tuple (List.replicate 28 (Yao.PrepWriter.lit []))).bound))+2)^2)
  with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
end Foundations.ThresholdBLSStackProgram
