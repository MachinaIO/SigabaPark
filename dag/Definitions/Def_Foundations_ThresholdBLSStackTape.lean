import Definitions.Def_Foundations_ThresholdBLSBudgetRules

/-! Compile the fixed packet operations used to assemble the adaptive signer.
A call evaluates a word expression on the saved fields, runs one clocked
component on that word, and saves its output with the retained fields. -/
namespace Foundations.ThresholdBLSStackTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP
open Yao.PrepWriter Cascade.PacketRoute ShamirRoot
abbrev Word := List Bool

private theorem updOutside {k : ℕ} (s : Store k) (rs : List (Fin k)) (ws : List Word) (r : Fin k)
    (h : r∉rs) : updApp s rs ws r=s r := by
  induction rs generalizing s ws with
  | nil => rfl
  | cons a rs ih =>
    cases ws with
    | nil => rfl
    | cons w ws =>
      rw [updApp,ih _ _ (fun hm => h (.tail _ hm)),Function.update_of_ne (show r≠a by intro e;subst r;exact h (.head _))]

private theorem updGet {n k : ℕ} (s : Store k) (r : Fin n → Fin k) (inj : Function.Injective r)
    (v : Fin n → Word) (i : Fin n) :
    updApp s (List.ofFn r) (List.ofFn v) (r i)=s (r i)++v i := by
  induction n generalizing s with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,updApp]
    induction i using Fin.cases with
    | zero =>
      rw [updOutside,Function.update_self]
      intro h
      obtain ⟨j,e⟩ := List.mem_ofFn.mp h
      exact Fin.succ_ne_zero j (inj e)
    | succ j =>
      have h := ih (Function.update s (r 0) (s (r 0)++v 0)) (fun j => r j.succ)
        (inj.comp (Fin.succ_injective _)) (fun j => v j.succ) j
      simpa [Function.update_of_ne (fun e : r j.succ=r 0 => Fin.succ_ne_zero j (inj e))] using h

abbrev Slot := Fin 30
abbrev State := Slot → Word
def reg (i : Slot) : Fin 40 := ⟨i.val+1,by omega⟩
def inputs := List.ofFn (fun i : Slot => port (reg i))
def store (s : State) := encodeTuple (List.ofFn s)
def push (x : Word) (s : State) : State := Fin.cons x (fun j => s j.castSucc)
def rest (s : State) := List.ofFn (fun j : Fin 29 => s j.castSucc)
theorem pushed (x : Word) (s : State) : store (push x s)=encodeTuple (x::rest s) := by
  simp [store,push,rest,List.ofFn_succ]
theorem loaded (s : State) (i : Slot) : env (ld inputs (List.ofFn s)) (reg i)=s i := by
  have inj : Function.Injective (fun j : Slot => port (reg j)) := by
    intro a b h
    apply Fin.ext
    have := congrArg Fin.val h
    simp [reg,port] at this
    exact this
  exact updGet (fun _ => []) _ inj s i

inductive Term where
  | lit (x : Word)
  | get (i : Slot)
  | cat (a b : Term)
  | frame (a : Term)
def Term.value : Term → State → Word
  | .lit x,_ => x
  | .get i,s => s i
  | .cat a b,s => a.value s++b.value s
  | .frame a,s => MultiTapeTM.frame (a.value s)
def Term.writer (B : ℕ) : Term → Writer
  | .lit x => Yao.PrepWriter.lit x
  | .get i => field B (reg i)
  | .cat a b => Yao.PrepWriter.cat (writer B a) (writer B b)
  | .frame a => framed (writer B a)
def Term.weight : Term → ℕ
  | .lit x => x.length+1
  | .get _ => 6
  | .cat a b => a.weight+b.weight
  | .frame a => 2*a.weight+1
def fields : List Term → Term
  | [] => .lit []
  | x::xs => .cat (.frame x) (fields xs)
theorem value_fields (xs : List Term) (s : State) :
    (fields xs).value s=encodeTuple (xs.map (fun x => x.value s)) := by
  induction xs <;> simp [fields,Term.value,encodeTuple_cons,encodeTuple_nil, *]
theorem eval (x : Term) (s : State) (B : ℕ) (hb : (store s).length≤B) :
    (x.writer B).value (env (ld inputs (List.ofFn s)))=x.value s := by
  induction x with
  | lit x => rfl
  | get i =>
    have cap := (field_len (List.ofFn s) (s i) (List.mem_ofFn.mpr ⟨i,rfl⟩)).trans hb
    change ((env (ld inputs (List.ofFn s)) (reg i)).drop 0).take B = s i
    rw [loaded,List.drop_zero,List.take_of_length_le cap]
  | cat a b ha hb => exact congrArg₂ List.append ha hb
  | frame a ha => exact congrArg MultiTapeTM.frame ha
theorem weight (x : Term) (B : ℕ) : (x.writer B).bound≤(B+1)*x.weight := by
  induction x with
  | lit x => change x.length+1≤(B+1)*(x.length+1);nlinarith
  | get i => simp [Term.writer,Term.weight,field,slice];omega
  | cat a b ha hb =>
    change _+_≤(B+1)*(a.weight+b.weight)
    rw [Nat.mul_add];exact Nat.add_le_add ha hb
  | frame a h =>
    change 2*(_)+1≤(B+1)*(2*a.weight+1)
    nlinarith
noncomputable def project (B : ℕ) (x : Term) := Cascade.PacketRoute.route B inputs (x.writer B)
theorem project_run (B : ℕ) (x : Term) (s : State) (hb : (store s).length≤B) :
    (project B x).M.run (store s)=PMF.pure (x.value s) := by
  rw [project,store,Cascade.PacketRoute.route_run _ _ _ _ (by unfold Reserved inputs;decide)
    (by decide) (by decide) (by simp [inputs]) hb,eval x s B hb]

def args (x : Term) := fields (x::List.ofFn (fun j : Fin 29 => Term.get j.castSucc))
theorem args_value (x : Term) (s : State) : (args x).value s=encodeTuple (x.value s::rest s) := by
  simp [args,value_fields,rest,List.map_ofFn,Function.comp_def,Term.value]
noncomputable def call (B : ℕ) (x : Term) (m : ℕ → Stage) :=
  Cascade.PacketChain.chain (project B (args x)) (fun L => first L (m L))
theorem call_run {α : Type} (B : ℕ) (x : Term) (m : ℕ → Stage) (s : State) (μ : PMF α) (out : α → Word)
    (hb : (store s).length≤B) (run : ∀ L,(encodeTuple (x.value s::rest s)).length≤L →
      (m L).M.run (x.value s)=μ.map out) :
    (call B x m).M.run (store s)=μ.map (fun a => store (push (out a) s)) := by
  apply Cascade.PacketChain.pure_chain _ _ _ _ ((project_run B (args x) s hb).trans (congrArg PMF.pure (args_value x s)))
  intro fit
  rw [first_run _ _ _ _ fit,run _ fit,PMF.map_comp]
  congr 1

theorem call_pure (B : ℕ) (x : Term) (m : ℕ → Stage) (s : State) (y : Word)
    (hb : (store s).length≤B) (run : ∀ L,(encodeTuple (x.value s::rest s)).length≤L →
      (m L).M.run (x.value s)=PMF.pure y) :
    (call B x m).M.run (store s)=PMF.pure (store (push y s)) := by
  simpa using call_run B x m s (PMF.pure y) id hb (by simpa using run)

def seed (raw pk : Word) : State := Fin.cons raw (Fin.cons pk (fun _ => []))
noncomputable def init (B : ℕ) := Cascade.PacketRoute.route B [1,2] (Yao.PrepWriter.tuple
  ([field B 1,field B 2]++List.replicate 28 (Yao.PrepWriter.lit [])))
theorem init_run (B : ℕ) (raw pk : Word) (h : (encodeTuple [raw,pk]).length≤B) :
    (init B).M.run (encodeTuple [raw,pk])=PMF.pure (store (seed raw pk)) := by
  rw [init,Cascade.PacketRoute.route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have hr := (field_len [raw,pk] raw (by simp)).trans h
  have hp := (field_len [raw,pk] pk (by simp)).trans h
  simp (config:={decide:=true}) [Yao.PrepWriter.value_tuple,store,seed,List.ofFn_succ,List.ofFn_const,
    field,slice,env,port,ld,updApp,Function.update_apply,List.take_of_length_le hr,List.take_of_length_le hp,
    Yao.PrepWriter.lit]

def readPort {n : ℕ} (hn : n≤30) (i : Fin n) : Fin 40 := reg (Fin.castLE hn i)
noncomputable def readField {n : ℕ} (hn : n≤30) (r : Fin n) (B : ℕ) :=
  Cascade.PacketRoute.route B (List.ofFn fun i => port (readPort hn i)) (field B (readPort hn r))
theorem read_run {n : ℕ} (hn : n≤30) (r : Fin n) (B : ℕ) (v : Fin n → Word)
    (h : (encodeTuple (List.ofFn v)).length≤B) :
    (readField hn r B).M.run (encodeTuple (List.ofFn v))=PMF.pure (v r) := by
  let f := fun i => port (readPort hn i)
  have inj : Function.Injective f := by
    intro a b eq
    apply Fin.ext
    simpa [f,readPort,port,reg] using congrArg Fin.val eq
  have small (i : Fin n) : 0<(f i).val ∧ (f i).val≤30 := by dsimp [f,readPort,reg,port];omega
  have no (t : Fin 42) (bad : t.val=0 ∨ 30<t.val) : t∉List.ofFn f := by
    intro mem
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp mem
    have := small j
    omega
  have res : Reserved (List.ofFn f) := ⟨List.nodup_ofFn.mpr inj,no 0 (by decide),no 37 (by decide),no 38 (by decide),no 39 (by decide)⟩
  rw [readField,Cascade.PacketRoute.route_run _ _ _ _ res (no 40 (by decide)) (no 41 (by decide)) (by simp) h]
  change PMF.pure (((ld (List.ofFn f) (List.ofFn v) (f r)).drop 0).take B)=_
  have got : ld (List.ofFn f) (List.ofFn v) (f r)=v r := updGet (fun _ => []) f inj v r
  rw [got,List.drop_zero,List.take_of_length_le ((field_len _ _ (List.mem_ofFn.mpr ⟨r,rfl⟩)).trans h)]

open MerkleBounds
theorem project_cost {ι : Type} {z : ι → ℕ} (b : ι → ℕ) (x : ι → Term) (hb : Poly z b)
    (hx : Poly z (fun i => (x i).weight)) : Poly z (fun i => (project (b i) (x i)).bound) := by
  have hw := ((hb.add (MerkleBounds.const 1)).mul hx).of_le (fun i => weight (x i) (b i))
  unfold project Cascade.PacketRoute.route
  dsimp only
  with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
theorem call_cost {ι : Type} {z : ι → ℕ} (b : ι → ℕ) (x : ι → Term) (m : ι → ℕ → Stage) (hb : Poly z b)
    (hx : Poly z (fun i => (x i).weight))
    (hm : ∀ L : ι → ℕ, Poly z L → Poly z (fun i => (m i (L i)).bound)) :
    Poly z (fun i => (call (b i) (x i) (m i)).bound) := by
  have cap := project_cost b (fun i => args (x i)) hb
    ((((MerkleBounds.const 2).mul hx).add (MerkleBounds.const 1)).add (MerkleBounds.const (fields (List.ofFn (fun j : Fin 29 => Term.get j.castSucc))).weight))
  exact ThresholdBLSBudgetRules.series cap (fun L hL => GQExtractCost.carry hL (hm L hL))
end Foundations.ThresholdBLSStackTape
