import Definitions.Def_Foundations_Impl_RSAHashPostInput

/-! # Bounded wire routing for the RSA collision-recovery machine
Each instruction copies one designated input bit or emits a literal. Tuple
frames, residue words, and nested argument frames all use the same compiler.
The instruction stream is linear in the output length and each read scans at
most the public input capacity. -/
namespace Foundations.RSAHashWires
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open NumberKit DHM

abbrev Wire := Sum Bool ℕ
def read (x : List Bool) : Wire → Bool
  | .inl v => v
  | .inr i => hd (x.drop i)

def bit (N : ℕ) : Wire → Prog 9
  | .inl b => .prim (.snoc 1 b)
  | .inr i => .prim (.copy 2 0) ⨾ dropN 2 (min i N) ⨾ .ifBit 2 (.prim (.snoc 1 true)) (.prim (.snoc 1 false))

def emit (N : ℕ) : List Wire → Prog 9
  | [] => .nop 1
  | b::bs => bit N b ⨾ emit N bs

private theorem eval_emit (N : ℕ) (w : List Wire) (s : Store 9) (x : List Bool)
    (h : s 0=x) (hx : x.length≤N) :
    run (emit N w) s 1 = s 1 ++ w.map (read x) := by
  induction w generalizing s with
  | nil => simp [emit,run_nop]
  | cons b bs ih =>
    have trim (i : ℕ) : x.drop (min i N) = x.drop i := by
      by_cases hi : i≤N
      · rw [min_eq_left hi]
      · rw [min_eq_right (by omega),List.drop_eq_nil_iff.mpr hx,List.drop_eq_nil_iff.mpr (by omega)]
    rw [emit,run_seq,ih _ (by cases b <;> simp (config:={decide:=true}) [bit,run_seq,run_prim,Prim.apply,run_dropN,run_ifBit,h] <;> split <;> simp [run_prim,Prim.apply,h])]
    cases b <;> simp (config := {decide:=true}) [bit,run_seq,run_prim,Prim.apply,run_dropN,h,trim,read,run_ifBit,List.append_assoc] <;> split <;> simp_all [run_prim,Prim.apply]

private theorem lf (N : ℕ) : ∀ w, (emit N w).LoopFree
  | [] => trivial
  | .inl _ :: ws => ⟨trivial,lf N ws⟩
  | .inr _ :: ws => ⟨⟨trivial,lf_dropN ..,⟨trivial,trivial⟩⟩,lf N ws⟩

private theorem cf (N : ℕ) : ∀ w, (emit N w).CoinFree
  | [] => rfl
  | .inl _ :: ws => Bool.and_eq_true_iff.mpr ⟨rfl,cf N ws⟩
  | .inr _ :: ws => Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      Bool.and_eq_true_iff.mpr ⟨coinFree_dropN ..,rfl⟩⟩,cf N ws⟩

private theorem steps (N : ℕ) : ∀ w, (emit N w).pcount ≤ (N+6)*w.length+1
  | [] => by simp [emit,nop,pcount]
  | b::bs => by
    have t := steps N bs
    cases b <;> simp only [emit,bit,pcount,DHM.pcount_dropN,List.length_cons,Nat.mul_succ]
    all_goals omega

noncomputable def machine (N : ℕ) (w : List Wire) := (XProg.prog (emit N w)).toMachineB 0 1 N

private theorem wf (N : ℕ) : ∀ w, (emit N w).WF
  | [] => trivial
  | .inl _ :: ws => ⟨trivial,wf N ws⟩
  | .inr _ :: ws => ⟨⟨trivial,wf_dropN ..,trivial,trivial⟩,wf N ws⟩

theorem run_machine (N : ℕ) (w : List Wire) (x : List Bool) (hx : x.length≤N) :
    (machine N w).run x=PMF.pure (w.map (read x)) := by
  rw [machine,XProg.run_toMachineB (.prog (emit N w)) ((wf N w)),
    XProg.law_eq_run_flat_cf (.prog (emit N w)) (cf N w),PMF.pure_map,List.take_of_length_le (by omega)]
  apply congrArg PMF.pure
  change run (emit N w) (inputStore 0 x) 1 = _
  simpa [inputStore] using eval_emit N w (inputStore 0 x) x (by simp [inputStore]) hx

def bound (N M : ℕ) := NaorCommitment.Tapes.compiledBound N ((N+6)*M+1)

theorem cost (N : ℕ) (w : List Wire) (M : ℕ) (h : w.length≤M) : (machine N w).cost≤bound N M := by
  apply (NaorCommitment.Tapes.compile_cost (emit N w) (lf N w) N).trans
  have hc := (steps N w).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) 1)
  unfold bound NaorCommitment.Tapes.compiledBound progClock primTime
  dsimp only
  gcongr

def frame {α : Type} (lit : Bool→α) (s : List α) := (s.flatMap fun b => [lit true,b]) ++ [lit false]

def payload {α : Type} (d : α) : ℕ → List α → List α
  | 0,_ => []
  | n+1,w => (w.drop 1).headD d :: payload d n (w.drop 2)

private theorem payload_map {α β : Type} (f : α→β) (d : α) (N : ℕ) (w : List α) :
    (payload d N w).map f = payload (f d) N (w.map f) := by
  induction N generalizing w with
  | zero => rfl
  | succ n ih =>
    cases w with
    | nil => simp [payload,ih]
    | cons a w => cases w <;> simp [payload,ih]

theorem payload_frame (w rest : List Bool) :
    payload false w.length (MultiTapeTM.frame w ++ rest)=w := by
  induction w with
  | nil => rfl
  | cons a w ih => simpa [Prog.frame_cons,payload] using congrArg (List.cons a) ih

def unpack {α : Type} (d : α) : List ℕ → List α → List (List α)
  | [],_ => []
  | k::ks,w => payload d k w :: unpack d ks (w.drop (2*k+1))

private theorem unpack_map {α β : Type} (f : α→β) (d : α) (ks : List ℕ) (w : List α) :
    (unpack d ks w).map (List.map f) = unpack (f d) ks (w.map f) := by
  induction ks generalizing w with
  | nil => rfl
  | cons k ks ih => simp [unpack,payload_map,ih,List.map_drop]

theorem unpack_encode (ws : List (List Bool)) :
    unpack false (ws.map List.length) (encodeTuple ws)=ws := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    simp only [List.map_cons,encodeTuple_cons,unpack,payload_frame]
    rw [←length_frame a,List.drop_left,ih]

inductive Expr where
  | input
  | literal (w : List Bool)
  | reg (i : ℕ)
  | cat (a b : Expr)
  | framed (a : Expr)
  | take (n : ℕ) (a : Expr)
  | drop (n : ℕ) (a : Expr)
  | payload (n : ℕ) (a : Expr)

def eval {α : Type} (lit : Bool→α) (x : List α) (rs : List (List α)) : Expr → List α
  | .input => x
  | .literal w => w.map lit
  | .reg i => rs[i]?.getD []
  | .cat a b => eval lit x rs a ++ eval lit x rs b
  | .framed a => frame lit (eval lit x rs a)
  | .take n a => (eval lit x rs a).take n
  | .drop n a => (eval lit x rs a).drop n
  | .payload n a => RSAHashWires.payload (lit false) n (eval lit x rs a)

private theorem eval_map {α β : Type} (f : α→β) (lit : Bool→α) (x : List α) (rs : List (List α)) (e : Expr) :
    (eval lit x rs e).map f = eval (f ∘ lit) (x.map f) (rs.map (List.map f)) e := by
  induction e with
  | reg i => simp [eval,List.getElem?_map]; cases rs[i]? <;> rfl
  | framed a ih => simp only [eval,←ih,frame,List.map_append,List.map_flatMap,List.flatMap_map];simp [Function.comp_def]
  | literal w => simp [eval,List.map_map]
  | payload n a ih => simp [eval,payload_map,ih]
  | _ => simp_all [eval,List.map_take,List.map_drop]

def wires (N : ℕ) (ks : List ℕ) (e : Expr) :=
  let x : List Wire := (List.range N).map Sum.inr
  eval Sum.inl x (unpack (.inl false) ks x) e

theorem routing (N : ℕ) (ks : List ℕ) (e : Expr) (x : List Bool) (hx : x.length=N) :
    (machine N (wires N ks e)).run x = PMF.pure (eval id x (unpack false ks x) e) := by
  have emitX : (((List.range N).map Sum.inr).map (read x))=x := by
    apply List.ext_getElem <;> simp [hx]
    intro i hi
    have hi' : i<x.length := by omega
    simp [read,hd,List.head?_drop,List.getElem?_eq_getElem hi']
  rw [run_machine _ _ _ hx.le,wires,eval_map,unpack_map,emitX]
  rfl

def width (N : ℕ) (ks : List ℕ) : Expr→ℕ
  | .input => N
  | .literal w => w.length
  | .reg i => ks[i]?.getD 0
  | .cat a b => width N ks a + width N ks b
  | .framed a => 2*width N ks a+1
  | .take n a => min n (width N ks a)
  | .drop n a => width N ks a - n
  | .payload n _ => n

private theorem frame_len {α} (lit : Bool→α) (w : List α) : (frame lit w).length=2*w.length+1 := by
  induction w with
  | nil => rfl
  | cons b w ih => unfold frame at *;simp at *;omega

private theorem payload_len {α} (d : α) (n : ℕ) (w : List α) : (payload d n w).length=n := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => simp [payload,ih]

private theorem unpack_len {α} (d : α) (ks : List ℕ) (x : List α) :
    (unpack d ks x).map List.length=ks := by
  induction ks generalizing x with
  | nil => rfl
  | cons k ks ih => simp [unpack,payload_len,ih]

theorem eval_len {α} (lit : Bool→α) (x : List α) (rs : List (List α)) (e : Expr) :
    (eval lit x rs e).length=width x.length (rs.map List.length) e := by
  induction e with
  | reg i => simp only [eval,width,List.getElem?_map];cases rs[i]? <;> rfl
  | _ => simp_all [width,eval,frame_len,payload_len]

theorem wires_len (N : ℕ) (ks : List ℕ) (e : Expr) : (wires N ks e).length=width N ks e := by
  simp [wires,eval_len,unpack_len]

def tuple : List Expr → Expr
  | [] => .literal []
  | e::es => .cat (.framed e) (tuple es)

theorem frame_id (x : List Bool) : frame id x=MultiTapeTM.frame x := by
  induction x with
  | nil => rfl
  | cons b x h => simpa [frame,Prog.frame_cons] using congrArg (fun z => true::b::z) h

@[simp] theorem eval_tuple (x : List Bool) (rs : List (List Bool)) (es : List Expr) :
    eval id x rs (tuple es)=encodeTuple (es.map (eval id x rs)) := by
  induction es with
  | nil => rfl
  | cons a es ih => simp [tuple,eval,frame_id,ih,Prog.encodeTuple_cons]

def rawFields : List ℕ → Expr → List Expr
  | [],_ => []
  | k::ks,s => .take k s :: rawFields ks (.drop k s)

theorem raw_fields (x : List Bool) (rs ws : List (List Bool)) (s : Expr)
    (h : eval id x rs s=ws.flatten) :
    (rawFields (ws.map List.length) s).map (eval id x rs)=ws := by
  induction ws generalizing s with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatten_cons] at h
    simp only [List.map_cons,rawFields,eval,h,List.take_left,List.cons.injEq,true_and]
    apply ih
    simp [eval,h]

end Foundations.RSAHashWires
