import Definitions.Def_Foundations_IDHostSelect
/-! # Compiling host packet expressions with uniform cost
Each wire runs on a common input encoding and stores its output on tape.
Sequential composition charges both machines. Pairing copies the input
and retains the first result while evaluating the second. -/
namespace Foundations.IDHostCircuit
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing.MultiTapeTM
open MerkleBounds ShamirRoot GGMHM ElGamalM GlueP Yao.PrepWriter Cascade.PacketRoute
abbrev W := List Bool
structure Input (I : Type) (z : I → ℕ) where
  D : I → Type
  word : (i : I) → D i → W
  cap : I → ℕ
  fits : ∀ i x,(word i x).length≤cap i
  poly : Poly z cap
structure Wire {I : Type} {z : I → ℕ} (a : Input I z) where
  value : (i : I) → a.D i → W
  gate : I → Stage
  run : ∀ i x,(gate i).M.run (a.word i x)=PMF.pure (value i x)
  cost : Poly z (fun i => (gate i).bound)
variable {I : Type} {z : I → ℕ} {a : Input I z}
theorem Wire.fits (u : Wire a) (i : I) (x : a.D i) : (u.value i x).length≤(u.gate i).bound :=
  IDHostPacket.size_of_support (u.gate i) (a.word i x) (u.value i x) (by rw [u.run];simp)
noncomputable def root (a : Input I z) : Wire a where
  value := a.word
  gate := fun i => ⟨pM (.prim (.copy 41 0)) (a.cap i),_,cost_pM_le _ (show (Prog.prim (.copy (41:Fin 42) 0)).LoopFree from trivial) _⟩
  run := by intro i x;rw [run_pM_law _ (show (Prog.prim (.copy (41:Fin 42) 0)).LoopFree from trivial) _ _ (a.fits ..),law_prim,PMF.pure_map];simp [run_prim,Prim.apply,inputStore]
  cost := (const KM).mul (((a.poly.add (const 1)).add (const 1)).pow 2)
noncomputable def Wire.feed (u : Wire a) (g : I → Stage) (f : (i : I) → a.D i → W)
    (law : ∀ i x,(g i).M.run (u.value i x)=PMF.pure (f i x))
    (size : Poly z (fun i => (g i).bound)) : Wire a where
  value := f
  gate := fun i => ShamirRoot.seq (u.gate i) (g i)
  run := fun i x => (followed _ _ _ _ (u.run i x)).trans (law i x)
  cost := ((const 500000).mul u.cost).mul size
noncomputable def Wire.part (u : Wire a) (head : Bool) : Wire a :=
  u.feed (fun i => IDHostPacket.part head (u.gate i).bound)
    (fun i x => if head then unframe (u.value i x) else dropFrame (u.value i x))
    (fun i x => IDHostPacket.part_run head _ _ (u.fits i x)) (by
      have h := u.cost
      cases head <;> simp only [IDHostPacket.part,IDHostPacket.partP,pcount,pcount_rdN,Bool.false_eq_true,ite_false,ite_true,Prog.nop]
      all_goals repeat' first | with_reducible assumption | with_reducible exact const _ | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow)
noncomputable def Wire.atField (u : Wire a) : ℕ → Wire a
  | 0 => u.part true
  | n+1 => (u.part false).atField n
private theorem pair_cost (u v : Wire a) : Poly z (fun i => (IDHostPacket.pair (a.cap i) (u.gate i) (v.gate i)).bound) := by
  have n := a.poly
  have f := u.cost
  have g := v.cost
  have L : Poly z (fun i => IDHostPacket.span (a.cap i) (u.gate i) (v.gate i)) := by
    unfold IDHostPacket.span
    exact (const 10).mul (((n.add f).add g).add (const 1))
  simp only [IDHostPacket.pair,ShamirRoot.seq,first,IDHostPacket.dup,IDHostPacket.dupP,pcount,pcount_frmL,
    IDHostPacket.swap,route,tuple,cat,framed,lit,field,slice,Carry.onFirstFactor,List.length_cons,List.length_nil]
  repeat' first | with_reducible assumption | with_reducible exact const _ | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow
noncomputable def Wire.pair (u v : Wire a) : Wire a where
  value := fun i x => encodeTuple [u.value i x,v.value i x]
  gate := fun i => IDHostPacket.pair (a.cap i) (u.gate i) (v.gate i)
  run := by intro i x;rw [IDHostPacket.pair_run _ _ _ _ (a.fits ..),u.run,PMF.pure_bind,v.run,PMF.pure_map]
  cost := pair_cost u v
noncomputable def glue (n : ℕ) := route n [1,2] (cat (field n 1) (field n 2))
noncomputable def Wire.cat (u v : Wire a) : Wire a :=
  (u.pair v).feed (fun i => glue ((u.pair v).gate i).bound) (fun i x => u.value i x++v.value i x)
    (by
      intro i x
      have e := (u.pair v).fits i x
      change (encodeTuple [u.value i x,v.value i x]).length≤_ at e
      have h1 := (field_len _ _ (List.mem_cons_self ..)).trans e
      have h2 := (field_len _ _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))).trans e
      change (glue _).M.run (encodeTuple [u.value i x,v.value i x])=_
      rw [glue,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl e]
      simp [Yao.PrepWriter.cat,field,slice,env,port,ld,updApp,List.take_of_length_le,h1,h2])
    (by have h := (u.pair v).cost
        simp only [glue,route,Yao.PrepWriter.cat,field,slice,List.length_cons,List.length_nil]
        repeat' first | with_reducible assumption | with_reducible exact const _ | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow)
end Foundations.IDHostCircuit
