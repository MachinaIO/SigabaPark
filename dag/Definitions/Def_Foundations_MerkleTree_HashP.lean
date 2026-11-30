import Definitions.Def_Foundations_Merkle_WrapperP
import Definitions.Def_Foundations_MerkleTree_LoopHP

/-! # Merkle tree hash finalization by tape projection
The stack machine already returns a canonical four-field output. The hash
finalizer projects its second field with a bounded parser.
-/
namespace Foundations.MerkleTree.MTP
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open GGMHM GlueP MerkleDamgard.MDL MTS MTL MTQ MTI

def stackField : Prog 42 := .prim (.copy 41 2)
noncomputable def finHMP (n : ℕ) : Machine := parseM [1,2,3,4] stackField (n+1) n

theorem run_finHMP (n : ℕ) (a b c d : List Bool) (hn : (encodeTuple [a,b,c,d]).length ≤ n) :
    (finHMP n).run (encodeTuple [a,b,c,d]) = PMF.pure b := by
  rw [finHMP,run_parseM _ (by unfold Reserved; decide) _ (by trivial) (by rfl) _ _ _ rfl _ hn]
  · simp [stackField,run_prim,Prim.apply,ld,updApp,Function.update_apply]
  · intro x hx
    simp only [encodeTuple_cons,encodeTuple_nil,List.length_append,Prog.length_frame,List.length_nil] at hn
    simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> omega

theorem deterministic_finHMP (n : ℕ) : (finHMP n).Deterministic := by
  apply Kit.deterministic_machineC (.prog (parseP [1,2,3,4] stackField (n+1)))
  change (parseP [1,2,3,4] stackField (n+1)).CoinFree
  have h := cf_rdL (0 : Fin 42) 39 (n+1) [1,2,3,4]
  simp only [Prog.CoinFree] at *
  simp [parseP,stackField,Prog.coinFreeB,h]

theorem cost_finHMP (n : ℕ) : (finHMP n).cost ≤ KM*(33*n+44)^2 := by
  apply (cost_parseM_le [1,2,3,4] (by exact (show stackField.LoopFree by trivial)) _ _).trans
  apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
  simp [stackField,pcount]; omega

variable (q : Params) (k secBits : ℕ)

noncomputable def hMP (Mh : Machine) (T : ℕ) : Machine :=
  (prepHM q secBits T).andThenLin ((loopI q k Mh T 0).andThenLin (finHMP (outB 0 (wmQ q) (nT q))))

theorem deterministic_hMP (Mh : Machine) (hMh : Mh.Deterministic) (T : ℕ) :
    (hMP q k secBits Mh T).Deterministic :=
  Carry.deterministic_andThenLin _ _ (XProg.deterministic_toMachineT _ (coinFree_progH _) _ _ _)
    (Carry.deterministic_andThenLin _ _ (deterministic_loopM _ hMh _ _ _ _ _)
      (deterministic_finHMP _))

variable (Mh : Machine) (F : List Bool → List Bool) (l : List Bool) (Tt : ℕ)
  (hF : ∀ z, okL q.itemLen q.digestLen z = true →
    ∀ w ∈ (Mh.run (encodeTuple [hPw q k, l, z])).support, w = MultiTapeTM.frame (F z))
  (hFl : ∀ z, okL q.itemLen q.digestLen z = true → (F z).length = q.digestLen)
  (hl : l.length ≤ Tt)
  (T : List (List Bool)) (hT : T.length = 2 ^ q.depth) (hTx : ∀ x ∈ T, x.length = q.itemLen)

include hF hFl hl hT hTx in
/-- **The law of `H`**: the Merkle tree hash. -/
theorem run_hMP :
    (hMP q k secBits Mh Tt).run (encodeTuple [adsPw q secBits, l, encodeTuple T]) =
      PMF.pure (encodeTuple [root F q.depth T]) := by
  have h1 := length_encT_le q T hT hTx
  obtain ⟨hr, ho⟩ := run_loopI q k Mh F l Tt hF hFl hl T hT hTx 0 [] le_rfl
  rw [hMP, Machine.run_andThenLin, prepHM, run_toMachineT_pure (wf_progH _) (coinFree_progH _) _ _
    (by simp only [Prog.encodeTuple_cons, Prog.encodeTuple_nil, List.length_append,
      Prog.length_frame, List.length_nil, nPH]; omega), run_progH, x0W_eq', PMF.pure_bind,
    Machine.run_andThenLin, hr, PMF.pure_bind, run_finHMP _ _ _ _ _ ho]

end Foundations.MerkleTree.MTP
