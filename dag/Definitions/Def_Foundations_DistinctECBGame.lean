import Definitions.Def_Foundations_DistinctECBMachine

/-! The one-shot game of Theorem 4.1 with length at most L. Queries use the
usual two framed plaintext strings. The parser checks both messages for
repeated blocks and accepts only matching block counts. -/
namespace Foundations.DistinctECB.Game
open Cslib SigabaNeo PRFOutputBlocks

/-- A candidate list of n-bit blocks, verified by re-encoding below. -/
def split (n : ℕ) : ℕ → List Bool → List (BitString n)
  | 0, _ => []
  | t+1, m => PRF.wordFun n (m.take n) :: split n t (m.drop n)

def blocks (n : ℕ) (m : List Bool) := split n (m.length/n) m

theorem split_flat (n : ℕ) (xs : List (BitString n)) :
    split n xs.length (xs.map PRF.funWord).flatten = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons,List.map_cons,List.flatten_cons,split]
    have hx : (PRF.funWord x).length = n := PRF.funWord_length _
    have ht := List.take_left (l₁ := PRF.funWord x) (l₂ := (xs.map PRF.funWord).flatten)
    have hd := List.drop_left (l₁ := PRF.funWord x) (l₂ := (xs.map PRF.funWord).flatten)
    rw [hx] at ht hd
    rw [ht,hd,PRF.wordFun_funWord,ih]

theorem blocks_flat (n : ℕ) (hn : 0 < n) (xs : List (BitString n)) :
    blocks n (xs.map PRF.funWord).flatten = xs := by
  have hl : (xs.map PRF.funWord).flatten.length = xs.length*n := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih,PRF.funWord_length,Nat.add_mul,Nat.add_comm]
  rw [blocks,hl,Nat.mul_div_cancel _ hn,split_flat]

def checkList (n L : ℕ) (m : List Bool) (xs : List (BitString n)) : Option (Σ t, Fin t ↪ BitString n) :=
  if h : xs.Nodup then
    let e : Fin xs.length ↪ BitString n := ⟨xs.get, (List.nodup_iff_injective_get.mp h)⟩
    if xs.length ≤ L ∧ (points e).flatten = m then some ⟨_,e⟩ else none
  else none

def check (n L : ℕ) (m : List Bool) := checkList n L m (blocks n m)

structure Pair (n : ℕ) where
  count : ℕ
  left : Fin count ↪ BitString n
  right : Fin count ↪ BitString n

noncomputable def parse (n L : ℕ) (w : List Bool) : Option (Pair n) := do
  let some [m₀,m₁] := decodeArgs 2 w | none
  let ⟨t,e⟩ ← check n L m₀
  let ⟨u,f⟩ ← check n L m₁
  if h : u = t then return ⟨t,e,h ▸ f⟩ else none

def select {n : ℕ} (z : Pair n) (b : Bool) := if b then z.right else z.left

noncomputable def oracle {n : ℕ} (L : ℕ)
    (reply : (z : Pair n) → Bool → PMF (List Bool)) (b : Bool) :
    Fin 1 × List Bool → StateT Bool PMF (List Bool) := fun query done =>
  if done then PMF.pure ([],true) else
    match parse n L query.2 with
    | none => PMF.pure ([],false)
    | some z => (reply z b).map fun c => (c,true)

def publicParams (s : ℕ) (p : BlockCipher.Params) (L : ℕ) : Cipher.Params :=
  ⟨s,p.keyLen,(Finset.range (L+1)).image (·*p.blockLen)⟩

noncomputable def idealExp (s : ℕ) (p : BlockCipher.Params) (L : ℕ) (b : Bool) (A : Machine 1) :=
  (Probability.PMF.uniformOfFintype (Equiv.Perm (BitString p.blockLen))).bind fun π =>
    A.runWith (oracle L (fun z d => PMF.pure (bytes (select z d) π)) b)
      (Cipher.paramsWord (publicParams s p L)) false

theorem equal_ideal (s : ℕ) (p : BlockCipher.Params) (L : ℕ) (A : Machine 1) :
    idealExp s p L false A = idealExp s p L true A := by
  unfold idealExp Machine.runWith
  refine OneShot.bind_runWith_oneShot _ (fun b π => oracle L
    (fun z d => PMF.pure (bytes (select z d) π)) b) (fun b π q => by simp [oracle]) ?_ _
  intro q
  cases h : parse p.blockLen L q.2 with
  | none => exact Or.inl fun b π => by simp [oracle,h]
  | some z =>
    refine Or.inr ⟨fun b π => PMF.pure (bytes (select z b) π),fun b π => by simp [oracle,h],?_⟩
    simpa only [select,Bool.false_eq_true,ite_false,ite_true,← PMF.bind_pure_comp,Function.comp_def]
      using ideal_same p.blockLen z.count z.left z.right

end Foundations.DistinctECB.Game
