import Definitions.Def_Foundations_ROM
/-! # Figure 18.6 and the cumulative charge for parallel ROM packets
Each response to a batch costs its bit width. A nonempty batch counts as one oracle round.
Local computation between rounds has no charge in Definition 18.5. A complete batch
therefore gives an explicit finite-domain ceiling on unconditional memory lower bounds. -/
namespace Foundations.ScryptParallelROM

abbrev Word (n : ℕ) := BitVec n

def scrypt {n : ℕ} (h : Word n → Word n) (x : Word n) (d : ℕ) : Word n :=
  let pool := fun j : Fin (d+1) => h^[j.val] x
  let mix := fun y : Word n => h (y ^^^ pool ⟨y.toNat % (d+1),Nat.mod_lt _ (by omega)⟩)
  mix^[d] (h^[d] x)

/-- An indexed packet. The continuation can inspect only the replies to its declared queries. -/
structure Batch (n : ℕ) where
  width : ℕ
  query : Fin width → Word n
  saved : List Bool
  finish : List Bool → (Fin width → Word n) → Word n

def Batch.eval {n : ℕ} (p : Batch n) (h : Word n → Word n) :=
  p.finish p.saved (fun i => h (p.query i))

def Batch.memory {n : ℕ} (p : Batch n) := p.saved.length + n*p.width

def census (n d : ℕ) (x : Word n) : Batch n where
  width := 2^n
  query := BitVec.ofFin
  saved := []
  finish := fun _ replies => scrypt (fun w => replies w.toFin) x d

theorem census_exact (n d : ℕ) (x : Word n) (h : Word n → Word n) :
    (census n d x).eval h = scrypt h x d ∧ (census n d x).memory = n*2^n := by
  simp [census,Batch.eval,Batch.memory]

/-- For any proposed inverse constant k, sufficiently high difficulty makes the exact
single-packet evaluation cheaper than n*d²/k, for every choice of the oracle. -/
theorem census_below (n k : ℕ) (hn : 0<n) (x : Word n) :
    ∃ d ≥ 2^n, ∀ h : Word n → Word n, (census n d x).eval h = scrypt h x d ∧
      k*(census n d x).memory < n*d^2 := by
  let d := k+2^n+1
  refine ⟨d,by dsimp [d]; omega,fun h => ⟨(census_exact n d x h).1,?_⟩⟩
  rw [(census_exact n d x h).2,show k*(n*2^n)=n*(k*2^n) by ring]
  apply Nat.mul_lt_mul_of_pos_left _ hn
  dsimp [d]
  rw [pow_two]
  exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_add_right k (2^n)) (Nat.le_add_left (2^n) k))
    (by generalize k+2^n = b; nlinarith)

/-- A single difficulty family works for every proposed lower-bound constant:
once the domain size exceeds k, difficulty equal to the domain size suffices. -/
theorem census_family (n k : ℕ) (hn : 0 < n) (hk : k < 2^n) (x : Word n)
    (h : Word n → Word n) : (census n (2^n) x).eval h = scrypt h x (2^n) ∧
      k*(census n (2^n) x).memory < n*(2^n)^2 := by
  obtain ⟨law,mem⟩ := census_exact n (2^n) x h
  refine ⟨law,?_⟩
  rw [mem,pow_two,show k*(n*2^n)=n*(k*2^n) by ring]
  exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hk (by positivity)) hn

end Foundations.ScryptParallelROM
