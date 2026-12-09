import Definitions.Def_Foundations_MerkleVisitLoopRun
/-! # A runtime width for the whole online Merkle allocation pass
Each prefix consumes bytes already present in the path tape. The row appended
at a visit is bounded by that path, the remaining pool and the challenge key.
The width uses only input sizes and the public depth. -/
namespace Foundations.MerkleVisitEnvelope
open SigabaNeo SigabaNeo.Tape.Prog Turing MerkleVisitLoop MerkleVisitLoopRun
def rowCap (s : State) := 12*(s.prefixWord.length+(encodeTuple s.path).length+(encodeTuple s.pool).length+s.pk.length+1)
def bound (d : ℕ) (s : State) := s.tab.length+s.i+(d+1)*rowCap s
theorem fieldsBound (d : ℕ) (s : State) : Fits (bound d s) s := by
  have z : rowCap s≤(d+1)*rowCap s := Nat.le_mul_of_pos_left _ (by omega)
  intro w hw
  simp only [fields,List.mem_cons,List.not_mem_nil,or_false] at hw
  unfold bound
  unfold rowCap at z ⊢
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl <;> (try simp only [unary,List.length_replicate]) <;> omega
theorem tailBound (g d : ℕ) (s : State) (v k : W) (p ks : List W) (ps : s.path=v::p) (pl : s.pool=k::ks) :
    bound d (next g s v k p ks)≤bound (d+1) s := by
  have hpath : (encodeTuple s.path).length=2*v.length+1+(encodeTuple p).length := by simp [ps,encodeTuple_cons]
  have hpool : (encodeTuple s.pool).length=2*k.length+1+(encodeTuple ks).length := by simp [pl,encodeTuple_cons]
  have down : rowCap (next g s v k p ks) ≤ rowCap s := by simp [rowCap,next];omega
  have sz : (next g s v k p ks).tab.length+1≤s.tab.length+rowCap s := by
    by_cases h : s.i=g <;> simp [next,h,GGM.encE,encodeTuple_cons,encodeTuple_nil,rowCap] <;> omega
  have small:=Nat.mul_le_mul_left (d+1) down
  unfold bound
  change _ ≤ s.tab.length+s.i+(d+1+1)*rowCap s
  rw [Nat.succ_mul (d+1)]
  change (next g s v k p ks).tab.length+(s.i+1)+(d+1)*rowCap (next g s v k p ks)≤_
  omega

theorem safe (B g d : ℕ) (s : State) (fits : bound d s≤B) (dp : d≤s.path.length) (dk : d≤s.pool.length) :
    Safe B g d s := by
  have good : Fits B s:=fun w h=>(fieldsBound d s w h).trans fits
  induction d generalizing s with
  | zero => exact good
  | succ d ih =>
    cases a : s.path with
    | nil => simp [a] at dp
    | cons v p =>
      cases b : s.pool with
      | nil => simp [b] at dk
      | cons k ks =>
        have nxt : step g s=next g s v k p ks := by simp [step,a,b]
        refine ⟨good,by simp [a],by simp [b],?_⟩
        rw [nxt]
        apply ih
        · exact (tailBound g d s v k p ks a b).trans fits
        · simpa [next,a] using dp
        · simpa [next,b] using dk
        · exact fun w h=>(fieldsBound d _ w h).trans ((tailBound g d s v k p ks a b).trans fits)
end Foundations.MerkleVisitEnvelope
