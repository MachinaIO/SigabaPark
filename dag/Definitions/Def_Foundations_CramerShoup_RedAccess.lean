import Definitions.Def_Foundations_CramerShoup_RedSelectCall

/-! # Access equations for the two private packet layouts -/
namespace Foundations.CSM.Access
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing PacketCode FieldPath QueryState
variable (C : CramerShoup.Comp)

def get (n j : ℕ) (x : Word) := follow n (field j) x
def pack (n : ℕ) (xs : List Word) := encodeTuple (xs.map fun x => x.take n)

theorem pack_eq {n : ℕ} {xs : List Word} (h : ∀ x ∈ xs, x.length ≤ n) : pack n xs = encodeTuple xs := by
  unfold pack; congr 1
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.take_of_length_le (h a (by simp)),ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem member_length (xs : List Word) (x : Word) (h : x ∈ xs) : x.length < (encodeTuple xs).length := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rw [encodeTuple_cons,List.length_append,length_frame]
    rcases List.mem_cons.mp h with rfl|h
    · omega
    · have := ih h; omega

theorem at_tuple {n : ℕ} (xs : List Word) (i : ℕ) (hi : i < xs.length) (h : (encodeTuple xs).length ≤ n) :
    get n i (encodeTuple xs) = xs[i] := follow_field _ _ _ (fun x hx => (member_length xs x hx).trans_le h) hi

theorem at_zero (n : ℕ) (x tail : Word) (h : x.length < n) : get n 0 (MultiTapeTM.frame x ++ tail) = x :=
  head_frame _ _ h

theorem rest (n : ℕ) (b : Bool) (s : Data) (h : (packet b s).length ≤ n) :
    follow n (dropFields 3) (packet b s) = seed b s := by
  change follow n (dropFields [s.witness,s.view,s.replay].length) (encodeTuple _ ++ _) = _
  apply follow_drop
  intro x hx
  have hh := member_length [s.witness,s.view,s.replay] x hx
  simp only [packet,Packed.state,List.length_append] at h
  omega

theorem private_field {n : ℕ} (b : Bool) (s : Data) (i : ℕ) (hi : i < 3) (h : (packet b s).length ≤ n) :
    get n i (packet b s) = [s.witness,s.view,s.replay][i] := by
  have hs := h
  simp [packet,Packed.state,encodeTuple_cons,encodeTuple_nil] at hs
  interval_cases i <;>
    simp (disch := omega) [get,field,follow,packet,Packed.state,encodeTuple_cons,encodeTuple_nil,
      List.append_assoc,scan_frame]

theorem seed_size (b : Bool) (s : Data) (h : QueryState.Fits C s) :
    (seed b s).length ≤ 600*Sz C ∧ (body b s).length ≤ 600*Sz C := by
  have hh := QueryState.size C b s h
  simp only [packet,Packed.state,List.length_append] at hh
  cases b <;> simp [seed,encodeTuple_cons,encodeTuple_nil] at * <;> omega

end Foundations.CSM.Access
