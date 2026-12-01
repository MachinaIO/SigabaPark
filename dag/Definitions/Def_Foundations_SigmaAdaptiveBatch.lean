import Definitions.Def_Foundations_SigmaAdaptiveRowWriter

namespace Foundations.SigmaAdaptiveBatch
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib ShamirRoot Yao.PrepWriter Cascade.PacketRoute
open SigmaAdaptiveQueue SigmaSessionInitTape
abbrev W := List Bool
def select (offset : ℕ) (hit : ℕ → Writer) (miss : Writer) : List ℕ → Writer
  | [] => miss
  | k::ks => test 3 (offset+k) (hit k) (select offset hit miss ks)
def selectVal (p : ℕ → Bool) (hit : ℕ → W) (miss : W) (ks : List ℕ) :=
  match ks.find? p with | some k => hit k | none => miss
theorem select_value (e : Env) (off : ℕ) (yes : ℕ → Writer) (no : Writer) (ks : List ℕ) (p : ℕ → Bool)
    (law : ∀ k∈ks,hd ((e 3).drop (off+k))=p k) :
    (select off yes no ks).value e=selectVal p (fun k => (yes k).value e) (no.value e) ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have top := law k (by simp)
    have tail := ih (fun z hz => law z (by simp [hz]))
    cases h : p k <;> simp [select,test,top,h,selectVal,List.find?_cons] at tail ⊢ <;> assumption
def payload (g n k ell : ℕ) :=
  tuple [slice 1 0 k,slice 2 0 ell,lit (List.replicate (g+n-(k+ell)) false)]
def track (g n h r j : ℕ) (flag : Bool) : Writer :=
  let recd := slice 5 (j*r) r
  let yes := fun k => if flag then slice 4 j 1 else tuple [payload g n k (j*h),recd]
  let no := if flag then lit [false] else tuple [payload g n 0 0,recd]
  select (j*(g+1)) yes no (List.range (g+1))
def gather (f : ℕ → Writer) : List ℕ → Writer
  | [] => lit []
  | j::js => cat (f j) (gather f js)
theorem gather_value (f : ℕ → Writer) (js : List ℕ) (e : Env) :
    (gather f js).value e=js.flatMap (fun j => (f j).value e) := by
  induction js with
  | nil => rfl
  | cons j js ih => simp [gather,cat,ih]
def writer (g n h r B : ℕ) :=
  tuple [gather (fun j => track g n h r j true) (List.range B),
    gather (fun j => track g n h r j false) (List.range B)]
noncomputable def initializer (N g n h r B : ℕ) :=
  route N [1,2,3,4,5] (writer g n h r B)
noncomputable def machine (i : Config) (N h : ℕ) :=
  (initializer N i.g i.n h i.record i.B).M.andThenLin (driver i)
end Foundations.SigmaAdaptiveBatch
