import Definitions.Def_Foundations_OPRFOneMoreClient
/-! # Exact winning probability of the one-more DH receiver reduction
Both games count distinct correct answers. Incorrect proposed pairs contribute zero.
Challenge indices are assigned online, with no enumeration of the input domain. -/
namespace Foundations.OPRFOneMoreClient
open Cslib Cslib.Probability.PMF
variable {X G Y : Type} [DecidableEq X] [DecidableEq G]

def raw (s : Cache X G Y) := (s.second.map Prod.fst).toFinset
def assign (s : Cache X G Y) (z : X × G) := ((inputs s).idxOf z.1,z.2)

def rightDH (power : G → G) (l : Ledger G) (z : ℕ × G) :=
  l.challenges[z.1]?.map power = some z.2

def rightHash (power : G → G) (s : Cache X G Y) (z : X × G) :=
  (s.first.lookup z.1).map power = some z.2

noncomputable def targetWin (power : G → G) (z : Finset (ℕ × G) × Ledger G) : Bool :=
  open scoped Classical in decide (z.2.solves < (z.1.filter (rightDH power z.2)).card)

noncomputable def sourceWin (power : G → G) (z : Cache X G Y × ℕ) : Bool :=
  open scoped Classical in decide (z.2 < (((raw z.1).filter (rightHash power z.1)).image Prod.fst).card)

private theorem lookup_index (t : List (X × G)) (x : X) :
    (t.map Prod.snd)[(t.map Prod.fst).idxOf x]? = t.lookup x := by
  induction t with
  | nil => simp [List.lookup]
  | cons a t ih =>
    rcases a with ⟨u,v⟩
    by_cases eq : x=u
    · subst u; simp [List.lookup]
    · have b : (x==u)=false := by simpa using eq
      have b' : (u==x)=false := by simpa using Ne.symm eq
      simp [List.lookup,List.idxOf_cons,b,b',eq,Ne.symm eq,ih]

theorem score (power : G → G) (s : Cache X G Y) (n : ℕ) :
    targetWin power (view (s,n)) = sourceWin power (s,n) := by
  classical
  have hp : pairs s = (raw s).image (assign s) := by
    ext z; simp [pairs,raw,assign]
  let t := (raw s).filter (rightHash power s)
  have p (a : X × G) : rightDH power ⟨s.first.map Prod.snd,n⟩ (assign s a) ↔ rightHash power s a := by
    unfold rightDH rightHash assign inputs
    rw [lookup_index]
  have eqf : ((raw s).filter fun a => rightDH power ⟨s.first.map Prod.snd,n⟩ (assign s a)) = t := by
    ext a; simp [t,p]
  have item {a : X × G} (ha : a ∈ t) : (s.first.lookup a.1).map power = some a.2 :=
    (Finset.mem_filter.mp ha).2
  have supported {a : X × G} (ha : a ∈ t) : a.1 ∈ inputs s := by
    have ha' := item ha
    cases hh : s.first.lookup a.1 with
    | none => simp [hh] at ha'
    | some y =>
      obtain ⟨pre,post,eq,_⟩ := List.lookup_eq_some_iff.mp hh
      simp [inputs,eq]
  have i1 : Set.InjOn (assign s) ↑t := by
    intro a ha b hb e
    exact Prod.ext ((List.idxOf_inj (supported ha)).mp (congrArg Prod.fst e)) (congrArg (Prod.snd : ℕ × G → G) e)
  have i2 : Set.InjOn (Prod.fst : X × G → X) (t : Set (X × G)) := by
    intro a ha b hb e
    apply Prod.ext e
    have ha' := item ha; have hb' := item hb
    rw [e,hb'] at ha'
    exact Option.some.inj ha'.symm
  change decide (n < ((pairs s).filter (rightDH power ⟨s.first.map Prod.snd,n⟩)).card) =
    decide (n < (t.image Prod.fst).card)
  rw [hp,Finset.filter_image,eqf,Finset.card_image_of_injOn i1,Finset.card_image_of_injOn i2]

theorem win_law (U : PMF G) (V : PMF Y) (power : G → G) (P : Receiver X G Y) :
    (target U V power (compile P {}) {}).map (targetWin power) =
      (source U V power P {} 0).map (sourceWin power) := by
  rw [show target U V power (compile P {}) {} = _ from exact_law U V power P {} 0,PMF.map_comp]
  apply congrArg (fun f => (source U V power P {} 0).map f)
  funext z
  exact score power z.1 z.2

end Foundations.OPRFOneMoreClient
