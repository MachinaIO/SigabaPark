import Definitions.Def_Foundations_CMACShiftFibre

/-! Fixed first bits of the seed and its double determine a seed from any monic
quadratic combination of the doubling map. -/
namespace Foundations.CMACQuadraticFibre
open SigabaNeo Cslib EncodedPRF PrefixCBCExpansion HashComposeMachineView

def gated (e : Bool) (x : W) : W := x.map (fun b => e && b)
def combine (a b : Bool) (x y z : W) := OTP.xorWord (gated a x) (OTP.xorWord (gated b y) z)
def feedback (x r : W) := OTP.xorWord (x ++ [false]) r

private theorem cancel1 (x y t : Bool) (h : (x ^^ t)=(y ^^ t)) : x=y := by
  revert h;decide +revert
private theorem cancel3 (p q x y t : Bool) (h : (p ^^ (q ^^ (x ^^ t)))=(p ^^ (q ^^ (y ^^ t)))) : x=y := by
  revert h;decide +revert

theorem recover (a b u v : Bool) (xs ys ds es r t : W)
    (l : xs.length=ys.length) (ld : ds.length=xs.length) (le' : es.length=xs.length)
    (hx : v::ds=feedback xs r) (hy : v::es=feedback ys r)
    (out : combine a b (u::xs) (v::ds) (feedback ds t)=
      combine a b (u::ys) (v::es) (feedback es t)) : xs=ys := by
  induction xs generalizing u v ys ds es r t with
  | nil => exact (List.length_eq_zero_iff.mp l.symm).symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at l
    | cons y ys =>
      cases ds with
      | nil => simp at ld
      | cons d ds =>
        cases es with
        | nil => simp at le'
        | cons e es =>
          have hdx := congrArg (List.headD · false) hx
          have hdy := congrArg (List.headD · false) hy
          simp only [feedback,List.cons_append,OTP.xorWord_cons,List.headD_cons] at hdx hdy
          have xy : x=y := cancel1 _ _ _ (hdx.symm.trans hdy)
          subst y
          have hd := congrArg (List.headD · false) out
          simp only [combine,gated,List.map_cons,feedback,List.cons_append,OTP.xorWord_cons,List.headD_cons] at hd
          have de : d=e := cancel3 _ _ _ _ _ hd
          subst e
          apply congrArg (List.cons x)
          apply ih x d ys ds es r.tail t.tail (by simpa using l) (by simpa using ld) (by simpa using le')
          · simpa [feedback] using congrArg List.tail hx
          · simpa [feedback] using congrArg List.tail hy
          · simpa [combine,gated,feedback] using congrArg List.tail out

def poly {n : ℕ} (a b : Bool) (r : W) (s : Block n) : W :=
  let x := PRF.funWord s
  let y := CMACDoubling.double r x
  combine a b x y (CMACDoubling.double r y)

theorem fibre {n : ℕ} (hn : 0<n) (a b : Bool) (r w : W) :
    (Finset.univ.filter (fun s : Block n => poly a b r s=w)).card≤4 := by
  classical
  let branch := fun s : Block n =>
    ((PRF.funWord s).headD false,(CMACDoubling.double r (PRF.funWord s)).headD false)
  have identity (x : W) : OTP.xorWord x []=x := by induction x <;> simp_all
  have step (u : Bool) (xs : W) : CMACDoubling.double r (u::xs)=feedback xs (if u then r else []) := by
    cases u <;> simp [CMACDoubling.double,feedback,SigabaNeo.Tape.hd,identity]
  have bound : (Finset.univ.filter (fun s : Block n => poly a b r s=w)).card≤
      (Finset.univ : Finset (Bool × Bool)).card := by
    apply Finset.card_le_card_of_injOn branch (fun _ _ => Finset.mem_univ _)
    intro s hs z hz same
    have eq := (Finset.mem_filter.mp hs).2.trans (Finset.mem_filter.mp hz).2.symm
    have ls := PRF.funWord_length s
    have lz := PRF.funWord_length z
    have raw : PRF.funWord s=PRF.funWord z := by
      cases hs' : PRF.funWord s with
      | nil => simp [hs'] at ls;omega
      | cons u xs =>
        cases hz' : PRF.funWord z with
        | nil => simp [hz'] at lz;omega
        | cons v ys =>
          have uv : u=v := by simpa [branch,hs',hz'] using congrArg Prod.fst same
          subst v
          have lx := CMACDoubling.width r (u::xs) (by simp)
          have ly := CMACDoubling.width r (u::ys) (by simp)
          cases h1 : CMACDoubling.double r (u::xs) with
          | nil => simp [h1] at lx
          | cons i ds =>
            cases h2 : CMACDoubling.double r (u::ys) with
            | nil => simp [h2] at ly
            | cons j es =>
              have ij : i=j := by simpa [branch,hs',hz',h1,h2] using congrArg Prod.snd same
              subst j
              simp only [hs',hz',h1,h2,List.length_cons] at ls lz lx ly
              apply congrArg (List.cons u)
              apply recover a b u i xs ys ds es (if u then r else []) (if i then r else [])
                (by omega) (by omega) (by omega) (h1.symm.trans (step ..)) (h2.symm.trans (step ..))
              simpa only [poly,hs',hz',h1,h2,step] using eq
    simpa only [PRF.wordFun_funWord] using congrArg (PRF.wordFun n) raw
  simpa using bound
end Foundations.CMACQuadraticFibre
