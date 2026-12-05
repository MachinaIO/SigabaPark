import Definitions.Def_Foundations_BonehBoyenSignMachine

/-!
# A costed DBDH input adapter for the IBE reductions

The assumption supplies five concatenated fixed-width group elements.
The reduction works with five framed fields. The same tape program
adapts real and ideal challenges and preserves the exact advantage of
every closed continuation. The strength loss explicitly charges its
clock and description length through linear machine composition.
-/
namespace Foundations.BonehBoyen.DBDHWrapper
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Pairing
open RSAHashStages RSAHashWires ShamirRoot

def lengths (g : Group) :=
  let x := CurvePoint.size g.curve
  let y := 4*g.curve.width+1
  [x,y,x,y,2*g.curve.width*g.n]

def slices (n : ℕ) : List ℕ → List Expr
  | [] => []
  | k::ks => (.take k (.drop n .input)) :: slices (n+k) ks

noncomputable def format (g : Group) :=
  routeN (lengths g).sum [] (tuple (slices 0 (lengths g)))

theorem split_law (x : Word) (ws : List Word) (n : ℕ) (h : x.drop n=ws.flatten) :
    (slices n (ws.map List.length)).map (eval id x []) = ws := by
  induction ws generalizing n with
  | nil => rfl
  | cons w ws ih =>
    have ht : x.drop (n+w.length)=ws.flatten := by
      rw [←List.drop_drop,h,List.flatten_cons,List.drop_append_length]
    simp only [List.map_cons,slices,eval,List.cons.injEq]
    exact ⟨by rw [h,List.flatten_cons,List.take_append_length],ih _ ht⟩

theorem gt_length (g : Group) (z : ℕ) : (g.gt z).length=2*g.curve.width*g.n := by
  have mulLen (x y) : (g.mul x y).length = g.n := by simp [Params.mul,Params.coeffs]
  have powLen (base : Ext) (e : ℕ) : (g.pow base e).length=g.n := by
    unfold Params.pow binary
    generalize ((DLog.bitsLE (e.log2+1) e).reverse) = bits
    have go (a : Ext) (ha : a.length=g.n) :
        (bits.foldl (fun r bit => let s := g.mul r r; if bit then g.mul s base else s) a).length=g.n := by
      induction bits generalizing a with
      | nil => exact ha
      | cons b bs ih => apply ih;cases b <;> exact mulLen _ _
    exact go _ (by simp [Params.lift,Params.lift2,Params.coeffs])
  have enc (x : Ext) : (g.encGT x).length=2*g.curve.width*x.length := by
    induction x with
    | nil => simp [Params.encGT]
    | cons a l ih =>
      simp only [Params.encGT,List.flatMap_cons,List.length_append] at ih ⊢
      simp [Params.enc2,DLog.bitsLE,ih,Nat.mul_succ];omega
  rw [Params.gt,enc,powLen]

def fields (g : Group) (a b c z : ℕ) := [g.g1 a,g.g2 a,g.g1 b,g.g2 c,g.gt z]
theorem layout (g : Group) (a b c z : ℕ) :
    (fields g a b c z).map List.length=lengths g := by
  have h2 (v) : (g.g2 v).length=4*g.curve.width+1 := by
    unfold Params.g2
    cases g.smul2 v g.gen2 <;> simp [Params.encTwist,Params.enc2,DLog.bitsLE] <;> omega
  have h1 (v) : (g.g1 v).length = CurvePoint.size g.curve := CurvePoint.point_len .. 
  simp [fields,lengths,h1,h2,gt_length]

theorem run (g : Group) (a b c z : ℕ) :
    (format g).M.run (bdhInput g a b c ++ g.gt z) =
      PMF.pure (encodeTuple (fields g a b c z)) := by
  let ws := fields g a b c z
  have eq : bdhInput g a b c ++ g.gt z = ws.flatten := by simp [ws,fields,bdhInput,List.append_assoc]
  rw [eq,format,routeN,routing _ _ _ _ (by rw [List.length_flatten,←layout g a b c z])]
  simp only [eval_tuple,unpack]
  rw [←layout g a b c z,split_law _ _ _ (by simp [ws])]

noncomputable def game (g : Group) (fake : Bool) : PMF Word := do
  let a ← scalar g
  let b ← scalar g
  let c ← scalar g
  if fake then
    let z ← scalar g
    return encodeTuple (fields g a b c z)
  else return encodeTuple (fields g a b c (a*b*c%g.q))

noncomputable def attacker (g : Group) (A : Machine) := (format g).M.andThenLin A
def loss (g : Group) := 500000 * RSAHashWires.bound (lengths g).sum
  (width (lengths g).sum [] (tuple (slices 0 (lengths g))))

theorem gain (g : Group) (A : Machine) :
    (dbdh.problem g).gain (attacker g A) =
      (A.acceptProb (game g false)-A.acceptProb (game g true))^2 := by
  change ((attacker g A).acceptProb ((bdhSample g).map _) -
    (attacker g A).acceptProb (dbdhIdeal g))^2=_
  simp [attacker,Machine.acceptProb_andThenLin,game,bdhSample,dbdhIdeal,
    Probability.PMF.monad_bind_eq_bind,Probability.PMF.monad_pure_eq_pure,PMF.map_bind,
    PMF.bind_bind,PMF.bind_map,run]

theorem bits (g : Group) (H s : ℕ) (hard : dbdh.HardAt g H)
    (budget : 2^s * loss g ≤ 2^H) (A : Machine) :
    IndistBits s A.cost (A.acceptProb (game g false)) (A.acceptProb (game g true)) := by
  have h := hard (attacker g A)
  rw [gain] at h
  have hc : (attacker g A).cost ≤ loss g*A.cost :=
    (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (format g).cost))
  have hf : 1 ≤ (format g).bound := (format g).M.one_le_cost.trans (format g).cost
  have hpos : 0 < 500000*(format g).bound := by omega
  have pos : 0 < (loss g : ℝ) := by exact_mod_cast hpos
  apply le_of_mul_le_mul_left (a := (loss g : ℝ)) _ pos
  have hb : (2:ℝ)^s * loss g ≤ 2^H := by exact_mod_cast budget
  calc
    _ = ((2:ℝ)^s*loss g)*(A.acceptProb (game g false)-A.acceptProb (game g true))^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hb (sq_nonneg _)
    _ ≤ _ := h
    _ ≤ _ := by exact_mod_cast hc

end Foundations.BonehBoyen.DBDHWrapper
