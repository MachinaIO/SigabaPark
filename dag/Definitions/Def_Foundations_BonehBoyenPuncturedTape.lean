import Definitions.Def_Foundations_BonehBoyenPuncturedPoints

/-! # Clocked implementation of both punctured private-key points
Five scalar multiply-and-add calls operate on the two public DBDH source
points. The output is the one-field keyGen encoding of the two-point key.
The five scalar coefficients are derived from public identities, setup
shifts and the simulator's fresh randomizer.
-/
namespace Foundations.BonehBoyen.PuncturedTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib
open RSAHashWires RSAHashStages ShamirRoot PuncturedPoints

def slots (P : CP) := List.replicate 5 (P.val.q.log2+1) ++ List.replicate 2 (CurvePoint.size P.val.curve)
def word (P : CP) (v : F P) := toBits (P.val.q.log2+1) v.val
def grow (P : CP) (ks : List ℕ) := CurvePoint.size P.val.curve :: ks
def input (P : CP) (e dt nk ni t : F P) (A B : Word) :=
  [word P e,word P dt,word P nk,word P ni,word P t,A,B]

def gen (P : CP) : Expr := .literal (P.val.g1 (1 : F P).val)
def zero (P : CP) : Expr := .literal (P.val.g1 (0 : F P).val)
noncomputable def call (P : CP) (ks : List ℕ) (c u v : Expr) :=
  save ks (tuple [c,u,v]) (CurveScalar.machine P.val.curve P.val.q.log2)
noncomputable def stage (P : CP) :=
  let s := slots P
  let g := grow P
  ShamirRoot.seq (call P s (.reg 0) (gen P) (zero P))
  (ShamirRoot.seq (call P (g s) (.reg 2) (.reg 6) (.reg 0))
  (ShamirRoot.seq (call P (g (g s)) (.reg 4) (.reg 8) (.reg 0))
  (ShamirRoot.seq (call P (g (g (g s))) (.reg 7) (gen P) (zero P))
  (ShamirRoot.seq (call P (g (g (g (g s)))) (.reg 7) (.reg 10) (.reg 0))
    (route (g (g (g (g (g s))))) (tuple [tuple [.reg 2,.reg 0]]))))))

private theorem runCall (P : CP) (ks : List ℕ) (xs : List Word) (hl : xs.map List.length=ks)
    (ce ue ve : Expr) (c u v : F P)
    (hc : eval id (encodeTuple xs) xs ce=word P c)
    (hu : eval id (encodeTuple xs) xs ue=P.val.g1 u.val)
    (hv : eval id (encodeTuple xs) xs ve=P.val.g1 v.val) :
    (call P ks ce ue ve).M.run (encodeTuple xs)=
      PMF.pure (encodeTuple (P.val.g1 (v+c*u).val::xs)) := by
  apply save_run _ _ _ _ _ hl
  simp only [eval_tuple,List.map_cons,List.map_nil,hc,hu,hv,word]
  exact (clock P c u v).2

theorem run (P : CP) (a b e d n i t : F P) :
    (stage P).M.run (encodeTuple (input P e d n i t (P.val.g1 a.val) (P.val.g1 b.val))) =
    PMF.pure (encodeTuple [encodeTuple [P.val.g1 (e+d*a+n*b).val,P.val.g1 (t+i*b).val]]) := by
  let xs := input P e d n i t (P.val.g1 a.val) (P.val.g1 b.val)
  let g := grow P
  have len (z : F P) : (P.val.g1 z.val).length=CurvePoint.size P.val.curve := CurvePoint.point_len .. 
  have hl : xs.map List.length=slots P := by simp [xs,input,slots,word,len]
  have more (ws : List Word) (ks : List ℕ) (w : F P) (h : ws.map List.length=ks) :
      (P.val.g1 w.val::ws).map List.length=g ks := by simp [g,grow,len,h]
  have h1 := runCall P _ xs hl (.reg 0) (gen P) (zero P) e 1 0 rfl (by simp [gen,eval]) (by simp [zero,eval])
  simp only [mul_one,zero_add] at h1
  have l1 := more _ _ e hl
  have h2 := runCall P _ _ l1 (.reg 2) (.reg 6) (.reg 0) d a e rfl rfl rfl
  have l2 := more _ _ (e+d*a) l1
  have h3 := runCall P _ _ l2 (.reg 4) (.reg 8) (.reg 0) n b (e+d*a) rfl rfl rfl
  have l3 := more _ _ (e+d*a+n*b) l2
  have h4 := runCall P _ _ l3 (.reg 7) (gen P) (zero P) t 1 0 rfl (by simp [gen,eval]) (by simp [zero,eval])
  simp only [mul_one,zero_add] at h4
  have l4 := more _ _ t l3
  have h5 := runCall P _ _ l4 (.reg 7) (.reg 10) (.reg 0) i b t rfl rfl rfl
  have l5 := more _ _ (t+i*b) l4
  rw [stage,followed _ _ _ _ h1,followed _ _ _ _ h2,followed _ _ _ _ h3,
    followed _ _ _ _ h4,followed _ _ _ _ h5,route_run _ _ _ l5]
  rfl

theorem extraction (P : CP) (a b target j κ δ t : F P) :
    let dist := j-target
    let ks := PuncturedPoints.key P (pt P a) (pt P b) target j κ δ t
    (stage P).M.cost≤(stage P).bound ∧
    (stage P).M.run (encodeTuple (input P (δ+κ*t) (dist*t) (-κ/dist) (-1/dist) t
      (P.val.g1 a.val) (P.val.g1 b.val))) =
      PMF.pure (encodeTuple [encodeTuple [P.val.curve.encPoint ks.1,P.val.curve.encPoint ks.2]]) := by
  refine ⟨(stage P).cost,?_⟩
  rw [run]
  simp only [PuncturedPoints.key,action]
  rfl
end Foundations.BonehBoyen.PuncturedTape
