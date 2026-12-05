import Definitions.Def_Foundations_PairingTwistLinear
import Definitions.Def_Foundations_ThresholdBLSTwistAdd
import Definitions.Def_Foundations_BLSChallengeInstall

/-! # Fixed-mask co-CDH-to-escrow machine over raw challenge words
Masks are parameters of a machine family. Only constant encodings and small
register indices enter its transition description. -/
namespace Foundations.BLSExchangeRawStages
open SigabaNeo SigabaNeo.Lattices.Algo Cslib Pairing BLSExchange BLSAggregateWire
open ShamirRoot RSAHashWires RSAHashStages
variable (P : Certified.Params)
abbrev K := ZMod P.val.q
def n := 2*P.val.curve.width+1
def k := 4*P.val.curve.width+1
def g2 (s : K P) := P.val.g2 s.val
def initLayout := [k P,n P,n P,0,0]
def g1args (m : K P) (x y : Expr) := tuple [.literal (toBits (P.val.q.log2+1) m.val),x,y]
noncomputable def firstGroup (sizes : List ℕ) (m : K P) (x y : Expr) :=
  save sizes (g1args P m x y) (CurveScalar.machine P.val.curve P.val.q.log2)
noncomputable def secondGroup (sizes : List ℕ) (d : K P) (x : Expr) :=
  save sizes (tuple [.literal (g2 P d),x]) (ThresholdBLSTwistAdd.machine P)
theorem first_run (ws : List W) (sizes : List ℕ) (m i j : K P) (x y : Expr)
    (sz : ws.map List.length=sizes) (hx : eval id (encodeTuple ws) ws x=group P i)
    (hy : eval id (encodeTuple ws) ws y=group P j) :
    (firstGroup P sizes m x y).M.run (encodeTuple ws)=PMF.pure (encodeTuple (group P (j+m*i)::ws)) := by
  apply save_run _ _ _ _ _ sz
  simp only [g1args,eval_tuple,List.map_cons,List.map_nil,eval,hx,hy,List.map_id_fun,List.map_id]
  have H := linearLaw P m i j
  unfold linearCall BLSAggregateUnmask.registers CurveRound.registers at H
  have rd (z : K P) : BLSExtraction.readPoint P (group P z)=BLSArithmetic.point P z.val :=
    BLSExtraction.read_encoded P _ (BLSArithmetic.point_reduced P _)
  rw [rd,rd] at H
  exact H
theorem second_run (ws : List W) (sizes : List ℕ) (d a : K P) (x : Expr)
    (sz : ws.map List.length=sizes) (hx : eval id (encodeTuple ws) ws x=g2 P a) :
    (secondGroup P sizes d x).M.run (encodeTuple ws)=PMF.pure (encodeTuple (g2 P (a+d)::ws)) := by
  apply save_run _ _ _ _ _ sz
  simp only [eval_tuple,List.map_cons,List.map_nil,eval,hx,List.map_id_fun,List.map_id]
  have h := ThresholdBLSTwistAdd.run P (twist P d) (twist P a) (BLSKeyEncoding.scalar P _) (BLSKeyEncoding.scalar P _)
  have law := PairingTwistLinear.law P d 1 a
  change P.val.add2 (twist P d) (P.val.smul2 (1 : K P).val (twist P a))=twist P (d+1*a) at law
  have one : (1 : K P).val=1 := ZMod.val_one _
  have unit (v : TwistPoint) : P.val.smul2 1 v=v := by
    change P.val.add2 (P.val.add2 none none) v=v
    cases v <;> rfl
  rw [one,unit,one_mul,add_comm d a] at law
  rw [law] at h
  exact h
def finish := tuple [.reg 5,.reg 4,.reg 3,.reg 7,.reg 2,.reg 0]
noncomputable def init : Stage :=
  ⟨BLSChallengeInstall.machine (n P) (k P) 0, (BLSChallengeInstall.machine (n P) (k P) 0).cost,le_rfl⟩
noncomputable def stages (d u : K P) :=
  let l := initLayout P
  let t1 := firstGroup P l 1 (.reg 1) (.literal (group P d))
  let t2 := secondGroup P (n P::l) d (.reg 1)
  let l2 := k P::n P::l
  let v := firstGroup P l2 (-1) (.reg 4) (.literal (group P u))
  let ka := firstGroup P (n P::l2) u (.reg 4) (.literal (group P (d*u)))
  let w := firstGroup P (n P::n P::l2) (-d) (.reg 6) (.reg 0)
  ShamirRoot.seq (init P) (ShamirRoot.seq t1 (ShamirRoot.seq t2 (ShamirRoot.seq v
    (ShamirRoot.seq ka (ShamirRoot.seq w (route (n P::n P::n P::l2) finish))))))
end Foundations.BLSExchangeRawStages
