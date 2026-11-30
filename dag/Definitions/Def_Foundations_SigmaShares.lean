import Definitions.Def_Foundations_SigmaParallel
import Definitions.Def_Foundations_Impl_OTP
import Definitions.Def_Foundations_SigmaPacket

/-! # Public-challenge composition interfaces for AND and OR Sigma protocols
Each branch takes its encoded local fields followed by a framed challenge.
The AND compiler appends the common challenge to both inputs. The OR compiler
accepts the global challenge and a supplied left share, computes the right
share by bitwise XOR, and feeds each branch its designated share. This
interface serves response, verification, and fixed-challenge simulation. -/
namespace Foundations.SigmaShares
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GQTape
open RSAHashWires RSAHashStages ShamirRoot
abbrev Wd := List Bool
def request (x c : Wd) := x ++ MultiTapeTM.frame c
def args (x c : ℕ) := Expr.cat (.reg x) (.framed (.reg c))
def fan (a b c d : ℕ) := tuple [args a c,args b d]
def branchWidth (u h : ℕ) := u+2*h+1
noncomputable def combine (ks : List ℕ) (arg : Expr) (u v h r s : ℕ) (M N : Machine) :=
  seq (route ks arg) (SigmaParallel.stage (SigmaParallel.parallel (branchWidth u h) (branchWidth v h) r s M N).M)
noncomputable def andStage (u v h r s : ℕ) (M N : Machine) := combine [u,v,h] (fan 0 1 2 2) u v h r s M N
noncomputable def xorStage (h : ℕ) := seq (SigmaParallel.stage (OTP.otpMachine 0 h)) (route [h] (.reg 0))
def xorArg := tuple [.literal [],.reg 2,.reg 3]
noncomputable def orStage (u v h r s : ℕ) (M N : Machine) :=
  seq (save [u,v,h,h] xorArg (xorStage h)) (combine [h,u,v,h,h] (fan 1 2 4 0) u v h r s M N)

theorem combine_run (ks : List ℕ) (arg : Expr) (u v h r s : ℕ) (M N : Machine)
    (ws : List Wd) (hw : ws.map List.length=ks) (x y c d : Wd)
    (hx : x.length=u) (hy : y.length=v) (hc : c.length=h) (hd : d.length=h)
    (wire : eval id (encodeTuple ws) ws arg=encodeTuple [request x c,request y d])
    (hr : ∀ a∈(M.run (request x c)).support,a.length=r)
    (hs : ∀ a∈(N.run (request y d)).support,a.length=s) :
    (combine ks arg u v h r s M N).M.run (encodeTuple ws) = SigmaCompose.pair
      (M.run (request x c)) (N.run (request y d)) (fun a b => encodeTuple [a,b]) := by
  have rt := route_run ks arg ws hw
  rw [wire] at rt
  rw [combine,followed _ _ _ _ rt]
  apply SigmaParallel.run _ _ _ _ M N _ _ _ _ hr hs <;> simp [request,branchWidth, *] <;> omega

theorem and_run (u v h r s : ℕ) (M N : Machine) (x y c : Wd)
    (hx : x.length=u) (hy : y.length=v) (hc : c.length=h)
    (hr : ∀ a∈(M.run (request x c)).support,a.length=r)
    (hs : ∀ a∈(N.run (request y c)).support,a.length=s) :
    (andStage u v h r s M N).M.run (encodeTuple [x,y,c]) = SigmaCompose.pair
      (M.run (request x c)) (N.run (request y c)) (fun a b => encodeTuple [a,b]) := by
  apply combine_run _ _ _ _ _ _ _ _ _ _ (by simp [*]) _ _ _ _ hx hy hc hc _ hr hs
  simp [fan,args,request,eval,frame_id]

theorem xor_run (h : ℕ) (c d : Wd) (hc : c.length=h) (hd : d.length=h) :
    (xorStage h).M.run (encodeTuple [[],c,d])=PMF.pure (OTP.xorWord c d) := by
  have op := OTP.otpMachine_run 0 h [] c d (by simp [encodeTuple_cons,encodeTuple_nil,OTP.inLen,hc,hd];omega)
  rw [xorStage,followed _ _ _ _ op]
  simpa [eval] using route_run [h] (.reg 0) [OTP.xorWord c d] (by simp [hc])

theorem or_run (u v h r s : ℕ) (M N : Machine) (x y c d : Wd)
    (hx : x.length=u) (hy : y.length=v) (hc : c.length=h) (hd : d.length=h)
    (hr : ∀ a∈(M.run (request x d)).support,a.length=r)
    (hs : ∀ a∈(N.run (request y (OTP.xorWord c d))).support,a.length=s) :
    (orStage u v h r s M N).M.run (encodeTuple [x,y,c,d]) = SigmaCompose.pair
      (M.run (request x d)) (N.run (request y (OTP.xorWord c d))) (fun a b => encodeTuple [a,b]) := by
  let ws := [x,y,c,d]
  have hh := save_run [u,v,h,h] xorArg (xorStage h) ws (OTP.xorWord c d) (by simp [ws, *])
    (by simpa [xorArg,eval,ws] using xor_run h c d hc hd)
  rw [orStage,followed _ _ _ _ hh]
  apply combine_run _ _ _ _ _ _ _ _ _ _ (by simp [ws, *]) _ _ _ _ hx hy hd (by simp [hc]) _ hr hs
  simp [ws,fan,args,request,eval,frame_id]

def yes := encodeTuple [[true]]
def result (b : Bool) := encodeTuple [[b]]
noncomputable def verdict := seq (route [3,3] (tuple [.input,.literal (encodeTuple [yes,yes])])) (compareWords 14)

theorem verdict_run (a b : Bool) : verdict.M.run (encodeTuple [result a,result b]) =
    PMF.pure (result (a && b)) := by
  have rt := route_run [3,3] (tuple [.input,.literal (encodeTuple [yes,yes])]) [result a,result b]
    (by cases a <;> cases b <;> rfl)
  rw [verdict,followed _ _ _ _ rt]
  have eq := compare_run 14 (encodeTuple [result a,result b]) (encodeTuple [yes,yes])
    (by cases a <;> cases b <;> decide) (by decide)
  cases a <;> cases b <;> exact eq

/-- The two component verifiers return framed singleton bits. -/
theorem join_verdict (base : Stage) (x : Wd) (a b : Bool)
    (run : base.M.run x=PMF.pure (encodeTuple [result a,result b])) :
    (seq base verdict).M.run x=PMF.pure (result (a && b)) := by
  rw [followed _ _ _ _ run,verdict_run]

theorem or_verify (u v h : ℕ) (M N : Machine) (x y c d : Wd)
    (hx : x.length=u) (hy : y.length=v) (hc : c.length=h) (hd : d.length=h)
    (a b : Bool) (hl : M.run (request x d)=PMF.pure (result a))
    (hr : N.run (request y (OTP.xorWord c d))=PMF.pure (result b)) :
    (seq (orStage u v h 3 3 M N) verdict).M.run (encodeTuple [x,y,c,d])=PMF.pure (result (a && b)) := by
  apply join_verdict
  rw [or_run _ _ _ _ _ _ _ _ _ _ _ hx hy hc hd _ _,hl,hr]
  · simp [SigmaCompose.pair]
  · rw [hl];intro w hw;rw [PMF.mem_support_pure_iff] at hw;subst w;cases a <;> rfl
  · rw [hr];intro w hw;rw [PMF.mem_support_pure_iff] at hw;subst w;cases b <;> rfl

theorem and_verify (u v h : ℕ) (M N : Machine) (x y c : Wd)
    (hx : x.length=u) (hy : y.length=v) (hc : c.length=h)
    (a b : Bool) (hl : M.run (request x c)=PMF.pure (result a)) (hr : N.run (request y c)=PMF.pure (result b)) :
    (seq (andStage u v h 3 3 M N) verdict).M.run (encodeTuple [x,y,c])=PMF.pure (result (a && b)) := by
  apply join_verdict
  rw [and_run _ _ _ _ _ _ _ _ _ _ hx hy hc _ _,hl,hr]
  · simp [SigmaCompose.pair]
  · rw [hl];intro w hw;rw [PMF.mem_support_pure_iff] at hw;subst w;cases a <;> rfl
  · rw [hr];intro w hw;rw [PMF.mem_support_pure_iff] at hw;subst w;cases b <;> rfl

def limbs2 (a b : ℕ) := 2*a+2*b+2
def firstField (i t : ℕ) := Expr.payload t (.reg i)
def secondField (i t z : ℕ) := Expr.payload z (.drop (2*t+1) (.reg i))

theorem firstField_eval (ws : List Wd) (i : ℕ) (t z : Wd)
    (hit : ws[i]?.getD []=encodeTuple [t,z]) :
    eval id (encodeTuple ws) ws (firstField i t.length)=t := by
  simp only [firstField,eval,hit,encodeTuple_cons,id_eq,payload_frame]
theorem secondField_eval (ws : List Wd) (i : ℕ) (t z : Wd)
    (hit : ws[i]?.getD []=encodeTuple [t,z]) :
    eval id (encodeTuple ws) ws (secondField i t.length z.length)=z := by
  simp only [secondField,eval,hit,encodeTuple_cons,←length_frame,List.drop_left,id_eq,payload_frame]

/-- Pack public commitments separately from secret states or responses. The
optional last field is the simulated left challenge share of an OR proof. -/
def arrange (leftT rightT leftZ rightZ : ℕ) (share : Bool) :=
  let ts := tuple [firstField 0 leftT,firstField 1 rightT]
  let zs := [secondField 0 leftT leftZ,secondField 1 rightT rightZ]
  tuple [ts,tuple (if share then .reg 2::zs else zs)]

theorem arrange_eval (t s z w d : Wd) (share : Bool) :
    let ws := [encodeTuple [t,z],encodeTuple [s,w],d]
    eval id (encodeTuple ws) ws (arrange t.length s.length z.length w.length share) =
      encodeTuple [encodeTuple [t,s],encodeTuple (if share then [d,z,w] else [z,w])] := by
  let ws := [encodeTuple [t,z],encodeTuple [s,w],d]
  have a := firstField_eval ws 0 t z rfl
  have b := firstField_eval ws 1 s w rfl
  have c := secondField_eval ws 0 t z rfl
  have e := secondField_eval ws 1 s w rfl
  dsimp only [ws] at a b c e
  cases share <;> simp only [arrange,eval_tuple,Bool.false_eq_true,ite_false,ite_true,List.map_cons,List.map_nil,a,b,c,e]
  all_goals rfl

end Foundations.SigmaShares
