import Definitions.Def_Foundations_SigmaSharesCost

/-! # OR prover response for either choice of witness
The first three fields form the saved state (fake share, left state, right
state). The verifier challenge is appended to this state. Only the real
branch runs its response machine; the simulated answer is already present. -/
namespace Foundations.SigmaOrResponse
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib SigmaShares ShamirRoot GQTape RSAHashWires RSAHashStages
def res (left : Bool) (d e x y z : Wd) := if left then encodeTuple [e,z,y] else encodeTuple [d,x,z]
def out (left : Bool) := if left then tuple [.reg 1,.reg 0,.reg 4] else tuple [.reg 2,.reg 3,.reg 0]
def source (left : Bool) := args (if left then 2 else 3) 0
def xorInput := tuple [.literal [],.reg 3,.reg 0]
noncomputable def respond (left : Bool) (h a b k : ℕ) (M : Machine) :=
  seq (save [h,a,b,h] xorInput (xorStage h))
    (seq (save [h,h,a,b,h] (source left) (SigmaParallel.stage M)) (route [k,h,h,a,b,h] (out left)))

theorem run_response (left : Bool) (h a b k : ℕ) (M : Machine) (d x y c : Wd)
    (hd : d.length=h) (hx : x.length=a) (hy : y.length=b) (hc : c.length=h)
    (hk : ∀ z∈(M.run (SigmaShares.request (if left then x else y) (OTP.xorWord c d))).support,z.length=k) :
    (respond left h a b k M).M.run (encodeTuple [d,x,y,c]) =
      (M.run (SigmaShares.request (if left then x else y) (OTP.xorWord c d))).map (res left d (OTP.xorWord c d) x y) := by
  let e := OTP.xorWord c d
  have he : e.length=h := by simp [e,hc]
  have X := save_run [h,a,b,h] xorInput (xorStage h) [d,x,y,c] e (by simp [*])
    (by simpa [xorInput,eval,e] using xor_run h c d hc hd)
  have Y := save_law [h,h,a,b,h] (source left) (SigmaParallel.stage M) [e,d,x,y,c] (by simp [*])
  have E : eval id (encodeTuple [e,d,x,y,c]) [e,d,x,y,c] (source left)=SigmaShares.request (if left then x else y) e := by
    cases left <;> simp [source,args,SigmaShares.request,eval,frame_id]
  rw [E] at Y
  rw [respond,followed _ _ _ _ X,ShamirRoot.seq,Machine.run_andThenLin,Y,PMF.bind_map,←PMF.bind_pure_comp]
  apply RSATDF.MachAssembly.bind_congr_support
  intro z hz
  have len := hk z hz
  have rt := route_run [k,h,h,a,b,h] (out left) [z,e,d,x,y,c] (by simp [*])
  change (route _ _).M.run (encodeTuple [z,e,d,x,y,c])=PMF.pure (res left d e x y z)
  cases left <;> simpa [out,res,eval] using rt
end Foundations.SigmaOrResponse
