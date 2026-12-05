import Definitions.Def_Foundations_ThresholdGSFlatVector
import Definitions.Def_Foundations_ThresholdVESSBitPlan

/-! Tape implementation of bitwise encrypted Shamir sharing in a modular
unit group. Public recipient keys, coefficients and all bit-encryption coins
are input words. The dealer computes the shares before forming the public
commitments and both ElGamal components for every bit of every share. -/
set_option maxHeartbeats 1400000
namespace Foundations.ThresholdVESSBoardTape
open SigabaNeo Cslib SigabaNeo.Lattices.Algo ThresholdElGamalFull RSAHashWires RSAHashStages ShamirRoot
open PrimeShamirTapeSchemes ThresholdGSFlatVector
variable {q k N P : ℕ} [Fact q.Prime] [NeZero P]
abbrev Job (k N b : ℕ) := Fin k ⊕ (Fin N × Fin b × Bool)
def roster (k N b : ℕ) : List (Job k N b) := (List.finRange k).map Sum.inl ++
  (List.finRange N).flatMap (fun i => (List.finRange b).flatMap (fun j => [Sum.inr (i,j,false),Sum.inr (i,j,true)]))
def flat {n : ℕ} (f : Fin n → List Bool) := (List.ofFn f).flatten
theorem field {n w : ℕ} (f : Fin n → List Bool) (h : ∀ j,(f j).length=w) (i : Fin n) :
    ((flat f).drop (i.val*w)).take w=f i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [show flat f=f 0++flat (fun j => f j.succ) by simp [flat,List.ofFn_succ]]
    induction i using Fin.cases with
    | zero => simp [List.take_append,h]
    | succ j =>
      have e : (f 0).drop (j.val*w+w)=[] := List.drop_eq_nil_iff.mpr (by rw [h];omega)
      simpa [Nat.succ_mul,List.drop_append,h,e] using ih (fun v => f v.succ) (fun v => h v.succ) j

def read (w off reg : ℕ) : Expr := .take w (.drop off (.reg reg))
def packedBit (b : ℕ) (i : Fin N) (j : Fin b) : Expr :=
  .cat (.take 1 (.drop j.val (read b (i.val*b) 0))) (.literal (List.replicate (b-1) false))
theorem onebit (b a : ℕ) (i : Fin b) :
    ((toBits b a).drop i.val).take 1=[ThresholdVESSBitPlan.bits b a i] := by
  induction b generalizing a with
  | zero => exact i.elim0
  | succ b ih =>
    induction i using Fin.cases with
    | zero => rfl
    | succ i => simpa [toBits,ThresholdVESSBitPlan.bits] using ih (a/2) i

theorem pad (b : ℕ) (pos : 0<b) (z : Bool) :
    z::List.replicate (b-1) false=toBits b (ThresholdVESSBitPlan.digit (q:=q) z).val := by
  have z0 (n : ℕ) : toBits n 0=List.replicate n false := by
    induction n with
    | zero => rfl
    | succ n ih => simp [toBits,ih,List.replicate_succ]
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  cases z <;> simp [ThresholdVESSBitPlan.digit,toBits,z0,ZMod.val_one]

def source (P w b : ℕ) (j : Job k N b) :=
  let z := Expr.literal (toBits b 0)
  match j with
  | .inl s => tuple [.literal (toBits w P),.reg 1,.reg 1,z,read b (s.val*b) 2]
  | .inr (i,j,f) =>
    let u := read w (i.val*w) 3
    let r := read b ((i.val*b+j.val)*b) 4
    tuple [.literal (toBits w P),.reg 1,u,if f then r else z,if f then packedBit b i j else r]

def coin {b : ℕ} (r : Fin (N*b) → ZMod q) (i : Fin N) (j : Fin b) :=
  r ⟨i.val*b+j.val,by have := Nat.mul_le_mul_right b i.isLt;rw [Nat.succ_mul] at this;omega⟩
def output (g : (ZMod P)ˣ) (pk : Fin N → (ZMod P)ˣ) (x : Fin N → ZMod q) (a : Fin k → ZMod q)
    {b : ℕ} (r : Fin (N*b) → ZMod q) : Job k N b → (ZMod P)ˣ
  | .inl s => power g (a s)
  | .inr (i,j,false) => power g (coin r i j)
  | .inr (i,j,true) => power (pk i) (coin r i j)*power g (ThresholdVESSBitPlan.digit (q:=q)
      (ThresholdVESSBitPlan.bits b (ThresholdFeldmanSharing.share a (x i)).val j))
def widths (N k w b : ℕ) := [w,b*k,w*N,b*(N*b)]
noncomputable def tape (x : Fin N → ZMod q) (k P w b : ℕ) :=
  let js := roster k N b
  let sh := dots b (fun (i : Fin N) (j : Fin k) => x i ^ j.val)
  let Q := ShamirRoot.seq (save (widths N k w b) (.reg 1) sh)
    (route (b*N::widths N k w b) (tuple (js.map (source P w b))))
  Q.M.andThenLin (GenericThresholdSig.MapTape.applyAll (worker w b).M
    (GGMHM.idM (js.length*(2*w+1))) (room w b js.length) js.length)

theorem run (w b : ℕ) (hw : P<2^w) (hn : 1<P) (hb : 2*q≤2^b) (g : (ZMod P)ˣ) (pk : Fin N → (ZMod P)ˣ)
    (x : Fin N → ZMod q) (a : Fin k → ZMod q) (r : Fin (N*b) → ZMod q) :
    (tape x k P w b).run (encodeTuple [ThresholdRSAUnitTape.word w g,pack b a,
      flat (fun i => ThresholdRSAUnitTape.word w (pk i)),pack b r]) =
      PMF.pure (encodeTuple ((roster k N b).map fun j => ThresholdRSAUnitTape.word w (output g pk x a r j))) := by
  let W := ThresholdRSAUnitTape.word (n:=P) w
  let y := fun i => ThresholdFeldmanSharing.share a (x i)
  let ws := [W g,pack b a,flat (fun i => W (pk i)),pack b r]
  let rs := pack b y::ws
  let jobs := roster k N b
  let arg := fun j : Job k N b => eval id (encodeTuple rs) rs (source P w b j)
  let out := fun j => W (output g pk x a r j)
  have wlen (z : (ZMod P)ˣ) : (W z).length=w := by simp [W,ThresholdRSAUnitTape.word]
  have lens : ws.map List.length=widths N k w b := by
    simp [ws,widths,wlen,flat,List.length_flatten,List.map_ofFn,Function.comp_def,Nat.mul_comm]
  have extlen : rs.map List.length=b*N::widths N k w b := by simp [rs,lens]
  have dr := dot_run b hb (fun i (j : Fin k) => x i ^ j.val) a
  have dr' : (dots b (fun i (j : Fin k) => x i^j.val)).M.run (pack b a)=PMF.pure (pack b y) := by
    simpa only [y,ThresholdFeldmanSharing.share,mul_comm] using dr
  have sv := save_run _ (.reg 1) _ ws (pack b y) lens dr'
  have rt := route_run _ (tuple (jobs.map (source P w b))) rs extlen
  have qr : eval id (encodeTuple rs) rs (tuple (jobs.map (source P w b)))=encodeTuple (jobs.map arg) := by simp [arg,List.map_map,Function.comp_def]
  rw [qr] at rt
  have each (j : Job k N b) : ∃ (v u : (ZMod P)ˣ) (c d : ZMod q),
      arg j=encodeTuple (words w b v u c d) ∧ output g pk x a r j=power u c*power v d := by
    cases j with
    | inl s =>
      refine ⟨g,g,0,a s,?_,?_⟩
      · simp [arg,source,words,rs,ws,read,eval,slice,W]
      · simp [output,power]
    | inr z =>
      rcases z with ⟨i,j,f⟩
      let R := coin r i j
      have rr : ((pack b r).drop ((i.val*b+j.val)*b)).take b=toBits b R.val := slice b r ⟨_,by
        have := Nat.mul_le_mul_right b i.isLt;rw [Nat.succ_mul] at this;omega⟩
      have pp := field (fun i => W (pk i)) (fun i => wlen _) i
      cases f
      · refine ⟨g,pk i,0,R,?_,?_⟩
        · simp [arg,source,words,rs,ws,read,eval,rr,pp,W]
        · simp [output,R,power]
      · let d := ThresholdVESSBitPlan.digit (q:=q) (ThresholdVESSBitPlan.bits b (y i).val j)
        refine ⟨g,pk i,R,d,?_,rfl⟩
        simp [arg,source,words,rs,ws,read,packedBit,eval,rr,pp,slice,onebit,pad (q:=q) b (Nat.zero_lt_of_lt j.isLt),W,d]
  have runs : (jobs.map arg).map (worker w b).M.run=(jobs.map out).map PMF.pure := by
    simp only [List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro j _
    obtain ⟨v,u,c,d,ha,ho⟩ := each j
    rw [ha,worker_run w b hw hn (by omega)]
    simp [out,ho,W]
  have cap : (encodeTuple (jobs.map arg)).length≤room w b jobs.length := by
    apply GenericThresholdDec.tuple_bound _ _ _ (by simp)
    intro s hs
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hs
    obtain ⟨v,u,c,d,ha,_⟩ := each j
    rw [ha,enc_len];simp [words,ThresholdRSAUnitTape.word]
  have finish := GenericThresholdSig.MapTape.applyAll_run (worker w b).M
    (GGMHM.idM (jobs.length*(2*w+1))) (jobs.map arg) _ cap
  rw [List.length_map,runs,GenericThresholdDec.seq_pure,PMF.pure_bind,GGMHM.run_idM] at finish
  · change (tape x k P w b).run (encodeTuple ws)=_
    rw [tape,Machine.run_andThenLin,followed _ _ _ _ sv,rt,PMF.pure_bind]
    exact finish
  · apply GenericThresholdDec.tuple_bound _ _ _ (by simp)
    intro z hz
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    exact (wlen _).le

end Foundations.ThresholdVESSBoardTape
