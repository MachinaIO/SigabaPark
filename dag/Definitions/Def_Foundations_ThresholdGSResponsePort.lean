import Definitions.Def_Foundations_PrimeShamirTapeSchemes
import Definitions.Def_Foundations_ThresholdGSReduction
import Definitions.Def_Foundations_ThresholdRSAAuxPort

/-! Sections 22.3.3 and 22.3.6. A GS share response at an addressed server
is computed from the ordinary decryption reply u, the ciphertext base v
and the secret field values of the corrupted players. A field dot product
combines the corrupted interpolation coefficients before two group powers.
The public coalition and addressed position determine the code. -/
namespace Foundations.ThresholdGSResponsePort
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib.Crypto.Protocols.SecretSharing
open ThresholdElGamalFull RSAHashWires RSAHashStages ShamirRoot PrimeShamirTapeSchemes
variable {q N m P : ℕ} [Fact q.Prime] [NeZero P]
variable (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N)) (num : Fin m ≃ L) (i : Fin N)

noncomputable def wt (j : Option L) := (Lagrange.basis Finset.univ (node p L) j).eval (p.point i)
noncomputable def coef := fun j : Fin m => wt p L i (some (num j))
noncomputable def dot (ys : L → ZMod q) := ∑ j, coef p L num i j * ys (num j)

theorem formula {G : Type} [CommGroup G] (v u : G) (hv : v^q=1) (ys : L → ZMod q) :
    publicShares p L v u ys i = power u (wt p L i none) * power v (dot p L num i ys) := by
  unfold publicShares interpolateGroup
  rw [Fintype.prod_option]
  congr 1
  let n := ∑ j : L,(ys j).val*(wt p L i (some j)).val
  have hfield : (n:ZMod q)=dot p L num i ys := by
    change ((∑ j : L,(ys j).val*(wt p L i (some j)).val : ℕ):ZMod q)=_
    push_cast
    simp only [ZMod.natCast_zmod_val]
    rw [← num.sum_comp (fun j => ys j*wt p L i (some j))]
    simp [dot,coef,mul_comm]
  have modpow : v^(n%q)=v^n := by
    conv_rhs => rw [← Nat.mod_add_div n q,pow_add,pow_mul,hv,one_pow,mul_one]
  change (∏ j : L,(v^(ys j).val)^(wt p L i (some j)).val)=v^(dot p L num i ys).val
  simp only [← pow_mul,Finset.prod_pow_eq_pow_sum]
  rw [← hfield,ZMod.val_natCast,modpow]

def widths (w b m : ℕ) := [w,w,w,b*m]
noncomputable def fieldStage (b : ℕ) : Stage :=
  ⟨recovery b (coef p L num i),1000000000000000000*(b*m+PrimeShamirTape.work b (b*m) 1 0+10)^3,recovery_cost ..⟩
def firstArg (w b : ℕ) (a : ZMod q) := tuple [.reg 1,.literal (toBits w 1),.reg 3,.literal (toBits b a.val)]
def secondArg := tuple [.reg 2,.reg 0,.reg 3,.reg 1]
noncomputable def port (w b : ℕ) :=
  let ks := widths w b m
  ShamirRoot.seq (save ks (.reg 3) (fieldStage p L num i b)) (ShamirRoot.seq
    (save (b::ks) (firstArg w b (wt p L i none)) (ThresholdRSAAuxPort.rsa w b))
    (ShamirRoot.seq (route (w::b::ks) secondArg) (ThresholdRSAAuxPort.rsa w b)))

theorem raised (w b : ℕ) (hw : P<2^w) (hn : 1<P) (hq : q≤2^b)
    (y v : (ZMod P)ˣ) (a : ZMod q) :
    (ThresholdRSAAuxPort.rsa w b).M.run (AccumulatorPower.input w b P (y:ZMod P).val (v:ZMod P).val a.val)=
      PMF.pure (ThresholdRSAUnitTape.word w (y*power v a)) := by
  have h := AccumulatorPower.run_machine w b P (y:ZMod P).val (v:ZMod P).val a.val hw (ZMod.val_lt _) (ZMod.val_lt _) (a.val_lt.trans_le hq)
  have e : (((y*power v a : (ZMod P)ˣ):ZMod P)).val = ((y:ZMod P).val*(v:ZMod P).val^a.val)%P := by
    rw [← ZMod.val_natCast P,Nat.cast_mul,Nat.cast_pow,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val];rfl
  rw [ThresholdRSAAuxPort.rsa,followed _ _ _ _ h,← e]
  exact AccumulatorBinding.unbox_run ..

def input (w b : ℕ) (v u : (ZMod P)ˣ) (ys : L → ZMod q) :=
  encodeTuple [toBits w P,ThresholdRSAUnitTape.word w v,ThresholdRSAUnitTape.word w u,pack b (ys ∘ num)]

theorem run (w b : ℕ) (hw : P<2^w) (hn : 1<P) (hb : 2*q≤2^b)
    (v u : (ZMod P)ˣ) (hv : v^q=1) (ys : L → ZMod q) :
    (port p L num i w b).M.run (input L num w b v u ys)=
      PMF.pure (ThresholdRSAUnitTape.word w (publicShares p L v u ys i)) := by
  let W := ThresholdRSAUnitTape.word (n:=P) w
  let f := wt p L i none
  let a := dot p L num i ys
  let ws := [toBits w P,W v,W u,pack b (ys ∘ num)]
  let y := power u f
  have hl : ws.map List.length=widths w b m := by simp [ws,W,ThresholdRSAUnitTape.word,widths]
  have hl' : (toBits b a.val::ws).map List.length=b::widths w b m := by simp [hl]
  have hl'' : (W y::toBits b a.val::ws).map List.length=w::b::widths w b m := by simp [W,ThresholdRSAUnitTape.word,hl']
  have S := save_run _ (.reg 3) (fieldStage p L num i b) ws (toBits b a.val) hl
    (recover hb (coef p L num i) (ys ∘ num))
  have h := raised w b hw hn (by omega) (1:(ZMod P)ˣ) u f
  simp only [Units.val_one,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hn,one_mul] at h
  have E : eval id (encodeTuple (toBits b a.val::ws)) (toBits b a.val::ws) (firstArg w b f)=
    AccumulatorPower.input w b P 1 (u:ZMod P).val f.val := by simp [firstArg,eval,ws,W,ThresholdRSAUnitTape.word,AccumulatorPower.input]
  rw [← E] at h
  have S' := save_run _ _ _ _ _ hl' h
  have S'' := route_run _ secondArg _ hl''
  have E' : eval id (encodeTuple (W y::toBits b a.val::ws)) (W y::toBits b a.val::ws) secondArg=
    AccumulatorPower.input w b P (y:ZMod P).val (v:ZMod P).val a.val := rfl
  rw [E'] at S''
  change (port p L num i w b).M.run (encodeTuple ws)=_
  rw [port,followed _ _ _ _ S,followed _ _ _ _ S',followed _ _ _ _ S'',raised w b hw hn (by omega),formula p L num i v u hv ys]

noncomputable def budget (w b m : ℕ) :=
  let ks := widths w b m
  let x := Expr.cat (.framed (.reg 3)) .input
  let first := 500000*(route ks x).bound*(Carry.onFirstFactor (width (bytes ks) ks x)*
    (1000000000000000000*(b*m+PrimeShamirTape.work b (b*m) 1 0+10)^3))
  let arg := tuple [.reg 1,.literal (toBits w 1),.reg 3,.literal (toBits b 0)]
  500000*first*(500000*(save (b::ks) arg (ThresholdRSAAuxPort.rsa w b)).bound*
    (500000*(route (w::b::ks) secondArg).bound*(ThresholdRSAAuxPort.rsa w b).bound))

theorem cost (w b : ℕ) : (port p L num i w b).M.cost ≤ budget w b m := by
  apply (port p L num i w b).cost.trans_eq
  simp only [budget,port,fieldStage,firstArg,ShamirRoot.seq,save,first,route,routeN,width,tuple,length_toBits]

end Foundations.ThresholdGSResponsePort
