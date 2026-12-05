import Definitions.Def_Foundations_ThresholdGSFlatVector

/-! A shared response machine for both branches of every decryption call.
Its input includes the ordinary oracle's success bit; a rejected request
returns the encoded vector of empty responses. -/
set_option maxHeartbeats 1200000
namespace Foundations.ThresholdGSFlatSession
open SigabaNeo Cslib SigabaNeo.Lattices.Algo Cslib.Crypto.Protocols.SecretSharing
open ThresholdElGamalFull RSAHashWires RSAHashStages ShamirRoot ThresholdGSResponsePort ThresholdGSReduction
open ThresholdGSVectorGame (serialize WAdv project)
variable {q N m P : ℕ} [Fact q.Prime] [NeZero P]
variable (H : Subgroup (ZMod P)ˣ) (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N)) (num : Fin m ≃ L)
def ws (w b : ℕ) (v : H) (u : Option H) (ys : L → ZMod q) :=
  [encBit u.isSome,toBits w P,ThresholdRSAUnitTape.word w v.val,
    ThresholdRSAUnitTape.word w (u.getD 1).val,PrimeShamirTapeSchemes.pack b (ys ∘ num)]
def ks (w b m : ℕ) := 1::widths w b m
def selectArgs := tuple [.reg 1,.reg 2,.reg 3,.reg 4]
def empty (N : ℕ) := encodeTuple (List.replicate N ([] : List Bool))
noncomputable def stage (w b : ℕ) (bound : ℕ) (cert : (ThresholdGSFlatVector.machine p L num w b).cost≤bound) :=
  let ks' := ks w b m
  let yes := ShamirRoot.seq (route ks' selectArgs) ⟨_,bound,cert⟩
  let no := route ks' (.literal (empty N))
  branch (bytes ks') yes no

theorem response (w b B : ℕ) (cert : (ThresholdGSFlatVector.machine p L num w b).cost≤B)
    (hw : P<2^w) (hn : 1<P) (hb : 2*q≤2^b) (order : ∀ v : H,v^q=1)
    (v : H) (u : Option H) (ys : L → ZMod q) :
    (stage p L num w b B cert).M.run (encodeTuple (ws H L num w b v u ys)) =
      PMF.pure (serialize H w (fun i => u.map fun z => publicShares p L v z ys i)) := by
  let xs := ws H L num w b v u ys
  have lens : xs.map List.length=ks w b m := by simp [xs,ws,ks,widths,ThresholdRSAUnitTape.word,encBit]
  have bytes' : (encodeTuple xs).length=bytes (ks w b m) := by rw [enc_len,lens]
  change (stage p L num w b B cert).M.run (encodeTuple xs)=_
  rw [stage,branch_run _ _ _ _ bytes']
  have flag : SigabaNeo.Tape.hd (encodeTuple xs).tail=u.isSome := by cases u <;> rfl
  rw [flag]
  cases u with
  | none =>
    have h := route_run _ (.literal (empty N)) xs lens
    simpa [serialize,empty,RSAHashWires.eval,List.map_const'] using h
  | some z =>
    have r := route_run _ selectArgs xs lens
    have h := ThresholdGSFlatVector.law p L num w b hw hn hb v.val z.val (congrArg Subtype.val (order v)) ys
    have e (i : Fin N) : (publicShares p L v z ys i).val=publicShares p L v.val z.val ys i := by
      change H.subtype (publicShares p L v z ys i)=_
      simp only [publicShares,interpolateGroup,map_prod,map_pow]
      apply Finset.prod_congr rfl
      intro j _;cases j <;> rfl
    change (ShamirRoot.seq _ _).M.run _=_
    rw [followed _ _ _ _ r]
    simpa [xs,ws,selectArgs,RSAHashWires.eval,input,serialize,e] using h

variable {M C D K : Type} [DecidableEq D]
noncomputable def oracle (w b B : ℕ) (cert : (ThresholdGSFlatVector.machine p L num w b).cost≤B)
    (ys : L → ZMod q) (O : (z : Q M H C D) → StateT (Finset D) PMF (Repl H C (Option H) z)) :
    (z : Q M H C D) → StateT (Finset D) PMF (Repl H C (List Bool) z)
  | .inl x,s => O (.inl x) s
  | .inr (ct,d),s => (O (.inr (ct,d)) s).bind fun z =>
      ((stage p L num w b B cert).M.run (encodeTuple (ws H L num w b ct.1 z.1 ys))).map (fun a => (a,z.2))

theorem adaptive (w b B : ℕ) (cert : (ThresholdGSFlatVector.machine p L num w b).cost≤B)
    (hw : P<2^w) (hn : 1<P) (hb : 2*q≤2^b) (order : ∀ v : H,v^q=1) (hL : L.card=p.threshold)
    (c : ThresholdElGamalFull.Cipher H M C K) (tag : H → D → H) (g : H) (A : WAdv (q:=q) H L M C D) (bit : Bool) :
    let val := validTag (q:=q) g tag
    ((Probability.PMF.uniformOfFintype (ZMod q)).bind fun a =>
      (Probability.PMF.uniformOfFintype (Shamir.Randomness p)).bind fun r =>
        let pk := power g a
        let ys := fun j : L => Shamir.share p r 0 j
        ProbOracleComp.runWith (oracle H p L num w b B cert ys
          (ThresholdGSReduction.oracle (q:=q) c tag val g pk bit none (fun v => some (power v a))))
          (A pk (publicShares p L g pk ys) ys) ∅) =
      threshold p L c tag val g (fun pk vk ys => ProbOracleComp.simulate (project H w) (A pk vk ys)) bit := by
  have eq (ys : L → ZMod q) (O : (z : Q M H C D) → StateT (Finset D) PMF (Repl H C (Option H) z)) :
      oracle H p L num w b B cert ys O=ThresholdGSVectorGame.compiled H p L num w b ys O := by
    funext z s
    cases z with
    | inl x => rfl
    | inr x =>
      rcases x with ⟨ct,d⟩
      unfold oracle ThresholdGSVectorGame.compiled
      apply congrArg (PMF.bind _)
      funext z
      exact congrArg (PMF.map (fun a => (a,z.2))) ((response H p L num w b B cert hw hn hb order ct.1 z.1 ys).trans
        (ThresholdGSVectorGame.vector_run H p L num w b hw hn hb order ct.1 z.1 ys).symm)
  simp only [eq]
  exact ThresholdGSVectorGame.adaptive H p L num w b hw hn hb order hL c tag g A bit

end Foundations.ThresholdGSFlatSession
