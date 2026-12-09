import Definitions.Def_Foundations_BonehBoyenKDFGate
import Definitions.Def_Foundations_BonehBoyenSearchWrapper

/-! # Clocked selective-header gate on native KDF tickets
The adapter opens the two nested tuple frames, runs the pairing test, and
returns a framed header and key on a match, or the empty word on a miss.
The public shift point is a single fixed-width program literal.
-/
namespace Foundations.BonehBoyen.KDFTicket
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib PuncturedPoints
open RSAHashStages RSAHashWires ShamirRoot
def tw (P : CP) := 4*P.val.curve.width+1
def ks (P : CP) (H k : ℕ) := [(KDF.paramsWord (SelectiveKDF.params P H k)).length,bytes [tw P,tw P],k]
def coordinates (P : CP) : Expr × Expr :=
  (.payload (tw P) (.reg 1),.payload (tw P) (.drop (2*tw P+1) (.reg 1)))
def args (P : CP) (κ : F P) := tuple [
  tuple [.literal (P.val.g1 1),(coordinates P).2],
  tuple [.literal (P.val.g1 κ.val),(coordinates P).1]]
noncomputable def pred (P : CP) (H k : ℕ) (κ : F P) (E : Evaluator P.val) :=
  ShamirRoot.seq (route (ks P H k) (args P κ)) (ShamirRoot.seq (KDFGate.gate P E) (route [1] (.reg 0)))
noncomputable def format (P : CP) (H k : ℕ) (κ : F P) (E : Evaluator P.val) :=
  CurveCase.chooseBranch (ks P H k) (pred P H k κ E)
    (route (ks P H k) (tuple [.reg 1,.reg 2])) (route (ks P H k) (.literal []))

theorem run (P : CP) (H k : ℕ) (κ r s : F P) (E : Evaluator P.val) (key : Word) (hk : key.length=k) :
    let hdr := SelectiveKDF.X P (r,s)
    (format P H k κ E).M.run (encodeTuple [KDF.paramsWord (SelectiveKDF.params P H k),hdr,key]) =
      PMF.pure (if s=κ*r then encodeTuple [hdr,key] else []) := by
  dsimp only
  let x := P.val.g2 r.val
  let y := P.val.g2 s.val
  let ws := [KDF.paramsWord (SelectiveKDF.params P H k),encodeTuple [x,y],key]
  have hx : x.length=tw P := SearchWrapper.twistLen .. 
  have hy : y.length=tw P := SearchWrapper.twistLen .. 
  have lengths : ws.map List.length=ks P H k := by simp [ws,ks,enc_len,hx,hy,hk]
  have coords : unpack false [tw P,tw P] (encodeTuple [x,y])=[x,y] := by
    simpa only [List.map_cons,List.map_nil,hx,hy] using unpack_encode [x,y]
  simp only [unpack,List.cons.injEq,and_true] at coords
  have pre := route_run _ (args P κ) ws lengths
  have arg : eval id (encodeTuple ws) ws (args P κ)=KDFGate.input P κ x y := by
    simp [args,coordinates,ws,eval_tuple,eval,KDFGate.input,coords.1,coords.2]
  have gu := KDFGate.run P E κ r s
  have bit : (pred P H k κ E).M.run (encodeTuple ws)=PMF.pure [decide (s=κ*r)] := by
    rw [pred,followed _ _ _ _ (pre.trans (congrArg PMF.pure arg)),followed _ _ _ _ gu,
      route_run _ _ [[decide (s=κ*r)]] (by simp)];rfl
  change (format P H k κ E).M.run (encodeTuple ws)=_
  rw [format,CurveCase.run_branch _ _ _ _ ws lengths _ bit]
  by_cases h : s=κ*r <;> simp only [h,decide_true,decide_false,ite_true,ite_false,Bool.false_eq_true]
  all_goals rw [route_run _ _ ws lengths];simp [ws,x,y,eval_tuple,eval,SelectiveKDF.X,h]

noncomputable def resume {α : Type} (run : Word → Word → Word → PMF α) (w : Word) : PMF (Option α) :=
  match decodeArgs 2 w with
  | some [xy,k] => match decodeArgs 2 xy with
    | some [x,y] => (run x y k).map some
    | _ => PMF.pure none
  | _ => PMF.pure none

theorem compiled (P : CP) (p : IBE.Params) (C : Selective.Components) (H k : ℕ) (κ : F P)
    (E : Evaluator P.val) (wd : KDF.WellDefined (SelectiveKDF.params P H k) C.kdf)
    (fake b : Bool) (decode : Word → Option (F P)) (A : Machine 3) (out : Word × Option (F P × Bool)) :
    let client := SelectiveKDF.client P p C decode κ b A
    (((KDF.challenge (SelectiveKDF.params P H k) C.kdf fake).bind (format P H k κ E).M.run).bind
        (resume client)) (some out) =
      (P.val.q : ENNReal)⁻¹*SelectiveKDF.matched P H k C.kdf fake κ client out := by
  let client := SelectiveKDF.client P p C decode κ b A
  apply Eq.trans _ (KDFGate.adaptive P p E C H k fake b κ decode A out)
  apply congrArg (fun D : PMF (Option (Word × Option (F P × Bool))) => D (some out))
  rw [PMF.bind_bind,SelectiveKDF.challenge P H k C.kdf fake (KDFGate.public_injective P) (KDFGate.target_injective P)]
  simp only [PMF.bind_bind,PMF.bind_map,Function.comp_def]
  apply RSATDF.MachAssembly.bind_congr_support;intro r _
  apply RSATDF.MachAssembly.bind_congr_support;intro s _
  apply RSATDF.MachAssembly.bind_congr_support
  intro key hk
  have len : key.length=k := by
    obtain ⟨z,_,hz⟩ := (PMF.mem_support_bind_iff ..).mp hk
    cases fake with
    | true => exact BitString.length_of_mem_support_uniformList hz
    | false =>
      exact ElGamal.length_of_mem_support_eval wd (Finset.mem_image_of_mem _ (Finset.mem_univ (r,s)))
        (Finset.mem_image_of_mem _ (Finset.mem_univ z)) hz
  rw [run P H k κ r s E key len]
  simp only [SelectiveKDF.X,SelectiveKDF.parsed,KDFGate.law,PMF.pure_bind,decide_eq_true_eq]
  by_cases same : s=κ*r
  · simp only [same,ite_true]
    unfold resume
    rw [show decodeArgs 2 (encodeTuple [encodeTuple [P.val.g2 r.val,P.val.g2 (κ*r).val],key])=
      some [encodeTuple [P.val.g2 r.val,P.val.g2 (κ*r).val],key] from
      CPACipher.decodeArgs_encodeTuple [encodeTuple [P.val.g2 r.val,P.val.g2 (κ*r).val],key]]
    dsimp only
    rw [show decodeArgs 2 (encodeTuple [P.val.g2 r.val,P.val.g2 (κ*r).val])=some [P.val.g2 r.val,P.val.g2 (κ*r).val]
      from CPACipher.decodeArgs_encodeTuple [P.val.g2 r.val,P.val.g2 (κ*r).val]]
  · simp only [same,ite_false]
    have empty : decodeArgs 2 []=none := by
      unfold decodeArgs
      apply dif_neg
      rintro ⟨_ | ⟨w,ws⟩,hl,he⟩
      · simp at hl
      · have hh := congrArg List.length he
        simp [encodeTuple_cons] at hh
    rw [resume,empty]

noncomputable def overhead (P : CP) (H k : ℕ) (κ : F P) (E : Evaluator P.val) :=
  500000*(format P H k κ E).bound

/-- The native KDF assumption transfers to the complete filtered ticket
distribution; malformed lengths on real KDF outputs can be handled before
using the more precise accepted-mass law. -/
theorem bits (P : CP) (H k s : ℕ) (κ : F P) (E : Evaluator P.val) (I : Impl KDF.sig)
    (secure : KDF.SecureKDF (SelectiveKDF.params P H k) I)
    (budget : 2^s*overhead P H k κ E≤2^H) (A : Machine) :
    let D := fun b => (KDF.challenge (SelectiveKDF.params P H k) I b).bind (format P H k κ E).M.run
    IndistBits s A.cost (A.acceptProb (D false)) (A.acceptProb (D true)) := by
  let S := format P H k κ E
  let B := S.M.andThenLin A
  have law (b : Bool) : KDF.kdfProb (SelectiveKDF.params P H k) I b B =
      A.acceptProb ((KDF.challenge (SelectiveKDF.params P H k) I b).bind S.M.run) := by
    have eq : KDF.kdfProb (SelectiveKDF.params P H k) I b B =
        B.acceptProb (KDF.challenge (SelectiveKDF.params P H k) I b) := by
      unfold KDF.kdfProb prob Machine.acceptProb
      rw [←PMF.toOuterMeasure_apply_singleton];rfl
    exact eq.trans (Machine.acceptProb_andThenLin ..)
  have h := secure B
  rw [law,law] at h
  have hc : B.cost≤overhead P H k κ E*A.cost := (Machine.cost_andThenLin_le_mul S.M A).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ S.cost))
  change WinBits s A.cost _
  apply NumberKit.winBits_of_reduction (c:=1) (δ:=0) (by norm_num) (by norm_num) A.one_le_cost
    (by simp [S]) hc h
  simp only [one_mul,mul_zero,add_zero]
  exact_mod_cast budget
end Foundations.BonehBoyen.KDFTicket
