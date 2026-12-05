import Definitions.Def_Foundations_BonehBoyenGraphKDF
import Definitions.Def_Foundations_SigmaAndABI
import Definitions.Def_Foundations_CramerShoup_Kit

/-! # Ordinary product-domain KDF security for a target-only derivation
For KDFs deriving the key from the secret target, an ordinary KDF ticket
can be relabelled with any public ciphertext header. A bounded literal
stores one header in the reduction. Averaging its choice recovers the
entire correlated distribution, without rejection or scalar recovery.
The installed adapter makes this subclass explicit at the primitive ABI.
-/
namespace Foundations.BonehBoyen.TargetKey
open SigabaNeo SigabaNeo.Tape.Prog Cslib PuncturedPoints
open ShamirRoot RSAHashWires RSAHashStages
abbrev par := SelectiveKDF.params

def independent (P : CP) (H k : ℕ) (I : Impl KDF.sig) := ∀ (r s u v z : F P),
  KDF.eval (par P H k) I (SelectiveKDF.X P (r,s)) (SelectiveKDF.Y P z)=
  KDF.eval (par P H k) I (SelectiveKDF.X P (u,v)) (SelectiveKDF.Y P z)

def hdrLen (P : CP) := bytes [KDFTicket.tw P,KDFTicket.tw P]
theorem hdr_length (P : CP) (r s : F P) : (SelectiveKDF.X P (r,s)).length=hdrLen P := by
  rw [SelectiveKDF.X,enc_len]
  simp only [List.map_cons,List.map_nil,SearchWrapper.twistLen];rfl

noncomputable def strip (P : CP) (H k : ℕ) := route
  [(KDF.paramsWord (par P H k)).length,hdrLen P,2*P.val.curve.width*P.val.n]
  (tuple [.reg 0,.literal [],.reg 2])

noncomputable def install (P : CP) (H k : ℕ) (J : Impl KDF.sig) : Impl KDF.sig where
  machine i := (strip P H k).M.andThenLin (J.machine i)
  deterministic i hi := Carry.deterministic_andThenLin _ _ (SigmaAndABI.route_det _ _) (J.deterministic i hi)

theorem derive (P : CP) (H k : ℕ) (J : Impl KDF.sig) (r s z : F P) :
    KDF.eval (par P H k) (install P H k J) (SelectiveKDF.X P (r,s)) (SelectiveKDF.Y P z)=
    KDF.eval (par P H k) J [] (SelectiveKDF.Y P z) := by
  let ws := [KDF.paramsWord (par P H k),SelectiveKDF.X P (r,s),SelectiveKDF.Y P z]
  have len : ws.map List.length=[(KDF.paramsWord (par P H k)).length,hdrLen P,2*P.val.curve.width*P.val.n] := by
    simp [ws,hdr_length,SelectiveKDF.Y,DBDHWrapper.gt_length]
  have h := route_run _ (tuple [.reg 0,.literal [],.reg 2]) ws len
  have run : (strip P H k).M.run (encodeTuple ws)=
      PMF.pure (encodeTuple [KDF.paramsWord (par P H k),[],SelectiveKDF.Y P z]) :=
    h.trans (by simp [ws,eval_tuple,eval])
  unfold KDF.eval out1 Impl.run
  simp only [install,Machine.run_andThenLin]
  rw [run,PMF.pure_bind]

theorem installed (P : CP) (H k : ℕ) (J : Impl KDF.sig) : independent P H k (install P H k J) := by
  intro r s u v z
  rw [derive,derive]

def patch (h : Word) := tuple [.reg 0,.literal h,.reg 2]
noncomputable def relabel (P : CP) (H k : ℕ) (h : Word) := route (KDFTicket.ks P H k) (patch h)
def ticket (P : CP) (H k : ℕ) (h key : Word) := encodeTuple [KDF.paramsWord (par P H k),h,key]
noncomputable def fixed (P : CP) (H k : ℕ) (I : Impl KDF.sig) (b : Bool) (κ r : F P) :=
  (SelectiveKDF.keyLaw P H k I b r (κ*r)).map (ticket P H k (GraphKDF.header P κ r))

theorem rewrite_header (P : CP) (H k : ℕ) (I : Impl KDF.sig) (ind : independent P H k I)
    (wd : KDF.WellDefined (par P H k) I) (b : Bool) (κ r : F P) :
    (KDF.challenge (par P H k) I b).bind (relabel P H k (GraphKDF.header P κ r)).M.run =
      fixed P H k I b κ r := by
  let h := GraphKDF.header P κ r
  have rel (u v : F P) (key : Word) (hk : key.length=k) :
      (relabel P H k h).M.run (ticket P H k (SelectiveKDF.X P (u,v)) key)=PMF.pure (ticket P H k h key) := by
    let ws := [KDF.paramsWord (par P H k),SelectiveKDF.X P (u,v),key]
    have len : ws.map List.length=KDFTicket.ks P H k := by simp [ws,KDFTicket.ks,hdr_length,hdrLen,hk,par]
    exact (route_run _ (patch h) ws len).trans (by simp [patch,ws,eval_tuple,eval,ticket])
  have point (u v : F P) :
      ((SelectiveKDF.keyLaw P H k I b u v).map (ticket P H k (SelectiveKDF.X P (u,v)))).bind
        (relabel P H k h).M.run=fixed P H k I b κ r := by
    have same : SelectiveKDF.keyLaw P H k I b u v=SelectiveKDF.keyLaw P H k I b r (κ*r) := by
      unfold SelectiveKDF.keyLaw
      cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,ind u v r (κ*r)]
    rw [fixed,←same,PMF.bind_map,PMF.map]
    apply RSATDF.MachAssembly.bind_congr_support
    intro key hk
    obtain ⟨z,_,hz⟩ := (PMF.mem_support_bind_iff ..).mp hk
    apply rel
    cases b with
    | true => exact BitString.length_of_mem_support_uniformList hz
    | false =>
      exact ElGamal.length_of_mem_support_eval wd (Finset.mem_image_of_mem _ (Finset.mem_univ (u,v)))
        (Finset.mem_image_of_mem _ (Finset.mem_univ z)) hz
  rw [SelectiveKDF.challenge P H k I b (KDFGate.public_injective P) (KDFGate.target_injective P)]
  simp only [PMF.bind_bind]
  change ((Probability.PMF.uniformOfFintype (F P)).bind fun u =>
    (Probability.PMF.uniformOfFintype (F P)).bind fun v => _) = _
  simp_rw [show ∀ u v, ((SelectiveKDF.keyLaw P H k I b u v).map (fun z => encodeTuple
      [KDF.paramsWord (par P H k),SelectiveKDF.X P (u,v),z])).bind
      (relabel P H k (GraphKDF.header P κ r)).M.run = fixed P H k I b κ r from point]
  simp

noncomputable def overhead (P : CP) (H k : ℕ) := 500000*(relabel P H k (List.replicate (hdrLen P) false)).bound

theorem machine_cost (P : CP) (H k : ℕ) (κ r : F P) (A : Machine) :
    ((relabel P H k (GraphKDF.header P κ r)).M.andThenLin A).cost≤overhead P H k*A.cost := by
  have h : (relabel P H k (GraphKDF.header P κ r)).bound =
      (relabel P H k (List.replicate (hdrLen P) false)).bound := by
    simp [relabel,route,routeN,patch,width,tuple,GraphKDF.header,hdr_length]
  exact (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    ((relabel P H k (GraphKDF.header P κ r)).cost.trans_eq h)))

theorem bits (P : CP) (H k s : ℕ) (κ : F P) (I : Impl KDF.sig) (ind : independent P H k I)
    (wd : KDF.WellDefined (par P H k) I) (secure : KDF.SecureKDF (par P H k) I)
    (budget : 2^s*overhead P H k≤2^H) (A : Machine) :
    IndistBits s A.cost (A.acceptProb (KDF.challenge (GraphKDF.params P H k κ) I false))
      (A.acceptProb (KDF.challenge (GraphKDF.params P H k κ) I true)) := by
  classical
  let T := fun b r => (fixed P H k I b κ r).bind A.run
  let gap := fun r => |((T false r) [true]).toReal-((T true r) [true]).toReal|
  obtain ⟨r,_,best⟩ := Finset.univ.exists_max_image gap Finset.univ_nonempty
  let U := Probability.PMF.uniformOfFintype (F P)
  have avg := CSKit.abs_outer_bind_sub_le U (T false) (T true) ({[true]} : Set Word)
    (fun v _ => by simpa only [PMF.toOuterMeasure_apply_singleton] using best v (Finset.mem_univ _))
  simp only [PMF.toOuterMeasure_apply_singleton] at avg
  have native (b : Bool) : A.acceptProb (KDF.challenge (GraphKDF.params P H k κ) I b)=
      ((U.bind (T b)) [true]).toReal := by
    rw [Machine.acceptProb,GraphKDF.challenge,PMF.bind_bind];rfl
  let B := (relabel P H k (GraphKDF.header P κ r)).M.andThenLin A
  have orig (b : Bool) : KDF.kdfProb (par P H k) I b B=((T b r) [true]).toReal := by
    have eq : KDF.kdfProb (par P H k) I b B=B.acceptProb (KDF.challenge (par P H k) I b) := by
      unfold KDF.kdfProb prob Machine.acceptProb;rw [←PMF.toOuterMeasure_apply_singleton];rfl
    rw [eq,Machine.acceptProb_andThenLin,rewrite_header P H k I ind wd b κ r];rfl
  have hs := secure B
  rw [orig,orig] at hs
  rw [native,native]
  change WinBits s A.cost _
  apply NumberKit.winBits_of_reduction (c:=1) (δ:=0) (by norm_num) (by norm_num) A.one_le_cost
    _ (machine_cost P H k κ r A) hs
  · simp only [one_mul,mul_zero,add_zero];exact_mod_cast budget
  · simp only [one_mul,add_zero]
    exact (sq_le_sq).mpr avg
end Foundations.BonehBoyen.TargetKey
