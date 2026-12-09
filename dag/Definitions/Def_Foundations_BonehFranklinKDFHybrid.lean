import Definitions.Def_Foundations_BonehBoyenCipherHybrid
import Definitions.Def_Foundations_BonehBoyenDBDHWrapper
import Definitions.Def_Foundations_Impl_ElGamal

/-! # The BF KDF hybrid after randomization of the pairing target
The public KDF argument is exactly the ciphertext's twist element. A native
KDF challenge supplies that public header and either its derived key or a
fresh key. The compiled adapter preserves their joint distribution.
-/
namespace Foundations.BonehFranklin.KDFHybrid
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Pairing ROM
open RSAHashStages RSAHashWires ShamirRoot
abbrev CP := Certified.Params
abbrev S (P : CP) := Fin P.val.q
def X (P : CP) (u : S P) := P.val.g2 u.val
def Y (P : CP) (u : S P) := P.val.gt u.val
def params (P : CP) (bits k : ℕ) : KDF.Params :=
  ⟨bits,Finset.univ.image (X P),Finset.univ.image (Y P),Finset.univ_nonempty.image _,Finset.univ_nonempty.image _,k⟩
def width (P : CP) := 4*P.val.curve.width+1
theorem xlen (P : CP) (v : S P) : (X P v).length=width P := by
  unfold X Params.g2 width
  cases P.val.smul2 v.val P.val.gen2 <;> simp [Params.encTwist,Params.enc2,DLog.bitsLE] <;> omega

noncomputable def headerKey (P : CP) (bits k : ℕ) (I : SigabaNeo.Impl KDF.sig) (fake : Bool) : PMF Word :=
  (BLSGroupROM.uniformScalar P).bind fun u =>
    (BLSGroupROM.uniformScalar P).bind fun v =>
      (if fake then uniformWord k else KDF.eval (params P bits k) I (X P u) (Y P v)).map
        (fun z => encodeTuple [X P u,z])

def sizes (P : CP) (bits k : ℕ) := [(KDF.paramsWord (params P bits k)).length,width P,k]
noncomputable def format (P : CP) (bits k : ℕ) := route (sizes P bits k) (tuple [.reg 1,.reg 2])
noncomputable def costFactor (P : CP) (bits k : ℕ) := 500000*(format P bits k).bound

theorem format_run (P : CP) (bits k : ℕ) (u : S P) (z : Word) (hz : z.length=k) :
    (format P bits k).M.run (encodeTuple [KDF.paramsWord (params P bits k),X P u,z]) =
      PMF.pure (encodeTuple [X P u,z]) := by
  exact (route_run _ _ _ (by simp [sizes,xlen,hz])).trans (by rfl)

theorem transfer (P : CP) (bits k : ℕ) (I : SigabaNeo.Impl KDF.sig)
    (ix : Function.Injective (X P)) (iy : Function.Injective (Y P))
    (wd : KDF.WellDefined (params P bits k) I) (fake : Bool) :
    (KDF.challenge (params P bits k) I fake).bind (format P bits k).M.run = headerKey P bits k I fake := by
  let p := params P bits k
  have hx : KDF.uniformX p=(BLSGroupROM.uniformScalar P).map (X P) :=
    ElGamal.uniformOfFinset_image _ ix _
  have hy : KDF.uniformY p=(BLSGroupROM.uniformScalar P).map (Y P) :=
    ElGamal.uniformOfFinset_image _ iy _
  change (KDF.challenge p I fake).bind _=_
  simp only [KDF.challenge,hx,hy,PMF.bind_map,PMF.bind_bind,headerKey,Function.comp_apply]
  congr 1; funext u
  congr 1; funext v
  simp only [PMF.bind_map,PMF.map]
  apply RSATDF.MachAssembly.bind_congr_support
  intro z hz
  apply format_run
  cases fake with
  | true => exact BitString.length_of_mem_support_uniformList hz
  | false =>
    exact ElGamal.length_of_mem_support_eval wd (Finset.mem_image_of_mem _ (Finset.mem_univ u))
      (Finset.mem_image_of_mem _ (Finset.mem_univ v)) hz

theorem bits (P : CP) (H k s : ℕ) (I : SigabaNeo.Impl KDF.sig)
    (ix : Function.Injective (X P)) (iy : Function.Injective (Y P))
    (wd : KDF.WellDefined (params P H k) I) (secure : KDF.SecureKDF (params P H k) I)
    (budget : 2^s*costFactor P H k≤2^H) (A : Machine) :
    IndistBits s A.cost (A.acceptProb (headerKey P H k I false)) (A.acceptProb (headerKey P H k I true)) := by
  let B := (format P H k).M.andThenLin A
  have law (b : Bool) : KDF.kdfProb (params P H k) I b B=A.acceptProb (headerKey P H k I b) := by
    have eq : KDF.kdfProb (params P H k) I b B=B.acceptProb (KDF.challenge (params P H k) I b) := by
      unfold KDF.kdfProb prob Machine.acceptProb
      rw [← PMF.toOuterMeasure_apply_singleton]
      rfl
    rw [eq]
    dsimp only [B]
    rw [Machine.acceptProb_andThenLin,transfer P H k I ix iy wd]
  have h := secure B
  rw [law,law] at h
  have hc : B.cost ≤ costFactor P H k*A.cost :=
    (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (format P H k).cost))
  change WinBits s A.cost _ 
  apply NumberKit.winBits_of_reduction (c:=1) (δ:=0) (by norm_num) (by norm_num) A.one_le_cost
    (by simp) hc h
  simp only [one_mul,mul_zero,add_zero]
  exact_mod_cast budget

/-- The remainder of the BF experiment uses only the public header and key.
This trial keeps the chosen target identities, all extraction queries, and
the full adaptive adversary state in the uniform-key hybrid. -/
noncomputable def trial (g : Pairing.Params) (p : IBE.Params) (C : Components) (a : ℕ)
    (hash : Word → Word) (bit : Bool) (A : Machine 3) (header key : Word) :=
  A.runWith (BonehBoyen.CipherHybrid.handler C.cipherParams C.cipher bit key
    (BonehBoyen.CipherHybrid.bfPlan g p a hash header))
    (encodeTuple [IBE.paramsWord p,g.g2 a]) ({},false)

theorem cipher (g : Pairing.Params) (p : IBE.Params) (C : Components) (a : ℕ)
    (hash : Word → Word) (bit : Bool) (A : Machine 3) (header key : Word) :
    (ProbOracleComp.runWith (Cipher.ssOracle C.cipherParams C.cipher bit key)
      (BonehBoyen.CipherHybrid.client C.cipherParams (BonehBoyen.CipherHybrid.bfPlan g p a hash header)
        (A.machine.runOracle A.time (encodeTuple [IBE.paramsWord p,g.g2 a])) {}) false).map Prod.fst =
      trial g p C a hash bit A header key :=
  BonehBoyen.CipherHybrid.adaptive .. 

/-- Run the three-channel privacy adversary directly on a framed KDF
challenge. The wrapper samples its eager hash and exponent independently
of both the public challenge header and the key. -/
noncomputable def onTicket (P : CP) (p : IBE.Params) (C : Components) (bit : Bool) (A : Machine 3)
    (env : PMF (ℕ × (Word → Word))) (ticket : Word) : PMF (Word × IBE.GameState × Bool) :=
  match decodeArgs 2 ticket with
  | some [header,key] => env.bind fun s => trial P.val p C s.1 s.2 bit A header key
  | _ => PMF.pure ([],{},false)

theorem kdf_game (P : CP) (p : IBE.Params) (C : Components) (H k : ℕ)
    (ix : Function.Injective (X P)) (iy : Function.Injective (Y P))
    (wd : KDF.WellDefined (params P H k) C.kdf) (bit fake : Bool) (A : Machine 3)
    (env : PMF (ℕ × (Word → Word))) :
    ((KDF.challenge (params P H k) C.kdf fake).bind (format P H k).M.run).bind
        (onTicket P p C bit A env) =
      (BLSGroupROM.uniformScalar P).bind (fun u => (BLSGroupROM.uniformScalar P).bind (fun v =>
        (if fake then uniformWord k else KDF.eval (params P H k) C.kdf (X P u) (Y P v)).bind
          (fun key => env.bind (fun s => trial P.val p C s.1 s.2 bit A (X P u) key)))) := by
  rw [transfer P H k C.kdf ix iy wd,headerKey,PMF.bind_bind]
  congr 1;funext u
  rw [PMF.bind_bind]
  congr 1;funext v
  rw [PMF.bind_map]
  congr 1;funext key
  have dec : decodeArgs 2 (encodeTuple [X P u,key])=some [X P u,key] :=
    CPACipher.decodeArgs_encodeTuple [X P u,key]
  simp [onTicket,dec]


end Foundations.BonehFranklin.KDFHybrid
