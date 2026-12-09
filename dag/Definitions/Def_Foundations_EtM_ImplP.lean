import Definitions.Def_Foundations_EtM_Machines
import Definitions.Def_Foundations_GlueP

/-! # Polynomial preparation for encrypt-then-MAC
Split the joint key at the public encryption-key length, frame the
encryption call, and carry the remaining MAC key into the signing stage.
-/
set_option maxHeartbeats 2500000
namespace Foundations.EtMP
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM ElGamalM ElGamalM.ElG EtMM

def cap (s : ℕ) (p : Cipher.Params) (q : MAC.Params) := L1 s p q+2*(pwE p).length+10

def first (p : Cipher.Params) (B : ℕ) : Prog 42 :=
  mvL 4 2 p.keyLen ⨾ putW 5 (pwE p) ⨾ frmL 6 B [5,4,3] ⨾ frmL 41 B [6,2]

theorem lf_first (p : Cipher.Params) (B : ℕ) : (first p B).LoopFree :=
  ⟨lf_mvL ..,loopFree_putW ..,lf_frmL ..,lf_frmL ..⟩
theorem cf_first (p : Cipher.Params) (B : ℕ) : (first p B).CoinFree := by
  have a := cf_mvL (4 : Fin 42) 2 p.keyLen; have b := coinFree_putW (5 : Fin 42) (pwE p)
  have c := cf_frmL 6 B [5,4,3]; have d := cf_frmL 41 B [6,2]
  simp only [Prog.CoinFree] at *; simp [first,Prog.coinFreeB, *]

noncomputable def firstM (s : ℕ) (p : Cipher.Params) (q : MAC.Params) : Machine :=
  parseM [1,2,3] (first p (cap s p q)) (cap s p q) (L1 s p q)

theorem cost_firstM (s : ℕ) (p : Cipher.Params) (q : MAC.Params) :
    (firstM s p q).cost ≤ GGMHM.KM*(L1 s p q+60*cap s p q+2*p.keyLen+(pwE p).length+40)^2 := by
  apply (cost_parseM_le [1,2,3] (lf_first p _) _ _).trans
  apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
  simp [first,pcount,pcount_mvL,pcount_putW,pcount_frmL]; omega

theorem first_law (s : ℕ) (p : Cipher.Params) (q : MAC.Params) (ke km m : List Bool)
    (he : ke.length=p.keyLen) (hk : km.length=q.keyLen) (hm : Cipher.IsMsg p m) :
    (firstM s p q).run (encodeTuple [pwA s p q,ke++km,m]) =
      PMF.pure (encodeTuple [encodeTuple [pwE p,ke,m],km]) := by
  let B := cap s p q
  have hm' := ElGamalM.le_length_encFinset hm
  have hn : (encodeTuple [pwA s p q,ke++km,m]).length ≤ L1 s p q := by
    rw [StreamCipher.length_encodeTuple_three,L1,List.length_append]; omega
  have h1 : (encodeTuple [pwE p,ke,m]).length ≤ B := by
    rw [StreamCipher.length_encodeTuple_three]; dsimp [B,cap,L1]; omega
  have ha : (pwE p).length ≤ B := by dsimp [B,cap]; omega
  have hb : ke.length ≤ B := by dsimp [B,cap,L1]; omega
  have hc : km.length ≤ B := by dsimp [B,cap,L1]; omega
  have hd : m.length ≤ B := by dsimp [B,cap,L1]; omega
  rw [firstM,run_parseM _ (by unfold Reserved; decide) _ (lf_first p _) (cf_first p _) _ _ _ rfl
    (by intro x hx; simp at hx; rcases hx with rfl|rfl|rfl <;> simp [cap,L1] <;> omega) hn]
  congr 1
  change run (first p B) _ 41 = _
  rw [first,run_seq,run_mvL (by decide),run_seq,run_putW,run_seq]
  rw [run_frmL_full 6 B [5,4,3] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl|rfl <;>
      simp [ld,updApp,Function.update_apply,List.take_left' he,ha,hb,hd])]
  rw [run_frmL 41 B [6,2] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl <;>
      simp [ld,updApp,clrL,Function.update_apply,List.take_left' he,List.drop_left' he,hc,h1])]
  simp [ld,updApp,clrL,Function.update_apply,List.take_left' he,List.drop_left' he]

variable (secBits : ℕ) (pE : Cipher.Params) (pM : MAC.Params) (e : Impl Cipher.sig) (mac : Impl MAC.sig)
noncomputable def encM : Machine :=
  (firstM secBits pE pM).andThenLin
    ((Carry.onFirst (e.machine Cipher.Alg.enc) (nn secBits pE pM e mac)).andThenLin
      ((machK secBits pE pM e mac).andThenLin
        ((Carry.onFirst (mac.machine MAC.Alg.sign) (nn secBits pE pM e mac)).andThenLin
          (machZ secBits pE pM e mac))))

theorem run_encM (ke km m : List Bool) (hke : ke.length = pE.keyLen)
    (hkm : km.length = pM.keyLen) (hm : Cipher.IsMsg pE m) :
    (encM secBits pE pM e mac).run (encodeTuple [pwA secBits pE pM, ke ++ km, m]) =
      ((e.machine Cipher.Alg.enc).run (encodeTuple [pwE pE, ke, m])).bind fun we =>
        ((mac.machine MAC.Alg.sign).run (encodeTuple [pwM pM, km, StreamCipher.dec1 we])).map
          fun wt => encodeTuple [encodeTuple [StreamCipher.dec1 we, StreamCipher.dec1 wt]] := by
  have old := EtMM.run_encM (secBits := secBits) e mac ke km m hke hkm hm
  have hlen := ElGamalM.le_length_encFinset hm
  have hx : (encodeTuple [pwA secBits pE pM,ke++km,m]).length ≤ L1 secBits pE pM := by
    rw [StreamCipher.length_encodeTuple_three,L1,List.length_append]; omega
  rw [EtMM.encM,Machine.run_andThenLin,EtMM.machA,Glue.run_fixM_of_le _ _ hx,EtMM.hA_eq _ _ _ _ hke] at old
  rw [encM,Machine.run_andThenLin,first_law _ _ _ _ _ _ hke hkm hm]
  exact old
noncomputable def impl : Impl AE.sig where
  machine a := if a = AE.Alg.enc then encM secBits pE pM e mac else decM secBits pE pM e mac
  deterministic a ha := by
    by_cases h0 : a = AE.Alg.enc
    · subst h0; exact absurd ha (by decide)
    · simp only [h0, if_false]
      exact deterministic_decM secBits pE pM e mac

theorem machine_enc : (impl secBits pE pM e mac).machine AE.Alg.enc = encM secBits pE pM e mac := by
  simp [impl]

theorem machine_dec : (impl secBits pE pM e mac).machine AE.Alg.dec = decM secBits pE pM e mac := by
  simp [impl, AE.Alg.enc, AE.Alg.dec]


variable {secBits pE pM e mac}
theorem law_enc (ke km m : List Bool) (hke : ke.length = pE.keyLen) (hkm : km.length = pM.keyLen)
    (hm : Cipher.IsMsg pE m) :
    AE.enc (EtM.params secBits pE pM) (impl secBits pE pM e mac) (ke ++ km) m =
      EtM.encLaw pE pM e mac ke km m := by
  rw [AE.enc, Glue.out1_eq_map _ _ rfl, machine_enc,
    show Cipher.paramsWord (EtM.params secBits pE pM) = pwA secBits pE pM from rfl,
    run_encM secBits pE pM e mac ke km m hke hkm hm, PMF.map_bind, EtM.encLaw, Cipher.enc,
    Glue.out1_eq_map _ _ rfl, PMF.bind_map]
  congr 1
  funext we
  rw [Function.comp_apply, MAC.sign, Glue.out1_eq_map _ _ rfl, PMF.map_comp, PMF.map_comp]
  congr 1
  funext wt
  simp [PRFMAC.dec1_encodeTuple_single, EtMM.pwE, EtMM.pwM]


theorem isEtM : EtM.IsEtMImpl secBits pE pM e mac (impl secBits pE pM e mac) := by
  intro ke km he hk
  refine ⟨fun m hm => law_enc ke km m he hk hm,fun w => ?_⟩
  rw [← EtMM.law_dec (secBits := secBits) (e := e) (mac := mac) ke km w he hk]
  simp only [AE.dec,out2,Impl.run,machine_dec,EtMM.machine_dec]

theorem cost_encM :
    (encM secBits pE pM e mac).cost ≤
      (500000 * (firstM secBits pE pM).cost * (500000 ^ 3 * ElG.KM ^ 2 * 15923000 ^ 2)) *
        X secBits pE pM e mac ^ 12 := by
  have hE : (e.machine Cipher.Alg.enc).cost ≤ Cipher.cost e + MAC.cost mac := by
    unfold Cipher.cost Machine.cost; omega
  have hS : (mac.machine MAC.Alg.sign).cost ≤ Cipher.cost e + MAC.cost mac := by
    unfold MAC.cost Machine.cost; omega
  have c := chainCost4 _ _ _ _ _ (cost_sub (secBits := secBits) (pE := pE) (pM := pM) hE)
    (cost_machK (secBits := secBits) (pE := pE) (pM := pM))
    (cost_sub (secBits := secBits) (pE := pE) (pM := pM) hS)
    (cost_machZ (secBits := secBits) (pE := pE) (pM := pM))
  refine (Machine.cost_andThenLin_le_mul _ _).trans ((Nat.mul_le_mul_left _ c).trans
    (le_of_eq ?_))
  ring

noncomputable def costK (secBits : ℕ) (pE : Cipher.Params) (pM : MAC.Params) : ℕ :=
  (500000 * (firstM secBits pE pM).cost * (500000 ^ 3 * ElG.KM ^ 2 * 15923000 ^ 2) + KE) *
    (Pp secBits pE pM + 3) ^ 16

/-- **The cost of the implementation** is at most `costK · (cost e + cost mac)^16`. -/
theorem cost_le :
    AE.cost (impl secBits pE pM e mac) ≤ costK secBits pE pM * (Cipher.cost e + MAC.cost mac) ^ 16 := by
  have hX1 := one_le_X (secBits := secBits) (pE := pE) (pM := pM) (e := e) (mac := mac)
  have cE := cost_encM (secBits := secBits) (pE := pE) (pM := pM) (e := e) (mac := mac)
  have cD := cost_decM (secBits := secBits) (pE := pE) (pM := pM) (e := e) (mac := mac)
  have e12 : X secBits pE pM e mac ^ 12 ≤ X secBits pE pM e mac ^ 16 :=
    Nat.pow_le_pow_right hX1 (by norm_num)
  have hXl := X_le (secBits := secBits) (pE := pE) (pM := pM) (e := e) (mac := mac)
  have hX16 : X secBits pE pM e mac ^ 16 ≤
      (Pp secBits pE pM + 3) ^ 16 * (Cipher.cost e + MAC.cost mac) ^ 16 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hXl 16
  have hsum : AE.cost (impl secBits pE pM e mac) =
      (encM secBits pE pM e mac).cost + (decM secBits pE pM e mac).cost := by
    unfold AE.cost Machine.cost
    rw [machine_enc, machine_dec]
    ring
  rw [hsum, costK]
  set A := 500000 * (firstM secBits pE pM).cost * (500000 ^ 3 * ElG.KM ^ 2 * 15923000 ^ 2)
  calc (encM secBits pE pM e mac).cost + (decM secBits pE pM e mac).cost
      ≤ A * X secBits pE pM e mac ^ 16 + KE * X secBits pE pM e mac ^ 16 :=
        Nat.add_le_add (cE.trans (Nat.mul_le_mul_left _ e12)) cD
    _ = (A + KE) * X secBits pE pM e mac ^ 16 := by ring
    _ ≤ (A + KE) * ((Pp secBits pE pM + 3) ^ 16 * (Cipher.cost e + MAC.cost mac) ^ 16) :=
        Nat.mul_le_mul_left _ hX16
    _ = (A + KE) * (Pp secBits pE pM + 3) ^ 16 * (Cipher.cost e + MAC.cost mac) ^ 16 := by ring

end Foundations.EtMP
