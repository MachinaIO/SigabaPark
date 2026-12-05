import Definitions.Def_Foundations_RevocationTreeSetup

/-!
# Subset-cover encryption and decryption calls
A one-output cipher algorithm returns a framed machine word. The following
compiled tape decoder enforces the Foundations decoding convention even on a
malformed raw output. A second program prepends the parameter frame so the
body cipher can run immediately after the node cipher while carrying the body.
-/
namespace Foundations.RevocationTree.Call

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog GlueP GGMHM Cslib Turing ElGamalM

noncomputable def single (M : Machine) : Machine :=
  M.andThenLin (pM (dec1P 0 41 1 2 3 4 5 M.time) M.time)

theorem single_run (M : Machine) (x : Word) :
    (single M).run x = (M.run x).map StreamCipher.dec1 := by
  rw [single,Machine.run_andThenLin,← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro w hw
  have hn := length_le_time_of_mem M x w hw
  rw [run_pM _ (lf_dec1P ..) (cf_dec1P ..) _ _ hn]
  have hd : Dist7 (0 : Fin 42) 41 1 2 3 4 5 := by constructor <;> decide
  rw [run_dec1P hd M.time _ (by simp [inputStore]) (by simp [inputStore]) (by simp [inputStore])
    (by simpa [inputStore] using hn)]
  simp [inputStore]

def singleCost (s : ℕ) := 500000*s*(KM*(16*(s+1))^2)

theorem single_cost (M : Machine) : (single M).cost ≤ singleCost M.cost := by
  have h := cost_pM_le (dec1P 0 41 1 2 3 4 5 M.time) (lf_dec1P ..) M.time
  rw [pcount_dec1P] at h
  have ht : M.time ≤ M.cost := Nat.le_add_right .. 
  apply (Machine.cost_andThenLin_le_mul _ _).trans
  exact Nat.mul_le_mul_left _ (h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))

theorem encrypt_run (p : Cipher.Params) (I : Impl Cipher.sig) (k m : Word) :
    (single (I.machine Cipher.Alg.enc)).run (encodeTuple [Cipher.paramsWord p,k,m]) =
    Cipher.enc p I k m := by
  rw [single_run,Cipher.enc,Glue.out1_eq_map _ _ rfl]

theorem decrypt_run (p : Cipher.Params) (I : Impl Cipher.sig) (k c : Word) :
    (single (I.machine Cipher.Alg.dec)).run (encodeTuple [Cipher.paramsWord p,k,c]) =
    Cipher.dec p I k c := by
  rw [single_run,Cipher.dec,Glue.out1_eq_map _ _ rfl]

def addP (u : Word) (N : ℕ) : Prog 42 := putW 41 u ⨾ mvL 41 0 N
noncomputable def addM (u : Word) (N : ℕ) : Machine := boundedM (addP u N) N

theorem add_lf (u : Word) (N : ℕ) : (addP u N).LoopFree := ⟨loopFree_putW ..,lf_mvL ..⟩
theorem add_cf (u : Word) (N : ℕ) : (addP u N).CoinFree := by
  have h := cf_mvL (41 : Fin 42) 0 N
  have g := coinFree_putW (41 : Fin 42) u
  simp only [Prog.CoinFree] at *
  simp [addP,Prog.coinFreeB,h,g]

theorem add_run (u : Word) (N : ℕ) (x : Word) (hx : x.length ≤ N) :
    (addM u N).run x = PMF.pure (u ++ x) := by
  rw [addM,run_boundedM _ (add_lf ..) (add_cf ..)]
  simp [addP,run_seq,run_putW,run_mvL (by decide : (41 : Fin 42) ≠ 0),inputStore,
    List.take_of_length_le hx,List.take_of_length_le (by omega : x.length ≤ N+1)]

def addCost (l N : ℕ) := (KM + 6*3^42*65*241)*(3*N+l+4)^2

theorem add_cost (u : Word) (N : ℕ) : (addM u N).cost ≤ addCost u.length N := by
  apply (cost_boundedM_le _ (add_lf u N) N).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp [addP,pcount,pcount_putW,pcount_mvL]
  omega

/-- Data entering the decryption stage, with the selected device key. -/
def request (p : Cipher.Params) (key wrapped body : Word) : Word :=
  encodeTuple [encodeTuple [Cipher.paramsWord p,key,wrapped],body]

noncomputable def openM (q : Cipher.Params) (I J : Impl Cipher.sig) (N : ℕ) : Machine :=
  (Carry.onFirst (single (I.machine Cipher.Alg.dec)) N).andThenLin
    ((addM (MultiTapeTM.frame (Cipher.paramsWord q)) N).andThenLin (single (J.machine Cipher.Alg.dec)))

def openCost (q : Cipher.Params) (I J : Impl Cipher.sig) (N : ℕ) : ℕ :=
  500000*(Carry.onFirstFactor N*singleCost (I.machine Cipher.Alg.dec).cost)*
    (500000*addCost (2*(Cipher.paramsWord q).length+1) N*singleCost (J.machine Cipher.Alg.dec).cost)

theorem open_cost (q : Cipher.Params) (I J : Impl Cipher.sig) (N : ℕ) :
    (openM q I J N).cost ≤ openCost q I J N := by
  refine (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _
    ((Carry.cost_onFirst_le ..).trans (Nat.mul_le_mul_left _ (single_cost _)))) ?_)
  apply (Machine.cost_andThenLin_le_mul ..).trans
  apply Nat.mul_le_mul _ (single_cost _)
  apply Nat.mul_le_mul_left
  simpa [length_frame] using add_cost (MultiTapeTM.frame (Cipher.paramsWord q)) N

theorem open_run (p q : Cipher.Params) (I J : Impl Cipher.sig) (key wrapped body : Word) (N : ℕ)
    (hin : (request p key wrapped body).length ≤ N)
    (hmid : 2*(I.machine Cipher.Alg.dec).time+2*body.length+2 ≤ N) :
    (openM q I J N).run (request p key wrapped body) =
      (Cipher.dec p I key wrapped).bind (fun k => Cipher.dec q J k body) := by
  rw [openM,Machine.run_andThenLin,request,encodeTuple_cons,
    Carry.run_onFirst _ N (encodeTuple [Cipher.paramsWord p,key,wrapped]) (encodeTuple [body]) (by simpa only [request,encodeTuple_cons] using hin),decrypt_run,PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro k hk
  obtain ⟨raw,hraw,hk'⟩ := (PMF.mem_support_map_iff ..).mp
    (show k ∈ (((I.machine Cipher.Alg.dec).run (encodeTuple [Cipher.paramsWord p,key,wrapped])).map
      StreamCipher.dec1).support by rwa [← decrypt_run, single_run] at hk)
  have hl := (length_dec1_le raw).trans (length_le_time_of_mem _ _ _ hraw)
  rw [hk'] at hl
  dsimp only [Function.comp_apply]
  rw [Machine.run_andThenLin,add_run _ N _ (by simp [encodeTuple_single,length_frame];omega),
    PMF.pure_bind]
  exact decrypt_run q J k body

end Foundations.RevocationTree.Call
