import Definitions.Def_Foundations_FDHImageProcessor
import Definitions.Def_Foundations_SaltedSigningRelay
import Definitions.Def_Foundations_RSAFDHSigningBits

/-! # Compiled PRF-selected branch for randomized RSA-FDH signing
On each message the tape executes the keyed PRF, serializes the chosen bit
and the message as the hash coordinate, and retains that same bit for the
returned signature. The forwarded service can use any shared ROM state. -/
namespace Foundations.RSAFDHSaltMachine
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib ROM
open GGMHM GlueP ElGamalM FDHImageProcessor

def load (pw k : Word) (B : ℕ) : Prog 42 :=
  .prim (.copy 6 0) ⨾ putW 3 pw ⨾ putW 4 k ⨾ frmL 5 B [3,4,0] ⨾ frmL 41 (6*B+3) [5,6]
def pack (B : ℕ) : Prog 42 := .prim (.copy 6 1) ⨾ frmL 5 B [1,2] ⨾ frmL 41 (4*B+2) [5,6]
theorem loadFlags (pw k : Word) (B : ℕ) : (load pw k B).LoopFree ∧ (load pw k B).CoinFree :=
  ⟨⟨trivial,loopFree_putW ..,loopFree_putW ..,lf_frmL ..,lf_frmL ..⟩,
    Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨coinFree_putW ..,Bool.and_eq_true_iff.mpr ⟨coinFree_putW ..,
    Bool.and_eq_true_iff.mpr ⟨cf_frmL ..,cf_frmL ..⟩⟩⟩⟩⟩
theorem packFlags (B : ℕ) : (pack B).LoopFree ∧ (pack B).CoinFree :=
  ⟨⟨trivial,lf_frmL ..,lf_frmL ..⟩,Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨cf_frmL ..,cf_frmL ..⟩⟩⟩

noncomputable def request (p : PRF.Params) (i : SigabaNeo.Impl PRF.sig) (k : Word) (T : ℕ) :=
  let B := T+(PRF.paramsWord p).length+k.length
  let M := i.machine PRF.Alg.eval
  Carry.carry (boundedM (load (PRF.paramsWord p) k B) B) (HashAuthMachine.decoded M)
    (parser (pack (B+M.time)) (B+M.time)) (24*B+12)

theorem loaded (pw k m : Word) (B : ℕ) (hp : pw.length≤B) (hk : k.length≤B) (hm : m.length≤B) :
    (boundedM (load pw k B) B).run m = PMF.pure (encodeTuple [encodeTuple [pw,k,m],m]) := by
  rw [run_boundedM _ (loadFlags ..).1 (loadFlags ..).2,List.take_of_length_le (by omega)]
  simp only [load,run_seq,run_putW,run_prim,Prim.apply]
  rw [run_frmL_full 5 B [3,4,0] _ (by decide) (by decide) (by
    intro j hj;simp at hj;rcases hj with rfl|rfl|rfl <;> simp [inputStore] <;> omega)]
  rw [run_frmL 41 _ [5,6] _ (by decide) (by decide) (by
    intro j hj;simp at hj;rcases hj with rfl|rfl <;> simp [inputStore,clrL,GGM.length_encodeTuple'] <;> omega)]
  simp [inputStore,clrL]

theorem packed (B : ℕ) (b m : Word) (hb : b.length≤B) (hm : m.length≤B) :
    (parser (pack B) B).run (encodeTuple [b,m])=PMF.pure (encodeTuple [encodeTuple [b,m],b]) := by
  rw [parse _ (packFlags ..) _ _ _ hb hm]
  simp only [pack,run_seq,run_prim,Prim.apply]
  rw [run_frmL_full 5 B [1,2] _ (by decide) (by decide) (by
    intro j hj;simp at hj;rcases hj with rfl|rfl <;> simp [ld,updApp] <;> omega)]
  rw [run_frmL 41 _ [5,6] _ (by decide) (by decide) (by
    intro j hj;simp at hj;rcases hj with rfl|rfl <;> simp [ld,updApp,clrL,GGM.length_encodeTuple'] <;> omega)]
  simp [ld,updApp,clrL]

def coord (b m : Word) := encodeTuple [b,m]
noncomputable def draw (p : PRF.Params) (i : SigabaNeo.Impl PRF.sig) (k m : Word) :=
  (PRF.eval p i k m).map fun b => (coord b m,b)

theorem requestLaw (p : PRF.Params) (i : SigabaNeo.Impl PRF.sig) (k m : Word) (T : ℕ) (hm : m.length≤T) :
    (request p i k T).run m = (draw p i k m).map fun z => encodeTuple [z.1,z.2] := by
  let B := T+(PRF.paramsWord p).length+k.length
  have eq := loaded (PRF.paramsWord p) k m B (by dsimp [B];omega) (by dsimp [B];omega) (by dsimp [B];omega)
  rw [request,Carry.run_carry_tuple _ _ _ _ _ _ [m] eq (by simp [GGM.length_encodeTuple'];omega),
    HashAuthMachine.run_decoded,PMF.bind_map,draw,PRF.eval,PRF.evalWith,Glue.out1_eq_map _ _ rfl,PMF.map_comp,
    PMF.map_comp,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro w hw
  exact packed _ _ _ ((length_dec1_le w).trans
    ((MLoop.length_le_time_of_mem_run _ _ _ hw).trans (by omega))) (by omega)

noncomputable def relay (p : PRF.Params) (i : SigabaNeo.Impl PRF.sig) (k : Word) (A : Machine 1) (lim : ℕ) :=
  SaltedForwardMachine.machine (request p i k A.time) [p.inLen] A lim

theorem run {σ : Type} (p : PRF.Params) (i : SigabaNeo.Impl PRF.sig) (k : Word) (A : Machine 1)
    (lim : ℕ) (O : Fin 1 × Word → StateT σ PMF Word) (x : Word) (s : σ) :
    (relay p i k A lim).runWith O x s =
      (A.runWith (SaltedForwardMachine.joint O (draw p i k) [p.inLen] lim) x ((),s)).map
        (fun r => (r.1,r.2.2)) :=
  SaltedSigningRelay.simulate O _ _ _ _ _ (fun q hq => requestLaw p i k q A.time hq) x s
end Foundations.RSAFDHSaltMachine
