import Definitions.Def_Foundations_FDHSingleCall
import Definitions.Def_Foundations_RSAFDHRootMachine
import Definitions.Def_Foundations_RSAFDHSaltMachine

/-! # Fixed-key signing machines for the two RSA-FDH ROM games
Both tape programs query the same private ROM used by the adversary and
return a signature word. The ordinary signer hashes the message directly.
The randomized variant computes the bit with the supplied PRF machine and
returns its frame before the root frame. -/
namespace Foundations.RSAFDHSigningCall
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib ROM
open GGMHM GlueP ElGamalM FDHImageProcessor
noncomputable def bare (B : ℕ) := boundedM (frmL 41 B [0,1]) B
theorem bareLaw (B : ℕ) (m : Word) (hm : m.length≤B) :
    (bare B).run m=PMF.pure (encodeTuple [m,[]]) := by
  rw [bare,run_boundedM _ (lf_frmL ..) (cf_frmL ..),List.take_of_length_le (by omega),
    run_frmL 41 B [0,1] _ (by decide) (by decide) (by
      intro j hj;simp at hj;rcases hj with rfl|rfl <;> simp [inputStore] <;> omega)]
  simp [inputStore]
noncomputable def raw (L E n d : ℕ) := HashAuthMachine.decoded (RSAFDHRootMachine.machine L E n d)
noncomputable def ordinaryEnd (L E n d w : ℕ) :=
  (ROMKDF.SlotTape.machine (2*w+2) 0).andThenLin (raw L E n d)
noncomputable def saltedEnd (L E n d w : ℕ) :=
  let B := L+1
  (Carry.onFirst (raw L E n d) (2*w+4)).andThenLin (parser (frmL 41 B [2,1]) B)
noncomputable def ordinary (T w L E n d : ℕ) :=
  let P := ordinaryEnd L E n d w
  FDHSingleCall.machine T w 0 [T] (bare (FDHSingleCall.horizon T w 0 P)) P
noncomputable def salted (p : PRF.Params) (i : SigabaNeo.Impl PRF.sig) (k : Word) (w L E n d : ℕ) :=
  let P := saltedEnd L E n d w
  FDHSingleCall.machine p.inLen w 1 [p.inLen]
    (RSAFDHSaltMachine.request p i k (FDHSingleCall.horizon p.inLen w 1 P)) P

def root (L n d : ℕ) (y : Word) := toBits L ((val y+1)^d%n)
theorem rootLaw (L E n d w : ℕ) (y : Word) (hw : y.length=w) (hn : n<2^L)
    (hb : 2^w<n) (hd : d<2^E) : (raw L E n d).run y=PMF.pure (root L n d y) := by
  have wl : w≤L := by by_contra! gt;have := Nat.pow_le_pow_right (by decide : 0<2) gt.le;omega
  have h := val_lt y
  rw [raw,HashAuthMachine.run_decoded,RSAFDHRootMachine.root _ _ _ _ _ (by omega) hn (by rw [hw] at h;omega) hd,
    PMF.pure_map]
  unfold StreamCipher.dec1 root
  rw [show decodeTuple 1 (encodeTuple [toBits L ((val y+1)^d%n)])=[toBits L ((val y+1)^d%n)] from decodeTuple_encodeTuple [toBits L ((val y+1)^d%n)]]
  rfl

theorem ordinaryLaw (h : ROM.Params) (T L E n d : ℕ) (m : Word) (s : State) (hm : m.length=T)
    (ad : m.length≤h.maxInput) (good : ROMHashImpl.Sized h s) (hn : n<2^L) (hb : 2^h.outLen<n) (hd : d<2^E) :
    (ordinary T h.outLen L E n d).runWith (fun q => ROM.hash h false q.2) m s =
      (ROM.hash h false m s).map (Prod.map (root L n d) id) := by
  let draw := fun q : Word => PMF.pure (q,([] : Word))
  rw [ordinary,FDHSingleCall.law _ _ _ _ _ _ draw
    (by intro q hq;simpa [draw] using bareLaw _ q hq)
    (by intro q _ z hz;simp [draw] at hz;simp [hz]) _ _ _ hm.le (by simp [hm]),
    show draw m=PMF.pure (m,([] : Word)) from rfl,PMF.pure_bind,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  rintro ⟨y,t⟩ hr
  have hw := (ROMHashImpl.reply_size h false m s ad good _ hr).1
  dsimp only at hw ⊢
  rw [List.take_of_length_le hw.le,ordinaryEnd,Machine.run_andThenLin,
    ROMKDF.SlotTape.law _ 0 [y,[]] (by simp [GGM.length_encodeTuple',hw]),PMF.pure_bind]
  change ((raw L E n d).run y).map _=_
  rw [rootLaw _ _ _ _ _ _ hw hn hb hd,PMF.pure_map]
  rfl

theorem saltedPost (w L E n d : ℕ) (y b : Word) (hy : y.length=w) (bit : b.length=1)
    (hn : n<2^L) (hb : 2^w<n) (hd : d<2^E) :
    (saltedEnd L E n d w).run (encodeTuple [y,b]) = PMF.pure (encodeTuple [b,root L n d y]) := by
  rw [saltedEnd,Machine.run_andThenLin,encodeTuple_cons,Carry.run_onFirst _ _ _ _ (by
    simp [GGM.length_encodeTuple',Turing.MultiTapeTM.length_frame,hy,bit]),
    rootLaw _ _ _ _ _ _ hy hn hb hd,PMF.pure_map,PMF.pure_bind,←encodeTuple_cons]
  rw [parse _ ⟨lf_frmL ..,cf_frmL ..⟩ _ _ _ (by simp [root]) (by omega),
    run_frmL _ _ _ _ (by decide) (by decide) (by
      intro j hj;simp at hj;rcases hj with rfl|rfl <;> simp [ld,updApp,root,bit])]
  simp [ld,updApp]

theorem saltedLaw (h : ROM.Params) (p : PRF.Params) (i : SigabaNeo.Impl PRF.sig) (k m : Word)
    (wf : PRF.WellFormed p i) (hk : k.length=p.keyLen) (hm : m.length=p.inLen) (out : p.outLen=1)
    (room : 2*p.inLen+4≤h.maxInput) (L E n d : ℕ) (s : State) (good : ROMHashImpl.Sized h s)
    (hn : n<2^L) (hb : 2^h.outLen<n) (hd : d<2^E) :
    (salted p i k h.outLen L E n d).runWith (fun q => ROM.hash h false q.2) m s =
      (PRF.eval p i k m).bind fun b => (ROM.hash h false (RSAFDHSaltMachine.coord b m) s).map
        (fun a => (encodeTuple [b,root L n d a.1],a.2)) := by
  rw [salted,FDHSingleCall.law _ _ _ _ _ _ (RSAFDHSaltMachine.draw p i k)
    (fun q hq => RSAFDHSaltMachine.requestLaw p i k q _ hq) (by
      intro q hq z hz
      obtain ⟨b,hb,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
      simpa [out] using (wf k q hk (by simpa using hq) b hb).le) _ _ _ hm.le (by simp [hm]),
    RSAFDHSaltMachine.draw,PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro b hbit
  have bit := (wf k m hk hm b hbit).trans out
  rw [←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  rintro ⟨y,t⟩ hy
  have fit : (RSAFDHSaltMachine.coord b m).length≤h.maxInput := by
    simp [RSAFDHSaltMachine.coord,GGM.length_encodeTuple',hm,bit];omega
  have hw := (ROMHashImpl.reply_size h false _ s fit good _ hy).1
  dsimp only at hw ⊢
  rw [List.take_of_length_le hw.le,saltedPost _ _ _ _ _ _ _ hw bit hn hb hd,PMF.pure_map]
  rfl
end Foundations.RSAFDHSigningCall
