import Definitions.Def_Foundations_FDHAdaptiveReplay

/-! # Adaptive ROM forgery scores for ordinary and randomized RSA-FDH
For ordinary FDH the replay is the bounded RSA reveal game's forge event.
For randomized FDH it is the paired honest event with a fixed per-message
signing bit. Malformed candidates cannot win through the zero fallback. -/
namespace Foundations.RSAFDHAdaptiveForgery
open Classical SigabaNeo Cslib ROM FDHMachineStrategy RSAFDHMachineGame FDHGeneratedKeyGame
open FDHAdaptiveJournal FDHSignatureExperiment
variable {n : ℕ} [NeZero n]

theorem canonical (m : ℕ) (x : Word) (j : Msg m) (hx : RSAFDHMachineGame.read m x=some j) :
    List.ofFn j=x := by
  unfold RSAFDHMachineGame.read at hx
  split at hx
  next e => subst m;cases hx;exact PRF.funWord_wordFun x
  next => contradiction

noncomputable def taggedRoot (L : ℕ) (s : Word) : Option (Bool × ZMod n) :=
  match decodeArgs 2 s with
  | some [[b],w] => (residue L w).map (b,·)
  | _ => none

theorem ordinary (h : ROM.Params) (f : Values h) (p : Signature.Params) (i : ROMSignature.Implementation)
    (sk pk : Word) (A : Machine 2) (m w L e : ℕ) (epos : 0<e) (hb : 2^w<n)
    (perm : Function.Bijective (fun x : ZMod n => x^e)) (other : Word → Word) (ys : Msg m → BitString w) :
    let c := plain (n:=n) m w L other
    let v := ((RSAFDHRangeROM.table w e hb perm).symm ys).val
    let test := fun j (x : ZMod n) => decide (x^e=((RSAFDHRangeROM.rank w hb).symm (BitString.equivFin w (ys j))).val)
    (∀ x,Signature.IsMsg p x ↔ (c.message x).isSome) →
    (∀ x,c.hash ys x=FDHWholeOracle.read h f (true,x)) →
    (∀ x j,c.message x=some j → eval h f (first i Signature.Alg.sign p [sk,x])=PMF.pure (c.signature (v j))) →
    (∀ x s,eval h f (first i Signature.Alg.verify p [pk,x,s])=
      PMF.pure (encBit (FDHAdaptiveReplay.verify c.message (residue L) test x s))) →
    ((A.runWith (channel h f i p none sk) (encodeTuple [Signature.paramsWord p,pk]) []).bind
      (outcome h f p i pk)).map (fun z => decide (Signature.Wins p z)) =
      (uniformWord A.time).map fun b => (RSAFDHWordDriver.forge w e hb perm
        (strategy c A (encodeTuple [Signature.paramsWord p,pk]) b) (A.time+1) ys).isSome := by
  intro c v test domain hash sg ver
  rw [fixedScore _ _ _ _ _ _ c ys v List.ofFn domain (canonical m) hash sg _ ver]
  have parseEq (x : Word) : c.candidate x=(FDHAdaptiveReplay.parse c.message (residue L) x).getD (fun _ => false,0) := by
    change (candidate m L x).getD _=_
    unfold candidate FDHAdaptiveReplay.parse
    cases decodeArgs 2 x with
    | none => rfl
    | some l => cases l with
      | nil => rfl
      | cons a l => cases l with
        | nil => rfl
        | cons b l => cases l <;> rfl
  simp_rw [FDHAdaptiveReplay.score p c _ test _ (by simp [test,zeroInvalid e w epos hb]) List.ofFn
    List.ofFn_injective (canonical m) domain parseEq]
  simpa [test] using RSAFDHMachineGame.ordinary m w L e hb perm other A (encodeTuple [Signature.paramsWord p,pk]) ys

theorem paired (h : ROM.Params) (f : Values h) (p : Signature.Params) (i : ROMSignature.Implementation)
    (sk pk : Word) (A : Machine 2) (m w L e : ℕ) (epos : 0<e) (hb : 2^w<n)
    (other : Word → Word) (xs : Msg m × Bool → ZMod n) (bits : Msg m → Bool)
    (positive : ∀ j b,xs (j,b)^e≠0) :
    let c := pair m w L hb other
    let ys := fun j b => xs (j,b)^e
    let v := RSAFDHBranch.signed (fun j b => xs (j,b)) bits
    let test := fun j (z : Bool × ZMod n) => decide (z.2^e=ys j z.1)
    (∀ x,Signature.IsMsg p x ↔ (c.message x).isSome) →
    (∀ x,c.hash ys x=FDHWholeOracle.read h f (true,x)) →
    (∀ x j,c.message x=some j → eval h f (first i Signature.Alg.sign p [sk,x])=PMF.pure (c.signature (v j))) →
    (∀ x s,eval h f (first i Signature.Alg.verify p [pk,x,s])=
      PMF.pure (encBit (FDHAdaptiveReplay.verify c.message (taggedRoot L) test x s))) →
    ((A.runWith (channel h f i p none sk) (encodeTuple [Signature.paramsWord p,pk]) []).bind
      (outcome h f p i pk)).map (fun z => decide (Signature.Wins p z)) =
      (uniformWord A.time).map fun coins => decide (RSAFDHPairedBound.honest e
        (strategy c A (encodeTuple [Signature.paramsWord p,pk]) coins) (A.time+1) xs bits=1) := by
  intro c ys v test domain hash sg ver
  rw [fixedScore _ _ _ _ _ _ c ys v List.ofFn domain (canonical m) hash sg _ ver]
  have parseEq (x : Word) : c.candidate x=(FDHAdaptiveReplay.parse c.message (taggedRoot L) x).getD (fun _ => false,false,0) := by
    change (tagged m L x).getD _=(FDHAdaptiveReplay.parse (RSAFDHMachineGame.read m) (taggedRoot L) x).getD _
    cases ho : decodeArgs 2 x with
    | none => simp [tagged,FDHAdaptiveReplay.parse,ho]
    | some l =>
      rcases l with _|⟨a,_|⟨s,_|⟨t,l⟩⟩⟩ <;> simp [tagged,FDHAdaptiveReplay.parse,ho]
      cases hm : RSAFDHMachineGame.read m a <;> cases hs : decodeArgs 2 s with
      | none => simp [taggedRoot,hs,hm]
      | some ls =>
        rcases ls with _|⟨z,_|⟨b,_|⟨t,l⟩⟩⟩ <;> simp [taggedRoot,hs,hm]
        all_goals rcases z with _|⟨u,_|⟨t,l⟩⟩ <;> simp [hm]
        all_goals cases residue (n:=n) L b <;> rfl
  have reject : test (fun _ => false) (false,0)=false := by
    simp [test,ys,zero_pow epos.ne',Ne.symm (positive _ _)]
  simp_rw [FDHAdaptiveReplay.score p c _ test _ reject List.ofFn List.ofFn_injective (canonical m) domain parseEq]
  simpa [test,ys] using RSAFDHMachineGame.paired m w L e hb other A (encodeTuple [Signature.paramsWord p,pk]) xs bits
end Foundations.RSAFDHAdaptiveForgery
