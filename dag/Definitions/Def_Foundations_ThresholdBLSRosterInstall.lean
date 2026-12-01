import Definitions.Def_Foundations_ThresholdBLSRosterRoutes

/-! Assemble the public view and hidden extraction keys from a selected bitmap and independent cap-sized vectors. -/
namespace Foundations.ThresholdBLSRosterInstall
open SigabaNeo Cslib ShamirRoot Cascade.PacketChain Yao.PrepWriter ThresholdBLSRosterRoutes
open ThresholdBLSVictimPrefix (result)
def framed (x : Word) := encodeTuple [x]
noncomputable def update (n w : ℕ) : Stage := ⟨ThresholdBLSVictimPrefix.machine n w,_,ThresholdBLSVictimPrefix.cost n w⟩
noncomputable def machine (n pw : ℕ) (zeroWide zeroNarrow : Word) (B : ℕ) :=
  carry (pub B) (fun _ => update n (2*pw+1)) fun L =>
  carry (wide L zeroWide) (fun _ => update n zeroWide.length) fun L =>
  carry (narrow L zeroNarrow) (fun _ => update n zeroNarrow.length) finish

theorem run (n pw B : ℕ) (zeroWide zeroNarrow mask state ps ws ns pk : Word)
    (h : (encodeTuple [mask,state,ps,ws,ns,pk]).length≤B)
    (hm : mask.length≤n) (hk : pk.length=pw) (hp : ps.length≤n*(2*pw+1))
    (hw : ws.length≤n*zeroWide.length) (hn : ns.length≤n*zeroNarrow.length) :
    (machine n pw zeroWide zeroNarrow B).M.run (encodeTuple [mask,state,ps,ws,ns,pk])=PMF.pure
      (encodeTuple [[],result zeroWide.length zeroWide mask ws,
        encodeTuple [state,result (2*pw+1) (framed pk) mask ps,result zeroNarrow.length zeroNarrow mask ns]]) := by
  let p := result (2*pw+1) (framed pk) mask ps
  let w := result zeroWide.length zeroWide mask ws
  let s := result zeroNarrow.length zeroNarrow mask ns
  have key : (framed pk).length=2*pw+1 := by simp [framed,GGM.length_encodeTuple',hk]
  unfold machine
  apply pure_carry _ _ _ _ (encodeTuple [mask,framed pk,ps]) p [mask,state,ws,ns] (pub_run _ _ _ _ _ _ _ h)
  · intro _;exact ThresholdBLSVictimPrefix.law n _ _ _ _ key hm hp
  intro h1
  apply pure_carry _ _ _ _ (encodeTuple [mask,zeroWide,ws]) w [mask,state,p,ns] (wide_run _ _ _ _ _ _ _ h1)
  · intro _;exact ThresholdBLSVictimPrefix.law n _ _ _ _ rfl hm hw
  intro h2
  apply pure_carry _ _ _ _ (encodeTuple [mask,zeroNarrow,ns]) s [state,p,w] (narrow_run _ _ _ _ _ _ _ h2)
  · intro _;exact ThresholdBLSVictimPrefix.law n _ _ _ _ rfl hm hn
  intro h3
  exact finish_run _ _ _ _ _ h3

end Foundations.ThresholdBLSRosterInstall
