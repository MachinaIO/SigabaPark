import Definitions.Def_Foundations_SigmaAndClosedBranch

/-! The native AND implementation on the product relation satisfies the three
Sigma-protocol properties, including special soundness on arbitrary strings. -/
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace Foundations.SigmaAndClosed
open SigabaNeo Cslib SigmaAndABI SigmaAndClosedPacket SigmaProtocol
theorem readEmpty : rd1 []=[] := by
  have bad : ¬∃ xs : List Wd,xs.length=1 ∧ encodeTuple xs=[] := by
    rintro ⟨xs,h,e⟩
    have same := encodeTuple_injective (show encodeTuple xs=encodeTuple [] from e)
    simp [same] at h
  simp [rd1,decodeTuple,bad]

theorem rejected {U : Relation} (p : Params) (J : Impl sig) (y : U.Y) (t c z : Wd)
    (bad : (J.machine Alg.verify).run (encodeTuple [paramsWord U p,U.encY y,t,c,z])=PMF.pure []) :
    ¬Accepting p J y t c z := by
  rw [verdictMass U p J y t c z,bad,PMF.pure_map,readEmpty];simp

section
variable {R S : Relation} {p : Params} {A B : Interface} (a : Branch R p A) (b : Branch S p B)
local notation "I" => impl R S p A B
local notation "pw" => paramsWord (conjR R S) p

theorem decomposition (y : R.Y × S.Y) (t c z : Wd) (ok : Accepting (R:=conjR R S) p I y t c z) :
    ∃ l r u v : Wd, t=pairWord l r ∧ z=pairWord u v ∧ l.length=A.commit ∧ r.length=B.commit ∧
      u.length=A.response ∧ v.length=B.response := by
  let ws := [pw,(conjR R S).encY y,t,c,z]
  have fit : LamportCanonU.FitsWord (packet A B pw p.chalLen) (encodeTuple ws) := by
    by_contra hf
    have bad := reject A B pw p.chalLen (encodeTuple ws) (mt (packet_iff ..).mpr hf)
    exact rejected (U:=conjR R S) p I y t c z bad ok
  change LamportCanonU.FitsWord (SigmaPacket.layout [_,_,pat (.paired A.commit B.commit),_,pat (.paired A.response B.response)]) (encodeTuple ws) at fit
  have F := (layouts _ _).mp fit
  change List.Forall₂ LamportCanonU.FitsWord _ [pw,(conjR R S).encY y,t,c,z] at F
  cases F with
  | cons _ F => cases F with
    | cons _ F => cases F with
      | cons ht F => cases F with
        | cons _ F => cases F with
          | cons hz _ =>
            obtain ⟨lc,hl,el⟩ := (cell _ _).mp ht
            obtain ⟨rc,hr,er⟩ := (cell _ _).mp hz
            cases lc with
            | shared => cases hl
            | paired l r =>
              obtain ⟨L,H⟩ := Field.paired.inj hl
              cases rc with
              | shared => cases hr
              | paired u v =>
                obtain ⟨U,V⟩ := Field.paired.inj hr
                exact ⟨l,r,u,v,el.symm,er.symm,L,H,U,V⟩

include a b
theorem sound (hA : SpecialSound R p A.impl) (hB : SpecialSound S p B.impl) :
    SpecialSound (conjR R S) p I := by
  intro y t c z d w hc hd hne yes yes' x hx
  obtain ⟨l,r,u,v,rfl,rfl,hl,hr,hu,hv⟩ := decomposition y t c z yes
  obtain ⟨l',r',u',v',eq,rfl,_,_,hu',hv'⟩ := decomposition y _ d w yes'
  have leq := encodeTuple_injective eq
  simp only [List.cons.injEq,and_true] at leq
  obtain ⟨rfl,rfl⟩ := leq
  have good := (accepts a b y l r c u v hl hr hc hu hv).mp yes
  have good' := (accepts a b y l r d u' v' hl hr hd hu' hv').mp yes'
  rw [recover_law a b _ _ _ _ _ _ _ _ _ hl hr hc hu hv hd hu' hv',SigmaCompose.mem_pair] at hx
  obtain ⟨xL,hxL,xR,hxR,rfl⟩ := hx
  obtain ⟨wL,hL,sL⟩ := hA _ _ _ _ _ _ hc hd hne good.1 good'.1 xL hxL
  obtain ⟨wR,hR,sR⟩ := hB _ _ _ _ _ _ hc hd hne good.2 good'.2 xR hxR
  exact ⟨(wL,wR),congrArg₂ pairWord hL hR,sL,sR⟩

theorem honest (x : R.X × S.X) (y : R.Y × S.Y) (c : Wd) (hc : IsChal p c) :
    honestGiven (R:=conjR R S) p I x y c =
      SigmaCompose.pair (honestGiven (R:=R) p A.impl x.1 y.1 c) (honestGiven (R:=S) p B.impl x.2 y.2 c) pack := by
  unfold honestGiven
  rw [first_law a b]
  simp only [SigmaCompose.pair,PMF.bind_bind,PMF.bind_map,PMF.map_bind,Function.comp_def]
  apply RSATDF.MachAssembly.bind_congr_support
  intro l hl
  rw [PMF.bind_comm (respond (R:=R) p A.impl x.1 y.1 l.2 c)]
  apply RSATDF.MachAssembly.bind_congr_support
  intro r hr
  change (respond (R:=conjR R S) p I x y (pairWord l.2 r.2) c).map _ = _
  rw [second_law a b _ _ _ _ _ (a.firstSize _ _ _ hl).2 (b.firstSize _ _ _ hr).2 hc]
  simp only [SigmaCompose.pair,PMF.map_bind,PMF.map_comp,Function.comp_def,pack]

theorem hvzk (hA : SpecialHVZK R p A.impl) (hB : SpecialHVZK S p B.impl) :
    SpecialHVZK (conjR R S) p I := by
  constructor
  · intro y c hc tz htz
    rw [sim_law a b _ _ hc,SigmaCompose.mem_pair] at htz
    obtain ⟨l,hl,r,hr,rfl⟩ := htz
    have L := a.simSize _ _ hc l hl
    have H := b.simSize _ _ hc r hr
    exact (accepts a b y _ _ c _ _ L.1 H.1 hc L.2 H.2).mpr ⟨hA.1 _ _ hc l hl,hB.1 _ _ hc r hr⟩
  · intro x y h c hc
    rw [sim_law a b _ _ hc,honest a b _ _ _ hc,hA.2 _ _ h.1 _ hc,hB.2 _ _ h.2 _ hc]

theorem correct (hA : Correct R p A.impl) (hB : Correct S p B.impl) : Correct (conjR R S) p I := by
  intro x y hxy c hc tz htz
  rw [honest a b _ _ _ hc,SigmaCompose.mem_pair] at htz
  obtain ⟨l,hl,r,hr,rfl⟩ := htz
  have lens {U : Relation} {E : Interface} (e : Branch U p E) (x : U.X) (y : U.Y) (tz : Wd × Wd)
      (ht : tz∈(honestGiven (R:=U) p E.impl x y c).support) : tz.1.length=E.commit ∧ tz.2.length=E.response := by
    rw [honestGiven,PMF.mem_support_bind_iff] at ht
    obtain ⟨ts,hts,ht⟩ := ht
    rw [PMF.mem_support_map_iff] at ht
    obtain ⟨z,hz,rfl⟩ := ht
    have q := e.firstSize x y ts hts
    exact ⟨q.1,e.secondSize x y ts.2 c q.2 hc z hz⟩
  have L := lens a _ _ _ hl
  have H := lens b _ _ _ hr
  exact (accepts a b y _ _ c _ _ L.1 H.1 hc L.2 H.2).mpr ⟨hA _ _ hxy.1 _ hc l hl,hB _ _ hxy.2 _ hc r hr⟩

end
end Foundations.SigmaAndClosed
