import Definitions.Def_Foundations_OneAssociatedPrivacyExchange

set_option maxRecDepth 4096
namespace Foundations.OneAssociatedPrivacyInline
open SigabaNeo Cslib Turing Tape Tape.Prog HashSignS EtMR CSM NonceRouteWorkspace OneAssociatedGame
open OneAssociatedSemantic (parse deny)
open OneAssociatedPrivacyExchange (span scale)
noncomputable def host {σ : Type} (p : Params) (I : Impl MAC.sig) (k : W) (O : Fin 1 × W → StateT σ PMF W)
    (q : Fin 2 × W) (s : List W × σ) : PMF (W × List W × σ) :=
  if q.1=0 then match parse p q.2 s.1 with
  | none => PMF.pure ([],s)
  | some (l,r,d) => (O (0,encodeTuple [l,r]) s.2).bind fun (c,v) => (MAC.sign p.mac I k (encodeTuple [c,d])).map fun t =>
    let w := encodeTuple [c,t]
    (w,[encodeTuple [w,d]],v)
  else PMF.pure (deny p q.2 s.1,s)
noncomputable def carrierM (p : Params) (T R : ℕ) (I : Impl MAC.sig) (k : W) :=
  let N := scale p T R I k
  padded (OneAssociatedPrivacyRequest.machine p N) (OneAssociatedPrivacyReply.machine N p.mac I k)
noncomputable def handlers (p : Params) (T R : ℕ) (I : Impl MAC.sig) (k : W) (i : Fin 2) :
    Relay.FwdRoutine (nT (carrierM p T R I k)) 1 :=
  if i=0 then OneAssociatedPrivacyExchange.handler p T R I k else
    OneAssociatedDenialPort.handler p (carrierM p T R I k) T (span T R (I.machine MAC.Alg.sign).time)
noncomputable def machine (p : Params) (I : Impl MAC.sig) (k : W) (A : Machine 2) (R : ℕ) :=
  let H := handlers p A.time R I k
  InlineFwd.fwdMachine H A [] (∑ i,(H i).time) (span A.time R (I.machine MAC.Alg.sign).time)
theorem bounded {σ : Type} (p : Params) (I : Impl MAC.sig) (k : W) (O : Fin 1 × W → StateT σ PMF W) (T R : ℕ)
    (bound : ∀ x u z,z∈(O (0,x) u).support → z.1.length≤R) (q : Fin 2 × W) (hq : q.2.length≤T)
    (cs : List W) (u : σ) (hs : cs.length≤1 ∧ (encodeTuple cs).length≤ span T R (I.machine MAC.Alg.sign).time)
    (z : W × List W × σ) (hz : z∈(host p I k O q (cs,u)).support) :
    (z.2.1.length≤1 ∧ (encodeTuple z.2.1).length≤ span T R (I.machine MAC.Alg.sign).time) ∧ z.1.length≤ span T R (I.machine MAC.Alg.sign).time := by
  unfold host at hz
  split at hz
  · cases e : parse p q.2 cs with
    | none => simp [e] at hz;subst z;exact ⟨hs,Nat.zero_le _⟩
    | some a =>
      obtain ⟨l,r,d⟩ := a
      simp only [e] at hz
      obtain ⟨v,hv,ht⟩ := (PMF.mem_support_bind_iff ..).mp hz
      obtain ⟨t,tagSupport,rfl⟩ := (PMF.mem_support_map_iff ..).mp ht
      have c := bound _ _ _ hv
      have tlen := ElGamalR.length_out1_le I MAC.Alg.sign _ _ _ tagSupport
      have eq := OneAssociatedSigningInline.canonical p q.2 cs l r d e
      rw [eq] at hq;simp [GGM.length_encodeTuple'] at hq
      simp [GGM.length_encodeTuple',span];omega
  · rw [PMF.mem_support_pure_iff] at hz;subst z
    refine ⟨hs,?_⟩
    unfold deny;split <;> first | exact Nat.zero_le _ | (split <;> simp [span] <;> omega)
private theorem constant {α β : Type} (D : PMF α) (y : β) : D.map (fun _ => y)=PMF.pure y := PMF.map_const ..
private theorem changeLaw {n l : ℕ} {σ : Type} {O : Fin l × W → StateT σ PMF W} {H : Relay.FwdRoutine n l}
    {ws : Fin n → W} {μ ν : σ → PMF ((Fin n → W) × σ)} (h : Relay.FwdRuns O H ws μ) (eq : ∀ s,μ s=ν s) :
    Relay.FwdRuns O H ws ν := (funext eq) ▸ h
theorem faithful {σ : Type} (p : Params) (I : Impl MAC.sig) (k : W) (A : Machine 2) (R : ℕ) (O : Fin 1 × W → StateT σ PMF W)
    (bound : ∀ x u z,z∈(O (0,x) u).support → z.1.length≤R) (neutral : ∀ u,O (0,[]) u=PMF.pure ([],u)) (w : W) (u : σ) :
    (machine p I k A R).runWith O w u=(A.runWith (host p I k O) w ([],u)).map (fun r => (r.1,r.2.2)) := by
  let H := handlers p A.time R I k
  let S := span A.time R (I.machine MAC.Alg.sign).time
  apply InlineFwd.runWith_fwdMachine H A [] (∑ i,(H i).time) S O encodeTuple
    (fun cs => cs.length≤1 ∧ (encodeTuple cs).length≤S) (host p I k O)
  · exact fun i => Finset.single_le_sum (fun a _ => Nat.zero_le ((H a).time)) (Finset.mem_univ i)
  · intro i q cs hq hs
    by_cases he : i=0
    · subst i
      cases e : parse p q cs with
      | none =>
        have hh := OneAssociatedPrivacyExchange.transaction O p A.time R I k q cs [] [] [] hq hs.2
          (by simp) (by simp) (by simp) (by simp [OneAssociatedPrivacyRequest.fields,e])
        simpa [H,handlers,carrierM,host,e,neutral,constant,OneAssociatedPrivacyReply.outcome,PMF.map_comp,Function.comp_def,
          OneAssociatedPrivacyReply.output,hd] using hh
      | some a =>
        obtain ⟨l,r,d⟩ := a
        have eq := OneAssociatedSigningInline.canonical p q cs l r d e
        have size := hq;rw [eq] at size;simp [GGM.length_encodeTuple'] at size
        have hh := OneAssociatedPrivacyExchange.transaction O p A.time R I k q cs (encodeTuple [l,r]) [true] d hq hs.2
          (by simp [GGM.length_encodeTuple',scale];omega) (by simp) (by omega) (by simp [OneAssociatedPrivacyRequest.fields,e])
        apply changeLaw hh
        intro s
        simp only [host,ite_true,e,PMF.map_bind]
        apply Cslib.Probability.PMF.bind_congr_on_support
        intro v hv
        have ha := List.take_of_length_le (bound _ s v hv)
        simp only [ha,OneAssociatedPrivacyReply.outcome,PMF.map_comp,Function.comp_def,OneAssociatedPrivacyReply.output,hd,
          List.headD_cons,ite_true]
        rfl
    · simpa [H,handlers,he,host,S] using OneAssociatedDenialPort.runs O p (carrierM p A.time R I k) A.time S q cs hq hs.1 hs.2
  · intro i q cs s hq hs z hz;exact bounded p I k O A.time R bound (i,q) hq cs s hs z hz
  · simp [encodeTuple_nil,S,span]
  · rfl
end Foundations.OneAssociatedPrivacyInline
