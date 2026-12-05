import Definitions.Def_Foundations_OneAssociatedDenialPort

/-! Inline both source channels into one MAC channel. A valid challenge
encrypts the selected message locally, forwards the ciphertext/AD pair,
and records the exact public wire. Every other path is local. -/
namespace Foundations.OneAssociatedSigningInline
open SigabaNeo Cslib Turing OneAssociatedGame EtMR
open OneAssociatedSemantic (parse deny)
noncomputable def host {σ : Type} (p : Params) (E : Impl Cipher.sig) (ke : W) (b : Bool)
    (O : Fin 1 × W → StateT σ PMF W) (q : Fin 2 × W) (s : List W × σ) : PMF (W × List W × σ) :=
  if q.1=0 then match parse p q.2 s.1 with
  | none => PMF.pure ([],s)
  | some (l,r,d) => (Cipher.enc p.cipher E ke (if b then r else l)).bind (fun c =>
      (O (0,encodeTuple [c,d]) s.2).map fun z =>
        let w := encodeTuple [c,z.1]
        (w,[encodeTuple [w,d]],z.2))
  else PMF.pure (deny p q.2 s.1,s)
theorem canonical (p : Params) (q : W) (cs : List W) (l r d : W) (h : parse p q cs=some (l,r,d)) :
    q=encodeTuple [l,r,d] := by
  unfold parse at h
  split at h
  next l' r' d' dec =>
    split at h <;> simp_all
    exact (EtM.decodeArgs_some dec).2.symm
  next => contradiction
def span (T lim : ℕ) := 32*(T+lim+1)
noncomputable def handlers (p : Params) (M : Machine) (T lim S : ℕ) (i : Fin 2) :
    Relay.FwdRoutine (nT M) 1 :=
  if i=0 then OneAssociatedGatedExchange.handler p M T lim S else OneAssociatedDenialPort.handler p M T S
noncomputable def base (A : Machine 2) (p : Params) (E : Impl Cipher.sig) (ke : W) :=
  A.time+(Cipher.paramsWord p.cipher).length+ke.length+(E.machine Cipher.Alg.enc).time
noncomputable def machine (A : Machine 2) (p : Params) (E : Impl Cipher.sig) (ke : W) (b : Bool) (lim : ℕ) :=
  let B := base A p E ke
  let M := OneAssociatedChoice.core B b p.cipher E ke
  let S := span B lim
  let H := handlers p M A.time lim S
  InlineFwd.fwdMachine H A [] (∑ i,(H i).time) S
theorem bounded {σ : Type} (p : Params) (E : Impl Cipher.sig) (ke : W) (b : Bool) (O : Fin 1 × W → StateT σ PMF W)
    (B lim : ℕ) (ht : (E.machine Cipher.Alg.enc).time≤B) (hlim : ∀ x u z,z∈(O (0,x) u).support → z.1.length≤lim)
    (q : Fin 2 × W) (hq : q.2.length≤B) (cs : List W) (u : σ) (hs : cs.length≤1 ∧ (encodeTuple cs).length≤span B lim)
    (z : W × List W × σ) (hz : z∈(host p E ke b O q (cs,u)).support) :
    (z.2.1.length≤1 ∧ (encodeTuple z.2.1).length≤span B lim) ∧ z.1.length≤span B lim := by
  unfold host at hz;split at hz
  · cases h : parse p q.2 cs with
    | none => simp only [h,PMF.mem_support_pure_iff] at hz;subst z;exact ⟨hs,Nat.zero_le _⟩
    | some z' =>
      obtain ⟨l,r,d⟩ := z'
      simp only [h,PMF.mem_support_bind_iff] at hz
      obtain ⟨c,hc,hr⟩ := hz
      obtain ⟨⟨tag,t⟩,ha,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
      have hd := canonical p _ _ _ _ _ h
      rw [hd] at hq
      have ct := ElGamalR.length_enc_le _ _ _ _ _ hc
      have tagLen := hlim _ u (tag,t) ha
      simp [GGM.length_encodeTuple',span,ElGamalR.TE] at *;omega
  · rw [PMF.mem_support_pure_iff] at hz
    subst z;refine ⟨hs,?_⟩
    simp only [deny];split <;> simp [span] <;> split <;> simp [span] <;> omega

theorem faithful {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (A : Machine 2) (p : Params) (E : Impl Cipher.sig)
    (ke : W) (b : Bool) (lim : ℕ) (hlim : ∀ x u z,z∈(O (0,x) u).support → z.1.length≤lim) (w : W) (u : σ) :
    (machine A p E ke b lim).runWith O w u =
      (A.runWith (host p E ke b O) w ([],u)).map (fun r => (r.1,r.2.2)) := by
  let B := base A p E ke
  let S := span B lim
  let M := OneAssociatedChoice.core B b p.cipher E ke
  let H := handlers p M A.time lim S
  apply InlineFwd.runWith_fwdMachine H A [] (∑ i,(H i).time) S O encodeTuple
    (fun cs => cs.length≤1 ∧ (encodeTuple cs).length≤S) (host p E ke b O)
  · exact fun i => Finset.single_le_sum (fun a _ => Nat.zero_le ((H a).time)) (Finset.mem_univ i)
  · intro o q cs hq hs
    by_cases he : o=0
    · subst o
      cases hr : parse p q cs with
      | none =>
        simpa [H,handlers,host,hr] using OneAssociatedGatedExchange.denied O p M A.time lim S q cs hr hq hs.2
      | some z =>
        obtain ⟨l,r,d⟩ := z
        have ce := (OneAssociatedSemantic.parsed p hr).1
        subst cs
        have eq := canonical p q [] l r d hr
        subst q
        have length := hq
        simp [GGM.length_encodeTuple'] at length
        have law : M.run (encodeTuple [l,r,d])=(Cipher.enc p.cipher E ke (if b then r else l)).map
            (fun c => encodeTuple [encodeTuple [c,d],encodeTuple [c,d]]) := by
          rw [show M=OneAssociatedChoice.core B b p.cipher E ke from rfl,OneAssociatedChoice.core,
            Machine.run_andThenLin,OneAssociatedChoice.pick B b l r d (by dsimp [B,base];omega)
              (by dsimp [B,base];omega) (by dsimp [B,base];omega),PMF.pure_bind]
          apply OneAssociatedRequest.law <;> dsimp [B,base] <;> first | omega | (split_ifs <;> omega)
        have v := OneAssociatedGatedExchange.admitted O p M A.time lim S _ d _ law (by simp [hr]) hq hlim
        simpa only [H,handlers,host,hr,Tape.Prog.encodeTuple_nil,ite_true,PMF.map_bind,PMF.map_comp,Function.comp_def] using v
    · simpa [H,handlers,he,host] using OneAssociatedDenialPort.runs O p M A.time S q cs hq hs.1 hs.2
  · intro o q cs t hq hs z hz
    exact bounded p E ke b O B lim (by dsimp [B,base];omega) hlim (o,q) (by dsimp [B,base];omega) cs t hs z hz
  · simp [Tape.Prog.encodeTuple_nil,S,span]
  · rfl
end Foundations.OneAssociatedSigningInline
