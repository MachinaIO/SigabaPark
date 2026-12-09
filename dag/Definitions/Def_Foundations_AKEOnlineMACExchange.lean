import Definitions.Def_Foundations_AKEOnlineTicketExchange
import Definitions.Def_Foundations_AKEOnlineMACIssuer

/-! Both hidden MAC channels carry the caller's serialized continuation
across a real Game 6.2 query, including its signing history and win flag. -/
namespace Foundations.AKEOnlineMACExchange
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing AKEPartner
open ShamirRoot Yao.PrepWriter Cascade.PacketRoute CSM NonceRouteWorkspace

def wire (B : ℕ) (pre : Bool) :=
  if pre then tuple [field B 2,tuple [field B 1]] else tuple [field B 1,field B 2]
noncomputable def phase (B : ℕ) (pre : Bool) := route B [1,2] (wire B pre)
theorem phase_run (B : ℕ) (pre : Bool) (a b : W) (fit : (encodeTuple [a,b]).length≤B) :
    (phase B pre).M.run (encodeTuple [a,b]) = PMF.pure
      (if pre then encodeTuple [b,encodeTuple [a]] else encodeTuple [a,b]) := by
  rw [phase,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl fit]
  have h (w : W) (hw : w∈[a,b]) := List.take_of_length_le ((field_len _ _ hw).trans fit)
  cases pre <;> simp (config:={decide:=true}) [wire,value_tuple,field,slice,env,Yao.PrepWriter.port,
    GlueP.ld,GlueP.updApp,h a (by simp),h b (by simp)]

noncomputable def routine (op : Fin 2) (B R : ℕ) := Id.run do
  let C := carrier (B+1)
  let p := (phase B true).M
  let s := (phase B false).M
  return ExchangeRoutine.routine C op (padded p s) p s (pad_left ..) (pad_right ..)
    B R (4*nn C+4+p.cost+s.cost) false

theorem forward {S : Type} (O : Fin 2 × W → StateT S PMF W) (op : Fin 2) (B : ℕ) (q st : W)
    (fit : (encodeTuple [st,q]).length≤B)
    (responses : ∀ u,∀ z∈(O (op,q) u).support,z.1.length≤B)
    :
    Relay.FwdRuns O (routine op (3*B+3) B) (Inline.layout q [] st)
      (fun u => (O (op,q) u).map fun z => (Inline.layout q z.1 st,z.2)) := by
  let D := 3*B+3
  let C := carrier (D+1)
  let p := (phase D true).M
  let s := (phase D false).M
  have width : 4096*(D+1) ≤ nn C := by dsimp [C];rw [width_eq];omega
  have hq := (field_len _ q (by simp : q∈[st,q])).trans fit
  have hs := (field_len _ st (by simp : st∈[st,q])).trans fit
  have hpack : (encodeTuple [st]).length=2*st.length+1 := by simp [GGM.length_encodeTuple']
  have lim : CommitQuery.limit C B=B := Nat.min_eq_left (by dsimp [D] at width;omega)
  have cut : q.take (D+1)=q := List.take_of_length_le (by dsimp [D];omega)
  have room : 2*B+1+(encodeTuple [st]).length≤D := by
    simp [GGM.length_encodeTuple'] at fit;dsimp [D];omega
  let out := fun a : W => PMF.pure (a.take B,st)
  have H := NonceRouteExchange.step C O op (padded p s) p s (pad_left ..) (pad_right ..) D B
    (4*nn C+4+p.cost+s.cost) q st q (encodeTuple [st]) (by omega) (by dsimp [D] at width;omega)
    (by omega) (by have := p.time_le_cost;omega) (by have := s.time_le_cost;omega)
    (by simp [LocalRoutine.input,cut];dsimp [D] at width;omega)
    (by simpa [LocalRoutine.input,cut,p] using phase_run D true st q (by dsimp [D];omega))
    (by dsimp [D] at width;omega) (by dsimp [D] at width;omega) out (by
      intro a
      have size : (encodeTuple [a.take B,st]).length≤D := by
        rw [encodeTuple_cons,List.length_append,MultiTapeTM.length_frame]
        have := List.length_take_le B a
        omega
      simpa only [s,lim,out,PMF.pure_map,←encodeTuple_cons,Bool.false_eq_true,ite_false] using
        phase_run D false (a.take B) st size)
    (by intro a r hr
        obtain rfl : r=(a.take B,st) := by simpa [out] using hr
        have := List.length_take_le B a
        dsimp [D] at width
        exact ⟨by dsimp;omega,by dsimp;omega⟩)
  convert H using 1 <;> try rfl
  funext u
  rw [←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro z hz
  obtain ⟨a,u'⟩ := z
  simp [out,List.take_of_length_le (responses u (a,u') hz),Function.comp_def]

open AKEOnlineTickets
theorem signing (g : Scheme) (k peer p q c st : W) (B : ℕ)
    (domain : MAC.IsMsg g.mac (message peer p q c)) (fit : (encodeTuple [st,message peer p q c]).length≤B)
    (sign : (g.M.machine MAC.Alg.sign).time≤B) :
    Relay.FwdRuns (MAC.vqOracle g.mac g.M k) (routine MAC.signOp (3*B+3) B)
      (Inline.layout (message peer p q c) [] st)
      (fun u => (MAC.sign g.mac g.M k (message peer p q c)).map fun t =>
        (Inline.layout (message peer p q c) t st,(u.1++[(message peer p q c,t)],u.2))) := by
  have H := forward (MAC.vqOracle g.mac g.M k) MAC.signOp B (message peer p q c) st fit (by
    intro u z hz;simp [MAC.vqOracle,domain] at hz
    obtain ⟨t,ht,rfl⟩ := hz
    exact (ElGamalR.length_out1_le g.M MAC.Alg.sign _ _ t ht).trans sign)
  simpa [MAC.vqOracle,domain,PMF.map_comp,Function.comp_def] using H

theorem verification (g : Scheme) (k peer p q c t st : W) (B : ℕ)
    (fit : (encodeTuple [st,encodeTuple [message peer p q c,t]]).length≤B) :
    let m := message peer p q c
    let pkt := encodeTuple [m,t]
    Relay.FwdRuns (MAC.vqOracle g.mac g.M k) (routine MAC.verifyOp (3*B+3) B) (Inline.layout pkt [] st)
      (fun u => if MAC.IsMsg g.mac m ∧ (m,t)∉u.1 then
        (MAC.accepts g.mac g.M k m t).map fun b => (Inline.layout pkt (encBit b) st,(u.1,u.2 || b))
        else PMF.pure (Inline.layout pkt [] st,u)) := by
  dsimp only
  have parse : decodeArgs 2 (encodeTuple [message peer p q c,t])=some [message peer p q c,t] := CPACipher.decodeArgs_encodeTuple [message peer p q c,t]
  have lim : 1≤B := by simp [GGM.length_encodeTuple'] at fit;omega
  have H := forward (MAC.vqOracle g.mac g.M k) MAC.verifyOp B (encodeTuple [message peer p q c,t]) st fit (by
    intro u z hz
    simp only [MAC.vqOracle,show MAC.verifyOp≠MAC.signOp by decide,ite_false,parse] at hz
    split at hz
    · obtain ⟨b,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
      cases b <;> exact lim
    · rw [PMF.mem_support_pure_iff] at hz;subst z;exact Nat.zero_le _)
  convert H using 1
  funext u
  simp only [MAC.vqOracle,show MAC.verifyOp≠MAC.signOp by decide,ite_false,parse]
  split <;> simp [PMF.map_comp,Function.comp_def]

open MerkleBounds
theorem resources : ∃ K e : ℕ, ∀ (B : ℕ) (op : Fin 2),
    let R := routine op (3*B+3) B
    R.time+Fintype.card R.State≤K*(B+1)^e := by
  let D := fun B : ℕ => 3*B+3
  have hB : Poly id (fun i : ℕ => i) := linear (by intro;simp)
  have hD : Poly id D := ((const 3).mul hB).add (const 3)
  have hP (b : Bool) : Poly id (fun i => (phase (D i) b).M.cost) := by
    apply Poly.of_le (z:=id) _ (fun i => (phase (D i) b).cost)
    cases b <;> simp only [phase,wire,Bool.false_eq_true,ite_false,ite_true,route,tuple,field,slice,
      cat,framed,lit,List.length_cons,List.length_nil]
    all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  let Wd := fun B => nn (carrier (D B+1))
  have hW : Poly id Wd := ((const (nn (carrier 0))).add ((const 4096).mul (hD.add (const 1)))).of_le
    (fun i => le_of_eq (width_eq _))
  let Y := fun i => 4*Wd i+4+(phase (D i) true).M.cost+(phase (D i) false).M.cost+D i
  have hY : Poly id Y := (((((const 4).mul hW).add (const 4)).add (hP true)).add (hP false)).add hD
  obtain ⟨K,e,h⟩ := (const 2000000).mul (hY.pow 2)
  refine ⟨K,e,fun B op => le_trans ?_ (h B)⟩
  let C := carrier (D B+1)
  let p := (phase (D B) true).M
  let s := (phase (D B) false).M
  have hc : nn C=Wd B := rfl
  have hR := RedJointCost.exchange C op (padded p s) p s (pad_left ..) (pad_right ..)
    (D B) B (4*nn C+4+p.cost+s.cost) (Y B) false
  obtain ⟨u,v⟩ := hR (by dsimp [Y,p,s];omega) (by dsimp [Y,p,s];omega) (by dsimp [Y,p,s];omega)
    (by dsimp [Y,p,s,D];omega) (by dsimp [Y,p,s];omega) (by dsimp [Y,p,s];omega)
  exact (Nat.add_le_add u v).trans_eq (by ring)

end Foundations.AKEOnlineMACExchange
