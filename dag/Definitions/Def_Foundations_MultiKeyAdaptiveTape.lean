import Definitions.Def_Foundations_MultiKeyExchangeTape
import Definitions.Def_Foundations_NonceRouteWorkspace
import Definitions.Def_Foundations_NonceRouteExchange

namespace Foundations.MultiKeyAdaptiveTape
set_option maxRecDepth 4096
open SigabaNeo SigabaNeo.Tape.Prog Turing CSM NonceRouteWorkspace NonceSealTape MultiKeyExchangeTape MultiKeyReplyFormat

def scale (p : Cipher.Params) (T R e : ℕ) := 2*T+R+MultiKeyLocalTape.budget p T e+1

noncomputable def handler (p : Cipher.Params) (I : Impl Cipher.sig) (T R : ℕ) :=
  let n := scale p T R (I.machine Cipher.Alg.enc).cost
  let C := carrier n
  let P := prepare n
  let S := reply p I T n
  ExchangeRoutine.routine C (ops:=1) 0 (padded P S) P S (pad_left ..) (pad_right ..) T R
    (4*nn C+4+P.cost+S.cost) false

noncomputable def out (p : Cipher.Params) (I : Impl Cipher.sig) (q s a : W) :=
  (localLaw p I false (left q s)).bind fun l => (localLaw p I true (right q s)).map fun r => (first r l a,s.tail.tail)

noncomputable def joint {σ : Type} (p : Cipher.Params) (I : Impl Cipher.sig) (R : ℕ)
    (O : Fin 1 × W → StateT σ PMF W) (q : Fin 1 × W) (v : W × σ) :=
  (O (0,host q.2 v.1) v.2).bind fun z =>
    (out p I q.2 v.1 (z.1.take R)).map fun y => (y.1,y.2,z.2)

theorem lengths (q s : W) : (host q s).length≤q.length ∧ (left q s).length≤q.length ∧
    (right q s).length≤q.length := by
  constructor
  · unfold host;split <;> simp
  constructor
  · unfold left;split <;> simp
  · unfold right;split <;> simp

theorem fits (p : Cipher.Params) (I : Impl Cipher.sig) (T R : ℕ) (q s a : W) (hq : q.length≤T)
    (hs : s.length≤2*T) (ha : a.length≤R) (z : W × W) (hz : z∈(out p I q s a).support) :
    z.1.length≤scale p T R (I.machine Cipher.Alg.enc).cost ∧ z.2.length≤2*T := by
  obtain ⟨l,hl,hr⟩ := (PMF.mem_support_bind_iff ..).mp hz
  obtain ⟨r,hrr,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
  have h (b m w) (hm : List.length m≤T) (hw : w∈(localLaw p I b m).support) :
      List.length w≤MultiKeyLocalTape.budget p T (I.machine Cipher.Alg.enc).cost := by
    let M := MultiKeyLocalTape.machine p I b T
    have e : M.run m=localLaw p I b m := MultiKeyLocalTape.law _ _ _ _ _ hm
    exact ((ElGamalM.length_le_time_of_mem M m w (e ▸ hw)).trans (Machine.time_le_cost M)).trans (MultiKeyLocalTape.cost ..)
  have h₁ := h false _ _ ((lengths q s).2.1.trans hq) hl
  have h₂ := h true _ _ ((lengths q s).2.2.trans hq) hrr
  constructor
  · simp only [MultiKeyReplyFormat.first];split_ifs <;> unfold scale <;> omega
  · simp;omega

theorem transaction {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (p : Cipher.Params) (I : Impl Cipher.sig)
    (T R : ℕ) (q s : W) (hq : q.length≤T) (hs : s.length≤2*T) :
    Relay.FwdRuns O (handler p I T R) (Inline.layout q [] s)
      (fun u => (joint p I R O (0,q) (s,u)).map fun z => (Inline.layout q z.1 z.2.1,z.2.2)) := by
  let n := scale p T R (I.machine Cipher.Alg.enc).cost
  let C := carrier n
  let P := prepare n
  let S := reply p I T n
  let B := 4*nn C+4+P.cost+S.cost
  have hn : 4096*n≤nn C := by rw [show nn C = _ from width_eq n];omega
  have ht : T+1≤n := by dsimp [n,scale];omega
  have hs' : s.length≤n := by dsimp [n,scale];omega
  have ha : R≤n := by dsimp [n,scale];omega
  have hq' : q.take (T+1)=q := List.take_of_length_le (by omega)
  have hl := lengths q s
  have htail : s.tail.tail.length≤n := by simp;omega
  have hm (b) : (MultiKeyLocalTape.machine p I b T).time≤n := by
    exact ((Machine.time_le_cost _).trans (MultiKeyLocalTape.cost ..)).trans (by dsimp [n,scale];omega)
  have hlim : CommitQuery.limit C R=R := Nat.min_eq_left (by omega)
  simp only [joint,PMF.map_bind,PMF.map_comp,Function.comp_def]
  apply NonceRouteExchange.step (out:=fun a => out p I q s (a.take R)) C O 0 (padded P S) P S (pad_left ..) (pad_right ..)
    T R B q s (host q s) (encodeTuple [left q s,right q s,s.tail.tail]) (by omega) (by omega)
    (by dsimp [B];omega) (by have := Machine.time_le_cost P;dsimp [B];omega)
    (by have := Machine.time_le_cost S;dsimp [B];omega)
  · simp only [LocalRoutine.input,B,hq',Bool.false_eq_true,ite_false,encodeTuple_cons,encodeTuple_nil,
      List.length_append,SigabaNeo.Tape.Prog.length_frame,List.length_nil];omega
  · simpa [LocalRoutine.input,hq',P] using prepare_law n s q hs' (by omega)
  · omega
  · simp [GGM.length_encodeTuple'];omega
  · intro a
    have e := reply_law p I T n (a.take R) (left q s) (right q s) s.tail.tail
      ((List.length_take_le ..).trans ha) (hl.2.1.trans hq) (hl.2.2.trans hq) htail (by omega) hm
    simpa only [S,hlim,←encodeTuple_cons,out,PMF.map_bind,PMF.map_comp,Function.comp_def] using e
  · intro a z hz
    have h := fits p I T R q s (a.take R) hq hs (List.length_take_le ..) z hz
    change z.1.length≤n ∧ _ at h
    exact ⟨by omega,by dsimp [n,scale] at hn;omega⟩

end Foundations.MultiKeyAdaptiveTape
