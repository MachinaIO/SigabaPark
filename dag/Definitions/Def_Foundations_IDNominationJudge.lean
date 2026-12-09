import Definitions.Def_Foundations_IDBankChronology
/-! # The named verifier accepts the physical chronological nomination
When slots share a commitment and challenge, the serialized index denotes
their first common chronological entry. The response still passes the actual
Sigma acceptance test at precisely that challenge. -/
namespace Foundations.IDNominationJudge
open SigabaNeo Cslib SigmaProtocol IDNamedFork IDBankChronology IDNormalSlot
private theorem len {h : ℕ} (cs : List (C h)) (l : List W) : (tag cs l).length=l.length := by
  induction l generalizing cs with
  | nil => rfl
  | cons a l ih => simp [tag,ih]
private theorem atPos {h : ℕ} (cs : List (C h)) (l : List W) (i : ℕ) (hit : i<l.length) :
    (tag cs l)[i]?=some (l[i],cs.getD i (fun _ => false)) := by
  induction l generalizing cs i with
  | nil => simp at hit
  | cons a l ih =>
    cases i with
    | zero => cases cs <;> rfl
    | succ i =>
      have b : i<l.length := by simpa using hit
      rw [tag,List.getElem?_cons_succ,ih _ _ b]
      cases cs <;> rfl
private theorem inject {h : ℕ} : Function.Injective (@IDResumeRegisters.entry h) := by
  rintro ⟨a,c⟩ ⟨b,d⟩ eq
  have aa := congrArg (IDHostCircuit.nth 0) eq
  have bb := congrArg (IDHostCircuit.nth 1) eq
  simp [IDResumeRegisters.entry,IDHostCircuit.nth_tuple,List.getD] at aa bb
  exact Prod.ext aa bb
private theorem no_pair : decodeArgs 2 []=none := by
  cases h : decodeArgs 2 [] with
  | none => rfl
  | some xs =>
    have e := EtM.decodeArgs_some h
    cases xs with
    | nil => simp at e
    | cons x xs => simp [SigabaNeo.Tape.Prog.encodeTuple_cons,Turing.MultiTapeTM.frame] at e
theorem equality {r : ℕ} (R : Relation) (p : Params) (J : Impl sig) (y : R.Y) (keep : W → W)
    (s : IDNormalHost.S r p.chalLen) (ts log : List W) (v : Fin r → C p.chalLen) (lim : log.length≤r)
    (hist : IDSessionLog.All (Accepting p J y) (List.ofFn v) log s.2) :
    let st : IDSessionResume.State r p.chalLen := ((s,ts),tag (List.ofFn v) log)
    (IDNativeForkGame.judge R p J y v (IDChronologicalNomination.value (IDResumeRegisters.word st) r,log)).1.isSome =
      (IDRepeatedHost.winner (IDNormalHost.project keep s).2).isSome := by
  intro st
  rw [IDNamedOutput.exact_output keep st (by change (tag _ log).length≤r;simpa [len] using lim)]
  cases win : IDRepeatedHost.winner (IDNormalHost.project keep s).2 with
  | none =>
    have p0 : IDNamedOutput.pick keep st=[] := by simp [IDNamedOutput.pick,st,win]
    rw [p0];simp [IDNativeForkGame.judge,IDRepeatedHost.readSlot,no_pair]
  | some i =>
    have yes := List.find?_some (p:=fun j => ((IDNormalHost.project keep s).2 j).won) win
    cases sl : s.2 i with
    | unused => simp [IDNormalHost.project,sl,view,IDDirectBridge.after] at yes
    | pending t c => simp [IDNormalHost.project,sl,view,IDDirectBridge.after] at yes
    | closed t c z =>
      cases z with
      | none => simp [IDNormalHost.project,sl,view,IDDirectBridge.after] at yes
      | some z =>
        have ok := hist i
        rw [sl] at ok
        obtain ⟨⟨a,ha,hc⟩,accept⟩ := ok
        obtain ⟨lt,ht⟩ := List.getElem?_eq_some_iff.mp ha
        let rows := (tag (List.ofFn v) log).map IDResumeRegisters.entry
        let needle := IDResumeRegisters.entry (t,c)
        have here := atPos (List.ofFn v) log a lt
        rw [ht,hc] at here
        have mem : needle∈rows := List.mem_map_of_mem (List.mem_of_getElem? here)
        let b := rows.idxOf needle
        have br : b<rows.length := List.idxOf_lt_length_iff.mpr mem
        have bl : b<log.length := by simpa [rows,len] using br
        let j : Fin r := ⟨b,lt_of_lt_of_le bl lim⟩
        have eq : rows[b]?=some needle := List.getElem?_idxOf mem
        have pos := atPos (List.ofFn v) log b bl
        change ((tag (List.ofFn v) log).map IDResumeRegisters.entry)[b]?=_ at eq
        rw [List.getElem?_map,pos] at eq
        have pair := inject (Option.some.inj eq)
        have nonce : v j=c := by simpa [List.getD,j,j.isLt] using congrArg Prod.snd pair
        have comm : log[b]=t := congrArg Prod.fst pair
        have raw : IDNamedOutput.pick keep st=encodeTuple [unary j.val,z] := by
          simp [IDNamedOutput.pick,st,win,sl,IDNominate.response,rows,needle] at mem ⊢
          simp [mem,j,b,rows,needle]
        rw [raw]
        have read := (IDMarkedDispatch.read_iff j _ z).mpr rfl
        have cert : Accepting p J y (log[j.val]?.getD []) (List.ofFn (v j)) z := by
          rw [List.getElem?_eq_getElem bl,Option.getD_some,comm,nonce];exact accept z rfl
        simp only [IDNativeForkGame.judge,read]
        rw [if_pos ⟨bl,cert⟩];rfl
end Foundations.IDNominationJudge
