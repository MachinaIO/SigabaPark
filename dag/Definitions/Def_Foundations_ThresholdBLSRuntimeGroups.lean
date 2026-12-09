import Definitions.Def_Foundations_ThresholdBLSGroupReply
import Definitions.Def_Foundations_ThresholdBLSVictimPrefix

/-! A single capped serializer takes its owner boundaries on tape, consumes one
fixed-width framed share per row and ignores trailing padded shares. -/
namespace Foundations.ThresholdBLSRuntimeGroups
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib GlueP NumberKit GGMHM
abbrev Word := List Bool
def step (w : ℕ) : Prog 42 := .ifBlank 1 (nop 41)
  (.prim (.pop 1 3) ⨾ .ifBit 3 (frameMoveN 41 2 w) (.prim (.snoc 41 false)))
def scan (w : ℕ) : ℕ → Prog 42
  | 0 => nop 41
  | n+1 => step w ⨾ scan w n
def space (w owners rows : ℕ) := 2*(owners+rows)+2*(rows*w)+2
noncomputable def machine (w owners rows : ℕ) := parseM [1,2] (scan w (owners+rows))
  (space w owners rows+1) (space w owners rows)

def payload (ts : List (Option Word)) := (ts.filterMap id).flatten
def output (ts : List (Option Word)) := ts.flatMap (Option.elim' [false] frameBody)
def tokens (xs : List (List Word)) : List (Option Word) :=
  xs.flatMap (fun owner => owner.map (some ∘ MultiTapeTM.frame) ++ [none])

theorem exec (w n : ℕ) (ts : List (Option Word)) (pad : Word) (s : Store 42)
    (code : s 1=ts.map Option.isSome) (data : s 2=payload ts++pad)
    (hw : ∀ x,some x∈ts → x.length=w) (hn : ts.length≤n) :
    run (scan w n) s 41=s 41++output ts := by
  induction n generalizing ts s with
  | zero =>
    obtain rfl : ts=[] := List.length_eq_zero_iff.mp (by omega)
    simp [scan,output]
  | succ n ih =>
    cases ts with
    | nil => simp [scan,step,code,run_seq,run_ifBlank,ih [] s code data hw (by simp),output]
    | cons a ts =>
      let t := run (step w) s
      have tail : ∀ x,some x∈ts → x.length=w := fun x hx => hw x (.tail _ hx)
      have hlen : ts.length≤n := by simpa using hn
      cases a with
      | none =>
        have ht : t 1=ts.map Option.isSome ∧ t 2=payload ts++pad ∧ t 41=s 41++[false] := by
          simp [t,step,run_ifBlank,run_ifBit,run_seq,run_prim,Prim.apply,code,data,payload,hd,Function.update_apply]
        rw [scan,run_seq,ih ts t ht.1 ht.2.1 tail hlen,ht.2.2]
        simp [output,List.append_assoc]
      | some x =>
        have hx := hw x (.head _)
        have d : s 2=x++(payload ts++pad) := by simpa [payload,List.append_assoc] using data
        have hl : w≤(s 2).length := by simp [d,hx]
        have ht : t 1=ts.map Option.isSome ∧ t 2=payload ts++pad ∧ t 41=s 41++frameBody x := by
          simp [t,step,run_ifBlank,run_ifBit,run_seq,run_prim,Prim.apply,code,hd,
            run_frameMoveN (by decide : (41:Fin 42)≠2),Function.update_apply,hl,d,←hx]
        rw [scan,run_seq,ih ts t ht.1 ht.2.1 tail hlen,ht.2.2]
        simp [output,List.append_assoc]

theorem flags (w n : ℕ) : (scan w n).LoopFree ∧ (scan w n).CoinFree ∧ (scan w n).pcount≤1+n*(3*w+8) := by
  have hs : (step w).LoopFree ∧ (step w).CoinFree ∧ (step w).pcount≤3*w+8 := by
    refine ⟨⟨trivial,trivial,DHM.lf_frameMoveN ..,trivial⟩,?_,?_⟩
    · simpa [step,nop,CoinFree,coinFreeB] using coinFree_frameMoveN (41:Fin 42) 2 w
    · simp [step,pcount,nop,DHM.pcount_frameMoveN];omega
  induction n with
  | zero => simp [scan,nop,LoopFree,CoinFree,coinFreeB,pcount]
  | succ n ih =>
    exact ⟨⟨hs.1,ih.1⟩,by simpa [scan,CoinFree,coinFreeB] using And.intro hs.2.1 ih.2.1,by
      simp only [scan,pcount,Nat.add_mul,one_mul];omega⟩

theorem runTape (w owners rows : ℕ) (ts : List (Option Word)) (pad : Word)
    (hw : ∀ x,some x∈ts → x.length=w) (hn : ts.length≤owners+rows) (hd : (payload ts++pad).length≤rows*w) :
    (machine w owners rows).run (encodeTuple [ts.map Option.isSome,payload ts++pad])=PMF.pure (output ts) := by
  rw [machine,run_parseM _ (by unfold Reserved;decide) _ (flags ..).1 (flags ..).2.1 _ _
    [ts.map Option.isSome,payload ts++pad] rfl
    (by intro y hy;simp only [List.mem_cons,List.not_mem_nil,or_false] at hy;rcases hy with rfl|rfl <;> (try simp only [List.length_map]) <;> unfold space <;> omega)
    (by simp only [GGM.length_encodeTuple',List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.length_map];unfold space;omega)]
  exact congrArg PMF.pure (exec w _ ts pad _ rfl rfl hw hn)

theorem tokenOutput (xs : List (List Word)) : output (tokens xs)=encodeTuple (xs.map encodeTuple) := by
  have block (ys : List Word) : output (ys.map (some ∘ MultiTapeTM.frame))=frameBody (encodeTuple ys) := by
    induction ys with
    | nil => rfl
    | cons y ys ih => simpa [output,encodeTuple_cons,frameBody] using ih
  induction xs with
  | nil => rfl
  | cons ys xs ih =>
    simp only [tokens,List.flatMap_cons,List.map_cons,encodeTuple_cons,frame_eq]
    change output ((ys.map (some ∘ MultiTapeTM.frame)++[none])++tokens xs)=_
    simp only [output,List.flatMap_append] at *
    rw [block,ih]
    simp [List.append_assoc]

def schedule (ns : List ℕ) := ns.flatMap (fun n => List.replicate n true++[false])

theorem tokenSchedule (xs : List (List Word)) :
    (tokens xs).map Option.isSome=schedule (xs.map List.length) := by
  induction xs with
  | nil => rfl
  | cons ys xs ih =>
    simp only [tokens,List.flatMap_cons,List.map_append,List.map_map,List.map_cons,schedule] at *
    rw [ih]
    simp [Function.comp_def,List.map_const']

theorem tokenPayload (xs : List (List Word)) : payload (tokens xs)=(xs.map encodeTuple).flatten := by
  have block (ys : List Word) : payload (ys.map (some ∘ MultiTapeTM.frame))=encodeTuple ys := by
    induction ys with
    | nil => rfl
    | cons y ys ih => simpa [payload,encodeTuple_cons] using ih
  induction xs with
  | nil => rfl
  | cons ys xs ih =>
    simp only [tokens,List.flatMap_cons,List.map_cons,List.flatten_cons]
    change payload ((ys.map (some ∘ MultiTapeTM.frame)++[none])++tokens xs)=_
    simp only [payload,List.filterMap_append,List.flatten_append] at *
    rw [block,ih]
    simp

theorem tokenLength (xs : List (List Word)) : (tokens xs).length=xs.length+(xs.map List.length).sum := by
  induction xs with
  | nil => rfl
  | cons ys xs ih =>
    change ((ys.map (some ∘ MultiTapeTM.frame)++[none])++tokens xs).length=_
    simp only [List.length_append,List.length_map,List.length_cons,List.length_nil,List.map_cons,List.sum_cons,ih]
    omega

theorem grouped (w owners rows : ℕ) (xs : List (List Word)) (pad : Word)
    (width : ∀ ys∈xs,∀ x∈ys,(MultiTapeTM.frame x).length=w)
    (ownerCap : xs.length≤owners) (rowCap : (xs.map List.length).sum≤rows)
    (paddedCap : ((xs.map encodeTuple).flatten++pad).length≤rows*w) :
    (machine w owners rows).run (encodeTuple [schedule (xs.map List.length),(xs.map encodeTuple).flatten++pad])=
      PMF.pure (encodeTuple (xs.map encodeTuple)) := by
  rw [← tokenSchedule,← tokenPayload,← tokenOutput]
  apply runTape
  · intro x hx
    obtain ⟨ys,hy,hm⟩ := List.mem_flatMap.mp hx
    simp [List.mem_append] at hm
    obtain ⟨y,hy',rfl⟩ := hm
    exact width ys hy y hy'
  · have h := tokenLength xs
    omega
  · simpa only [tokenPayload] using paddedCap

theorem copyPrefix (w n : ℕ) (data : Word) :
    ThresholdBLSVictimPrefix.result w (List.replicate w false) (List.replicate n false) data=data.take (n*w) := by
  induction n generalizing data with
  | zero => simp [ThresholdBLSVictimPrefix.result]
  | succ n ih =>
    simp only [List.replicate_succ,ThresholdBLSVictimPrefix.result,Bool.false_eq_true,ite_false,ih]
    rw [Nat.succ_mul,Nat.add_comm]
    exact List.take_add .. |>.symm

theorem flat (w cap : ℕ) (xs : List Word) (pad : Word) (hw : ∀ x∈xs,x.length=w)
    (hn : xs.length≤cap) (hd : (xs.flatten++pad).length≤cap*w) :
    (ThresholdBLSVictimPrefix.machine cap w).run
      (encodeTuple [List.replicate xs.length false,List.replicate w false,xs.flatten++pad])=PMF.pure xs.flatten := by
  rw [ThresholdBLSVictimPrefix.law _ _ _ _ _ (by simp) (by simpa) hd,copyPrefix]
  have lengths (ys : List Word) (all : ∀ x∈ys,x.length=w) : ys.flatten.length=ys.length*w := by
    induction ys with
    | nil => simp
    | cons x ys ih =>
      simp only [List.flatten_cons,List.length_append,List.length_cons,Nat.succ_mul]
      rw [all x (by simp),ih (fun _ h => all _ (by simp [h]))]
      omega
  have len := lengths xs hw
  simp [←len]

theorem cost (w owners rows : ℕ) :
    (machine w owners rows).cost ≤ KM*(space w owners rows+2*(8*(space w owners rows+1)+2)+
      (1+(owners+rows)*(3*w+8))+2)^2 := by
  apply (cost_parseM_le _ (flags ..).1 _ _).trans
  have h := (flags w (owners+rows)).2.2
  gcongr <;> first | exact h | decide
end Foundations.ThresholdBLSRuntimeGroups
