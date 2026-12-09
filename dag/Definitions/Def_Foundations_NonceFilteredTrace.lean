import Definitions.Def_Foundations_NonceWordGame

/-! # Transcript consistency of the nonce-word adapter
Against an arbitrary signing table, fixing the compiled program's private
coins preserves the complete list of successful typed calls, including order. -/
namespace Foundations.NonceFilteredTrace
open SigabaNeo Cslib NonceWordFilter
abbrev Item (p : NonceMAC.Params) (Y : Type) := Args p × Y

def walk {p : NonceMAC.Params} {Y α : Type} (f : Args p → Y) :
    OracleComp (fun _ : Args p => Y) α → α × List (Item p Y)
  | .pure v => (v,[])
  | .liftBind q cont => let tail := walk f (cont (f q)); (tail.1,(q,f q)::tail.2)

theorem interpret {p : NonceMAC.Params} {Y α : Type} (f : Args p → Y)
    (a : OracleComp (fun _ : Args p => Y) α) :
    OracleComp.interpret (fun q => PMF.pure (f q)) a = PMF.pure (walk f a).1 := by
  induction a with
  | pure => rfl
  | liftBind q cont ih => change (PMF.pure (f q)).bind _ = _; rw [PMF.pure_bind]; exact ih _

def pack {p : NonceMAC.Params} {Y : Type} (enc : Y → W) (v : Item p Y) := entry v.1 (enc v.2)
def nonce {p : NonceMAC.Params} {Y : Type} (v : Item p Y) := v.1.2.val

theorem invariant {p : NonceMAC.Params} {Y : Type} (enc : Y → W) (f : Args p → Y)
    (a : WordProgram) (s : Signed) (hs : (s.map (·.2.2)).Nodup)
    (ω : ProbOracleComp.Coins (adapt (p:=p) enc a s)) :
    let result := walk f (ProbOracleComp.fixCoins (adapt enc a s) ω)
    result.1.2 = s ++ result.2.map (pack enc) ∧ (s.map (·.2.2) ++ result.2.map nonce).Nodup := by
  let Good := fun (history : Signed) (prog : ProbOracleComp (fun _ : Args p => Y) (W × Signed)) =>
    ∀ v : ProbOracleComp.Coins prog, let res := walk f (ProbOracleComp.fixCoins prog v)
    res.1.2 = history ++ res.2.map (pack enc) ∧ (history.map (·.2.2) ++ res.2.map nonce).Nodup
  suffices goal : Good s (adapt enc a s) from goal ω
  clear ω
  induction a generalizing s with
  | pure v =>
    intro ω
    change s = s ++ [] ∧ (s.map (fun v : NonceMAC.Triple => v.2.2) ++ []).Nodup
    simpa using hs
  | liftBind op cont ih =>
    cases op with
    | inl n =>
      rintro ⟨j,ω'⟩
      exact ih j s hs ω'
    | inr q =>
      rw [adapt]
      split
      · exact ih [] s hs
      · rename_i v h
        intro ω
        let s' := s ++ [entry v (enc (f v))]
        have fresh := NonceWordFilter.fresh h
        have clean : (s'.map (·.2.2)).Nodup := by
          simpa only [s',entry,List.map_append,List.map_singleton] using hs.append (List.nodup_singleton v.2.val) (List.disjoint_singleton.mpr fresh)
        have hh := ih (enc (f v)) s' clean (ω (f v))
        simpa only [ProbOracleComp.fixCoins,walk,List.map_cons,List.map_nil,s',List.map_append,
          List.map_singleton,List.append_assoc,List.singleton_append,pack,nonce,entry,List.nil_append] using hh

end Foundations.NonceFilteredTrace
