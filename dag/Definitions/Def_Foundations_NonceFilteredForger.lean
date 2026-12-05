import Definitions.Def_Foundations_NonceFilteredTrace

/-! # Sending only fresh nonces to the Carter–Wegman game
The default candidate on malformed output can only increase typed success.
On every successful native output the adapter returns that exact candidate. -/
namespace Foundations.NonceFilteredForger
open SigabaNeo Cslib NonceWordFilter NonceFilteredTrace NonceWordGame
open Cslib.Crypto.Protocols.CarterWegman

abbrev M (p : NonceMAC.Params) := {m : W // NonceMAC.IsMsg p m}
abbrev N (p : NonceMAC.Params) := {n : W // NonceMAC.IsNonce p n}

noncomputable def candidate {p : NonceMAC.Params} {Y : Type} (read : W → Option Y) (fallback : Item p Y)
    (w : W) : Item p Y :=
  match decodeArgs 3 w with
  | some [m,t,v] => if h : NonceMAC.IsMsg p m ∧ NonceMAC.IsNonce p v then
      match read t with
      | some y => ((⟨m,h.1⟩,⟨v,h.2⟩),y)
      | none => fallback
    else fallback
  | _ => fallback

noncomputable def forger {p : NonceMAC.Params} {Y : Type} [Fintype Y] (enc : Y → W)
    (read : W → Option Y) (fallback : Item p Y) (a : WordProgram) : NonceForger (M p) (N p) Y where
  Coins := ProbOracleComp.Coins (adapt (p:=p) enc a [])
  coins := ProbOracleComp.coinLaw (adapt enc a [])
  forge ω := (ProbOracleComp.fixCoins (adapt enc a []) ω).map (fun z => candidate read fallback z.1)

theorem accepted {p : NonceMAC.Params} {Y : Type} [AddCommGroup Y] [DecidableEq Y]
    {K : Type} (H : K → M p → Y) (k : K) (pad : N p → Y)
    (enc : Y → W) (read : W → Option Y) (inverse : ∀ y,read (enc y)=some y)
    (fallback : Item p Y) (w : W) (tr : List (Item p Y)) (clean : (tr.map nonce).Nodup)
    (win : score enc (fun q => sign H k (pad q.2) q.1) (w,tr.map (pack enc))=true) :
    checkNonceSUF H k pad tr (candidate read fallback w) = true := by
  unfold score at win
  unfold candidate
  cases h : decodeArgs 3 w with
  | none => simp [h] at win
  | some xs =>
    rcases xs with _|⟨m,_|⟨t,_|⟨v,_|xs⟩⟩⟩ <;> try exact False.elim (by simpa [h] using win)
    by_cases hv : NonceMAC.IsMsg p m ∧ NonceMAC.IsNonce p v
    · simp only [Prod.fst,Prod.snd,h,dif_pos hv,decide_eq_true_eq] at win
      let q : Args p := (⟨m,hv.1⟩,⟨v,hv.2⟩)
      let y := sign H k (pad q.2) q.1
      obtain ⟨fresh,eq⟩ := win
      change t=enc y at eq
      subst t
      simp only [dif_pos hv,inverse]
      have out : (q,y) ∉ tr := fun hm => fresh (List.mem_map.mpr ⟨(q,y),hm,rfl⟩)
      have good : (tr.map (fun z => z.1.2)).Nodup := by
        apply List.Nodup.of_map Subtype.val
        rw [List.map_map]
        exact clean
      simpa [checkNonceSUF,good,verify,q,y,sign] using out
    · simp [h,hv] at win

theorem logged {p : NonceMAC.Params} {Y α K : Type} [AddCommGroup Y] (H : K → M p → Y)
    (k : K) (pad : N p → Y) (a : OracleComp (fun _ : Args p => Y) α) (tr : List (Item p Y)) :
    (OracleComp.interpret (nonceFnHandler H k pad) a).run tr =
      let r := walk (fun q => sign H k (pad q.2) q.1) a
      PMF.pure (r.1,tr++r.2) := by
  induction a generalizing tr with
  | pure b => change PMF.pure (b,tr) = _; simp [walk]
  | liftBind q cont ih =>
    let t := sign H k (pad q.2) q.1
    change ((PMF.pure (t,tr++[(q,t)])).bind _) = _
    rw [PMF.pure_bind]
    change (OracleComp.interpret (nonceFnHandler H k pad) (cont t)).run (tr++[(q,t)]) = _
    rw [ih];simp [walk,t,List.append_assoc]

theorem one {p : NonceMAC.Params} {Y K : Type} [AddCommGroup Y] [Fintype Y] [DecidableEq Y]
    (H : K → M p → Y) (k : K) (pad : N p → Y) (enc : Y → W) (read : W → Option Y)
    (inverse : ∀ y,read (enc y)=some y) (fallback : Item p Y) (a : WordProgram) :
    let f := fun q : Args p => sign H k (pad q.2) q.1
    let A := forger enc read fallback a
    ((evaluate f (adapt enc a [])).map (score enc f)) true ≤
      (A.coins.bind fun ω => ((OracleComp.interpret (nonceFnHandler H k pad) (A.forge ω)).run []).map
        (fun r => checkNonceSUF H k pad r.2 r.1)) true := by
  classical
  dsimp only
  let f := fun q : Args p => sign H k (pad q.2) q.1
  let prog := adapt (p:=p) enc a []
  unfold evaluate
  rw [←ProbOracleComp.bind_interpret_fixCoins,PMF.map_bind,PMF.bind_apply,PMF.bind_apply]
  apply ENNReal.tsum_le_tsum
  intro ω
  apply mul_le_mul_of_nonneg_left _ zero_le
  let plain := ProbOracleComp.fixCoins prog ω
  let v := walk f plain
  have inv := invariant enc f a [] (by simp) ω
  change v.1.2 = [] ++ v.2.map (pack enc) ∧ (_ ++ v.2.map nonce).Nodup at inv
  have eq := inv.1
  have hn : (v.2.map nonce).Nodup := by simpa using inv.2
  rw [NonceFilteredTrace.interpret,PMF.pure_map]
  change (PMF.pure (score enc f v.1)) true ≤ _
  by_cases win : score enc f v.1=true
  · have he : (v.1.1,v.2.map (pack enc)) = v.1 := Prod.ext rfl eq.symm
    have good := accepted H k pad enc read inverse fallback v.1.1 v.2 hn (he.symm ▸ win)
    change _ ≤ (((OracleComp.interpret (nonceFnHandler H k pad) ((fun z : W × Signed => candidate read fallback z.1) <$> plain)).run []).map _) true
    rw [OracleComp.interpret_map]
    change _ ≤ ((((OracleComp.interpret (nonceFnHandler H k pad) plain).run []).map (fun z => (candidate read fallback z.1.1,z.2))).map _) true
    rw [logged,PMF.pure_map,PMF.pure_map]
    simpa [v,plain,f,prog,win] using (show (PMF.pure (score enc f v.1)) true ≤
      (PMF.pure (checkNonceSUF H k pad v.2 (candidate read fallback v.1.1))) true from by rw [win,good])
  · simp [PMF.pure_apply,Ne.symm win]

end Foundations.NonceFilteredForger
