import Definitions.Def_Foundations_PRFMAC_TapeRed
import Definitions.Def_Foundations_CW_RedSpec

/-! # Routing Carter–Wegman forgeries on tapes

The parser counts both frames of the output. It sends the message to the suffix tape,
the first nonce-length bits of the tag to the prefix tape and the remaining bits to
the comparison tape. The query is therefore the nonce followed by the message.
-/

namespace Foundations.CWR.Tape
open SigabaNeo TRelay PRFMAC.TapeRed
open EtMR

variable (pM : MAC.Params) (pF : PRF.Params)
abbrev N := maxL pM.msgLens
abbrev L := pF.inLen + pF.outLen

def router : Router where
  Ou := CS (N pM) (L pF)
  ou0 := some (0, 0, 0, false)
  ouStep := cStep (N pM) (L pF)
  dest := fun u b =>
    match u with
    | some (_, _, j, _) =>
      if cDest (N pM) (L pF) u b = 3 ∧ j.val < pF.inLen then 1
      else cDest (N pM) (L pF) u b
    | none => 0
  acc := fun u =>
    match u with
    | some (p, i, j, _) => decide (p.val = 2 ∧ i.val ∈ pM.msgLens ∧ j.val = L pF)
    | none => false
  xB := pF.inLen + N pM
  vB := pF.outLen

theorem route_append (R : Router) (u : R.Ou) (a b : List Bool) (k : Fin 4) :
    R.routeFrom u (a ++ b) k =
      R.routeFrom u a k ++ R.routeFrom (a.foldl R.ouStep u) b k := by
  induction a generalizing u with
  | nil => rfl
  | cons c a ih => simp [Router.routeFrom, ih, List.append_assoc]

theorem route_pairs (p : Fin 3) (i : Fin (N pM + 1)) (j : Fin (L pF + 1))
    (u : List Bool) (k : Fin 4) (hk : k ≠ 0) (hp : p.val = 0 ∨ p.val = 1)
    (hi : p.val = 0 → i.val + u.length ≤ N pM)
    (hj : p.val = 1 → j.val + u.length ≤ L pF) :
    (router pM pF).routeFrom (some (p, i, j, false)) (pairs u) k =
      if p.val = 0 then (if k = 2 then u else [])
      else if k = 1 then u.take (pF.inLen - j.val)
      else if k = 3 then u.drop (pF.inLen - j.val) else [] := by
  induction u generalizing i j with
  | nil => simp [pairs, Router.routeFrom]
  | cons b u ih =>
    rcases hp with hp | hp
    · have h : i.val < N pM := by specialize hi hp; simp at hi; omega
      have h' : i.val + 1 + u.length ≤ N pM := by specialize hi hp; simp at hi; omega
      have ep : p = 0 := Fin.ext hp
      subst p
      have E := ih ⟨i.val + 1, by omega⟩ j (fun _ => h') (by intro hbad; contradiction)
      fin_cases k <;> simp_all [pairs, Router.routeFrom, router, cDest, cStep] <;> split <;> decide
    · have h0 : p.val ≠ 0 := by omega
      have h : j.val < L pF := by specialize hj hp; simp at hj; omega
      have h' : j.val + 1 + u.length ≤ L pF := by specialize hj hp; simp at hj; omega
      have ep : p = 1 := Fin.ext hp
      subst p
      have E := ih i ⟨j.val + 1, by omega⟩ (by intro hbad; contradiction) (fun _ => h')
      by_cases hs : j.val < pF.inLen
      · have es : pF.inLen - j.val = (pF.inLen - (j.val + 1)) + 1 := by omega
        fin_cases k <;> simp_all [pairs, Router.routeFrom, router, cDest, cStep] <;> split <;> decide
      · have e0 : pF.inLen - j.val = 0 := by omega
        have e1 : pF.inLen - (j.val + 1) = 0 := by omega
        fin_cases k <;> simp_all [pairs, Router.routeFrom, router, cDest, cStep] <;> split <;> decide

theorem route_encoded (m t : List Bool) (hm : m.length ≤ N pM) (ht : t.length ≤ L pF)
    (k : Fin 4) (hk : k ≠ 0) :
    (router pM pF).route (encodeTuple [m,t]) k =
      (if k = 2 then m else []) ++
      (if k = 1 then t.take pF.inLen else if k = 3 then t.drop pF.inLen else []) := by
  let R := router pM pF
  let i : Fin (N pM + 1) := ⟨m.length, by omega⟩
  let start : R.Ou := some (0, 0, 0, false)
  let mid : R.Ou := some (1, i, 0, false)
  have fm : (pairs m).foldl R.ouStep start = some (0, i, 0, false) := by
    simpa [R, start, i, router] using parse_pairs0 (N pM) (L pF) 0 m 0 (by omega)
  have ft : (pairs t).foldl R.ouStep mid = some (1, i, ⟨t.length, by omega⟩, false) := by
    simpa [R, mid, router] using parse_pairs1 (N pM) (L pF) i t 0 (by omega)
  have rm := route_pairs pM pF 0 0 0 m k hk (by decide) (fun _ => by simpa using hm) (by intro hbad; contradiction)
  have rt := route_pairs pM pF 1 i 0 t k hk (by decide) (by intro hbad; contradiction) (fun _ => by simpa using ht)
  rw [encodeTuple_two, frame_eq, frame_eq, List.append_assoc]
  change R.routeFrom start _ k = _
  rw [route_append, fm]
  change _ ++ ((if (0 : Fin 4) = k then [false] else []) ++ R.routeFrom mid (pairs t ++ [false]) k) = _
  rw [route_append, ft]
  change _ ++ ((if (0 : Fin 4) = k then [false] else []) ++
      (_ ++ ((if (0 : Fin 4) = k then [false] else []) ++ []))) = _
  simpa [R, start, mid, Ne.symm hk, rm, rt] using
    congrArg₂ List.append rm rt

/-- An accepted parse gives exactly the evaluation query and the expected answer. -/
theorem accepted {w : List Bool} (ha : (router pM pF).acc ((router pM pF).ouRun w)) :
    ∃ m t, w = encodeTuple [m,t] ∧ MAC.IsMsg pM m ∧ t.length = L pF ∧
      (router pM pF).xw w = t.take pF.inLen ++ m ∧ (router pM pF).vw w = t.drop pF.inLen := by
  let P := PRFMAC.TapeRed.router (N pM) (L pF)
  change (router pM pF).acc (P.ouRun w) = true at ha
  rcases e : P.ouRun w with _ | ⟨p,i,j,f⟩
  · rw [e] at ha; contradiction
  rw [e] at ha
  change decide (p.val = 2 ∧ i.val ∈ pM.msgLens ∧ j.val = L pF) = true at ha
  obtain ⟨hp, hi, hj⟩ := of_decide_eq_true ha
  obtain ⟨_, hm, ht, hw, _, _⟩ := parse_sound _ _ w p i j f e
  let m := P.route w 2
  let t := P.route w 3
  have he : w = encodeTuple [m,t] := by simpa [PRFMAC.TapeRed.repr, hp, encodeTuple_two, m, t, P] using hw
  have hm' : MAC.IsMsg pM m := by change m.length ∈ pM.msgLens; rwa [hm]
  have ht' : t.length = L pF := ht.trans hj
  have r := route_encoded pM pF m t (length_msg_le _ hm') ht'.le
  refine ⟨m,t,he,hm',ht',?_,?_⟩
  · rw [he, Router.xw, r 1 (by decide), r 2 (by decide)]; simp
  · rw [he, Router.vw, r 3 (by decide)]; simp

theorem complete (m t : List Bool) (hm : MAC.IsMsg pM m) (ht : t.length = L pF) :
    (router pM pF).acc ((router pM pF).ouRun (encodeTuple [m,t])) = true := by
  change (router pM pF).acc ((PRFMAC.TapeRed.router _ _).ouRun _) = true
  rw [parse_complete _ _ _ _ (length_msg_le pM hm) ht.le]
  exact decide_eq_true ⟨rfl, hm, ht⟩

theorem bounded : (router pM pF).Bounded := by
  intro o h
  obtain ⟨m,t,_,hm,ht,hx,hv⟩ := accepted pM pF h
  have hmLen : m.length ≤ N pM := length_msg_le pM hm
  rw [hx,hv]
  change _ ≤ pF.inLen + N pM ∧ _ ≤ pF.outLen
  simp only [List.length_append, List.length_take, List.length_drop]
  unfold L at ht
  omega

/-- Uniform degree-six overhead of the tape relay around its inner machine. -/
theorem factor_le (wl : ℕ) :
    tFactor (router pM pF) wl ≤
      2^40 * (wl + 0 + (pF.inLen + N pM) + L pF + 1)^6 := by
  apply le_trans _ (redFactor_le wl 0 (pF.inLen + N pM) (L pF))
  unfold redFactor tFactor kDesc kSim
  rw [length_paramsWord]
  change 6 * (pF.inLen + N pM) + 3 * pF.outLen + 45 + _ ≤
    6 * (pF.inLen + N pM) + 3 * L pF + 45 + _
  have hcard : Fintype.card (router pM pF).Ou ≤
      Fintype.card (PRFMAC.TapeRed.router (pF.inLen + N pM) (L pF)).Ou := by
    change Fintype.card (CS _ _) ≤ Fintype.card (CS _ _)
    rw [card_CS, card_CS]; gcongr <;> omega
  gcongr <;> first | apply Nat.size_le_size; gcongr <;> omega | unfold L; omega | omega

end Foundations.CWR.Tape
