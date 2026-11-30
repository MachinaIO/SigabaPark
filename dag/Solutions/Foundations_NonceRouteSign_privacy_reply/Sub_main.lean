import Definitions.Def_Foundations_NonceRouteSign

open SigabaNeo Foundations Foundations.NonceRouteSign

theorem solution (N : ℕ) (M : NonceMAC.Params) (J : Impl NonceMAC.sig) (km : List Bool)
    (hm : (NonceMAC.paramsWord M).length ≤ N) (hk : km.length ≤ N)
    (ht : (J.machine NonceMAC.Alg.sign).time ≤ N) :
    (machine N M J km).cost ≤ budget N (J.machine NonceMAC.Alg.sign).cost ∧
      ∀ (c flag d iv st : List Bool), c.length ≤ N → flag.length ≤ N → d.length ≤ N →
        iv.length ≤ N → st.length ≤ N →
        (machine N M J km).run (encodeTuple [c,flag,d,iv,st]) =
          (NonceMAC.sign M J km (encodeTuple [c,d]) iv).map
            (fun t => encodeTuple [if Tape.hd flag then encodeTuple [c,t] else [],st]) := by
  exact ⟨cost N M J km hm hk ht, fun c f d iv log hc hf hd hi hs =>
    law N M J km c f d iv log hc hf hd hi hs hm hk ht⟩
