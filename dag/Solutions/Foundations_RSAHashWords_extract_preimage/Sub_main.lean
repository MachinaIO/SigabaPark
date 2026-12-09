import Definitions.Def_Foundations_Impl_RSAHashWordCollision

open Foundations.RSAHashWords

theorem solution {p q e x a a' b b' : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p≠q)
    (he : e.Prime) (hc : e.Coprime ((p-1)*(q-1))) (hφ : 1<(p-1)*(q-1))
    (hx : x<p*q) (hxu : x.Coprime (p*q)) (ha : 0<a) (hal : a<p*q)
    (ha' : 0<a') (hal' : a'<p*q) (hb : b<e) (hb' : b'<e) (hd : (a,b)≠(a',b'))
    (hh : a^e*(x^e%(p*q))^b%(p*q) = a'^e*(x^e%(p*q))^b'%(p*q)) :
    root (p*q) e (x^e%(p*q)) a a' b b' = x := by
  exact root_ok hp hq hne he hc hφ hx hxu ha hal ha' hal' hb hb' hd hh
