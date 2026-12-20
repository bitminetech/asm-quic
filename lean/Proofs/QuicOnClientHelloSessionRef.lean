import Proofs.QuicOnClientHelloRandomSpan

namespace Quic.OnClientHello.Registered
open Quic.TPRead (Wire Context)

theorem nonemptySession {wire xs ys : Wire} {n : Nat}
    (field : OnEE.word wire = some (771,xs)) (sid : byte (xs.drop 32) = some (n,ys))
    (bad : n ≠ 0) (ctx : Context) (retry : Bool) (prior : OnClientHello.State) :
    reference ctx retry prior wire = (10,prior) := by
  simp [reference,prepare,parse,decode,field,sid,bad,Bind.bind,Except.bind,protocol]
  rfl

end Quic.OnClientHello.Registered
