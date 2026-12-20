import Proofs.QuicOnClientHelloSessionRef

namespace Quic.OnClientHello.Registered
open Quic.TPRead (Wire Context)

variable {wire xs ys body : Wire} {n : Nat}

theorem shortSuiteLength (field : OnEE.word wire = some (771,xs))
    (sid : byte (xs.drop 32) = some (0,ys)) (bad : ys.length < 2)
    (ctx : Context) (retry : Bool) (prior : OnClientHello.State) :
    reference ctx retry prior wire = (306,prior) := by
  have fail : OnEE.word ys = none := by
    cases eq : OnEE.word ys with
    | none => rfl
    | some p =>
      obtain ⟨n,body⟩ := p
      exact False.elim ((Nat.not_lt.mpr (word_size eq)) bad)
  simp [reference,prepare,parse,decode,field,sid,fail,Bind.bind,Except.bind,OnEE.malformed]
  rfl

theorem longSuiteList (field : OnEE.word wire = some (771,xs))
    (sid : byte (xs.drop 32) = some (0,ys)) (size : OnEE.word ys = some (n,body))
    (bad : body.length < n) (ctx : Context) (retry : Bool) (prior : OnClientHello.State) :
    reference ctx retry prior wire = (306,prior) := by
  simp [reference,prepare,parse,decode,field,sid,size,bad,Bind.bind,Except.bind,OnEE.malformed]
  rfl

end Quic.OnClientHello.Registered
