import Proofs.QuicOnClientHelloWalk

namespace Quic.OnClientHello.Registered
open Quic.TPRead (Wire Context)
open Quic.OnEE (word malformed)
open Quic.Baseline

private theorem truncated {xs : Wire} (h : xs.length < 2) : word xs = none := by
  match xs with
  | [] | [_] => rfl
  | _::_::_ => simp only [List.length_cons] at h;omega

theorem Front.reject {wire : Wire} {path : HeaderPath} {code : Nat}
    (plan : Front wire path (.reject code)) : parse wire = .error code := by
  cases plan with
  | short bad => rw [parse,truncated bad];rfl
  | version field bad =>
    simp [parse,decode,field,bad,Bind.bind,Except.bind,illegal]
    <;> rfl
  | random field bad =>
    simp [parse,decode,field,List.drop_eq_nil_of_le bad,Bind.bind,Except.bind]
    <;> rfl
  | session field sid bad =>
    simp [parse,decode,field,sid,bad,Bind.bind,Except.bind,protocol]
    <;> rfl
  | missingSize field sid bad =>
    simp [parse,decode,field,sid,truncated bad,Bind.bind,Except.bind,malformed]
    <;> rfl
  | overlong field sid size bad =>
    simp [parse,decode,field,sid,size,bad,Bind.bind,Except.bind,malformed]
    <;> rfl
  | odd field sid size fit bad =>
    simp [parse,decode,field,sid,size,Nat.not_lt.mpr fit,bad,Bind.bind,Except.bind,malformed]
    <;> rfl
  | methods field sid size fit values bad =>
    rw [parseAfterSuites field sid size fit values,bad];rfl
  | block field sid size fit values good bad =>
    rw [parseAfterSuites field sid size fit values,good]
    simp [Except.bind,parseExtensions,decode,bad,Bind.bind,malformed]
    <;> rfl

def HeaderDecision.position (b : Buffers) : HeaderDecision → Address
  | .reject _ => b.start
  | .scan n _ exts => parameterMark (exts.length/4) (extensionStart b n) b.start exts

theorem PublicDecision.position {c d : Context} {left right : HeaderDecision}
    (same : PublicDecision c d left right) (b : Buffers) :
    HeaderDecision.position b left = HeaderDecision.position b right := by
  cases same with
  | reject => rfl
  | scan n values block =>
    rw [HeaderDecision.position,HeaderDecision.position,block.size,publicMark block]

theorem initialPublic (c d : Context) (values : List Nat) :
    PublicOffers c d (initialOffers values) (initialOffers values) :=
  .agree (initialOffers values) .empty

end Quic.OnClientHello.Registered
