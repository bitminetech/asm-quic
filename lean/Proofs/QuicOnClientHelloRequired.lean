import Proofs.QuicOnClientHelloParsed

namespace Quic.OnClientHello.Registered

open Quic.TPRead (Wire Context)
open Quic.OnEE (noALPN missing Stored Paired)

def required (q : Offers) : Except Nat Wire :=
  if q.tls13 then
    if q.cipher then
      if q.signature then
        if q.alpn then
          match q.params with
          | some data => .ok data
          | none => .error missing
        else .error noALPN
      else .error handshake
    else .error handshake
  else .error version

theorem requiredParams {q : Offers} {v : Wire} (ok : required q = .ok v) : q.params = some v := by
  unfold required at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> simp_all

theorem decideRequired (sent : Bool) (q : Offers) :
    decideOffer sent q = (do
      let data ← required q
      let selected ← selectGroup sent q
      return (selected,data)) := by
  cases ht : q.tls13 <;> simp [decideOffer,required,ht,Bind.bind,Except.bind] <;> try rfl
  cases q.cipher <;> simp <;> try rfl
  cases q.signature <;> simp <;> try rfl
  cases q.alpn <;> simp <;> try rfl
  cases q.params <;> rfl

theorem sameRequirements {c d : Context} {q r : Offers}
    (seen : PublicOffers c d q r) :
    Paired (TPRead.PublicWire c d) (required q) (required r) := by
  cases seen with
  | agree stored =>
    simp only [required]
    split <;> try exact .rejected _
    split <;> try exact .rejected _
    split <;> try exact .rejected _
    split <;> try exact .rejected _
    generalize q.params = a at stored ⊢
    cases stored with
    | empty => exact .rejected _
    | both eq => exact .accepted eq

end Quic.OnClientHello.Registered
