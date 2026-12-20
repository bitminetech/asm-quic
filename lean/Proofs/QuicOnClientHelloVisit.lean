import Proofs.QuicOnClientHelloMatchCharge
import Proofs.QuicOnClientHelloRemember
import Proofs.QuicOnClientHelloBounds

namespace Quic.OnClientHello.Registered

open Quic.Baseline
open Quic.TPRead (Wire Context)

abbrev MatcherLogs (α : Type) := Sum (List AlpnLibp2p.Access) (Sum (List SigalgsOk.Access) α)

theorem publicFields {c d : Context} {p q : Offers} (same : PublicOffers c d p q) :
    p.params.isSome = q.params.isSome ∧ p.share = q.share := by
  cases same with
  | agree stored =>
    refine ⟨?_,rfl⟩
    change p.params.isSome = _
    generalize p.params = a at stored ⊢
    cases stored <;> rfl

theorem firstOffer {q : Offers} (fresh : q.params = none) (off : Nat) (v : Wire) :
    offer q 57 off v = some (remember q v) := by
  simp [offer,guard,fresh,remember]

theorem repeatOffer {q : Offers} (seen : q.params.isSome = true) (off : Nat) (v : Wire) :
    offer q 57 off v = none := by
  obtain ⟨w,h⟩ := Option.isSome_iff_exists.mp seen
  simp [offer,guard,h]

theorem skipOffer {tag : Nat} (skip : tag ∉ [43,10,51,13,16,57]) (q : Offers) (off : Nat) (v : Wire) :
    offer q tag off v = some q := by
  unfold offer
  split <;> simp_all

theorem plusHeader {b : Buffers} {cur : Address} {off : Nat}
    (pos : cur = b.start + BitVec.ofNat 64 off) :
    cur+4 = b.start + BitVec.ofNat 64 (off+4) := by
  rw [pos,BitVec.ofNat_add,BitVec.add_assoc];rfl

theorem plusPayload {b : Buffers} {cur : Address} {off : Nat}
    (pos : cur = b.start + BitVec.ofNat 64 off) (payload : Wire) :
    endOf (cur+4) payload = b.start + BitVec.ofNat 64 (off+4+payload.length) := by
  rw [endOf,plusHeader pos,BitVec.ofNat_add (off+4) payload.length,BitVec.add_assoc]

end Quic.OnClientHello.Registered
