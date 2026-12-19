import Proofs.QuicTPReadMark
import Proofs.QuicTPReadExtensionFailure

namespace Quic.TPRead.Registered
open EthLib.Networking.Quic (Varint)

inductive Selector where
  | original | token | migration | preferred | initial | retry
  deriving DecidableEq

namespace Selector

def key : Selector → Nat
  | .original => 0
  | .token => 2
  | .migration => 12
  | .preferred => 13
  | .initial => 15
  | .retry => 16

theorem small (j : Selector) : j.key ≤ 16 := by cases j <;> decide

theorem compare (id : Varint) (j : Selector) :
    (BitVec.ofNat 64 id.val = BitVec.ofNat 64 j.key) ↔ id.val = j.key := by
  rw [← BitVec.toNat_inj,number_nat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := j.small;omega)]

end Selector

theorem marked_accept {c : Context} {q : Pending} {key : Nat} {v : Wire}
    (fresh : key ∉ q.seen) :
    let updated := {q with seen := key :: q.seen}
    (key = 12 → accept c q key v = if v = [] then some updated else none) ∧
    (key = 13 → accept c q key v = if c.server then none else some updated) := by
  constructor
  · intro eq
    subst key
    cases v <;> simp [accept,fresh,guard]
  · intro eq
    subst key
    cases server : c.server <;> simp [accept,fresh,guard,server]

end Quic.TPRead.Registered
