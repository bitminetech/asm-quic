import Expected.QuicRandomMemory
import Reference.QuicSendVN

namespace Quic.SendVN
open Quic.Baseline
export Quic.Reseed (View Words collect offset LittleEndian)

structure Pointers where
  header : Address
  event : Address
  node : Address
  scratch : Address

structure Layout where
  dcid : Address
  d : Nat
  scid : Address
  s : Nat
  actions : Address
  extent : Nat
  count : Nat

def layout (rd : Words) (p : Pointers) : Layout :=
  let a := rd (p.scratch+8)
  ⟨rd p.header,(rd (p.header+8)).toNat,rd (p.header+16),(rd (p.header+24)).toNat,
    a,(rd a).toNat,(rd (a+16)).toNat⟩

def inputs (m : View) (rd : Words) (p : Pointers) : Input :=
  let l := layout rd p
  ⟨collect m l.dcid l.d, collect m l.scid l.s, collect m (p.event+16) 40,
    collect m (p.node+224) 32,rd (p.node+256),l.extent,l.count⟩

def Layout.slot (l : Layout) := offset l.actions (24+l.count)

def Outside (p a : Address) (n : Nat) :=
  p.toNat < a.toNat ∨ a.toNat + n ≤ p.toNat

def Effect (m t : View) (rd wr : Words) (p : Pointers) (free : Address → Prop) :=
  let l := layout rd p
  let x := inputs m rd p
  let result := reference x
  wr (p.node+256) = result.counter ∧
  wr (l.actions+16) = BitVec.ofNat 64 result.count ∧
  collect t l.slot result.appended.length = result.appended ∧
  ∀ a, free a →
    (result.appended ≠ [] →
      Outside a (p.node+256) 8 ∧ Outside a (l.actions+16) 8 ∧
      Outside a l.slot result.appended.length) → t a = m a

end Quic.SendVN
