import Proofs.QuicSendVNX86Back
import Proofs.QuicSendVNFill
namespace Quic.SendVN.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.SendVN.Registered

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}


def nonce (s : Cpu) := nonceByte s.mem.read (s.mem.readSize .q) (pointers s)
abbrev Payload (s : Cpu) (m : Mem) := Filled (data s) (pointers s) s.mem.read m.read

theorem Ready.emit (h : Ready s m (changed s)) (e : Entry os base s) {out : Mem}
    {xs ys : List UInt8} (part : Payload s m i xs)
    (hi : i+j ≤ packetSize (data s).d (data s).s)
    (same : ∀ a, (∀ n < j, a ≠ offset (data s).slot (64+i) + BitVec.ofNat 64 n) →
      out.read a = m.read a)
    (bytes : collect out.read (offset (data s).slot (64+i)) j = ys) :
    Ready s out (changed s) ∧ Payload s out (i+j) (xs ++ ys) := by
  have len : 64 + packetSize (data s).d (data s).s ≤ (data s).size := h.slot.length
  have frame : Changed (stackFree s) (offset (data s).slot (64+i)) j m.read out.read := by
    intro a _ ha
    apply same
    intro n hn eq
    have eq' := congrArg BitVec.toNat eq
    change a.toNat = (offset (offset (data s).slot (64+i)) n).toNat at eq'
    rw [plus,h.slot.atNat (by omega)] at eq'
    unfold Outside at ha
    rw [h.slot.atNat (by omega)] at ha
    omega
  refine ⟨⟨?_,h.slot,h.reserved.update h.slot (by omega) (by unfold Layout.bodyEnd;omega) frame⟩,
    part.append h.slot hi frame bytes⟩
  intro a ha
  refine (same a ?_).trans (h.stable _ ha)
  intro n hn
  rw [show offset (data s).slot (64+i) + BitVec.ofNat 64 n =
    offset (data s).slot (64+i+n) from plus _ _ _]
  exact h.slot.apart (by omega) (h.outside e ha)

theorem Ready.emitByte (h : Ready s m (changed s)) (e : Entry os base s)
    {xs : List UInt8} (part : Payload s m i xs)
    (hi : i+1 ≤ packetSize (data s).d (data s).s) (v : Val) :
    let out := m.writeSize .b (offset (data s).slot (64+i)) v
    Ready s out (changed s) ∧ Payload s out (i+1) (xs ++ [UInt8.ofBitVec (v.setWidth 8)]) := by
  apply h.emit e part hi
  · intro a ha;exact writeN_outside _ _ _ _ _ ha
  · rw [first _ _ 0]
    have byte := read_written_byte m (offset (data s).slot (64+i)) v 1 0 (by decide) (by decide)
    simp only [BitVec.add_zero,Nat.mul_zero,BitVec.ushiftRight_zero] at byte
    exact congrArg (fun b => [UInt8.ofBitVec b]) byte

theorem four (m : Mem) (a : Val) (b : BitVec 8) (hb : b = 0 ∨ b = 1) :
    collect (m.writeSize .d a ((b.setWidth 64) <<< 24)).read a 4 =
    [0,0,0,UInt8.ofBitVec b] := by
  have byte (i : Nat) (hi : i < 4) :=
    read_written_byte m a ((b.setWidth 64) <<< 24) 4 i hi (by decide)
  let w := m.writeN a ((b.setWidth 64) <<< 24) 4
  change [UInt8.ofBitVec (w.read (a+BitVec.ofNat 64 0)),UInt8.ofBitVec (w.read (a+BitVec.ofNat 64 1)),
    UInt8.ofBitVec (w.read (a+BitVec.ofNat 64 2)),UInt8.ofBitVec (w.read (a+BitVec.ofNat 64 3))] = _
  unfold w
  rw [byte 0 (by decide),byte 1 (by decide),byte 2 (by decide),byte 3 (by decide)]
  rcases hb with rfl|rfl <;> rfl

theorem Ready.emitFour (h : Ready s m (changed s)) (e : Entry os base s)
    {xs : List UInt8} (part : Payload s m i xs)
    (hi : i+4 ≤ packetSize (data s).d (data s).s) (b : BitVec 8) (hb : b = 0 ∨ b = 1) :
    let out := m.writeSize .d (offset (data s).slot (64+i)) ((b.setWidth 64) <<< 24)
    Ready s out (changed s) ∧ Payload s out (i+4) (xs ++ [0,0,0,UInt8.ofBitVec b]) := by
  apply h.emit e part hi _ (four _ _ _ hb)
  intro a ha
  exact writeN_outside _ _ _ _ _ ha

end Quic.SendVN.X86_64
