import Requirements.QuicShellSockaddr

namespace Quic.ShellAddress

open Quic.ShellSockaddr hiding Buffers EntryBuffers ByteResult

/-- Decode the network-order port from the native structure. The family and
native layout share the same pinned platform sources as the encoder. -/
def port (high low : BitVec 8) : Nat :=
  EthLib.Base.ByteOrder.ofBE [UInt8.ofBitVec high, UInt8.ofBitVec low]

def familyOffset : OS → Nat
  | .macos => 1
  | _ => 0

def familyWidth : OS → Nat
  | .macos => 1
  | _ => 2

def ipOffset : Family → Nat
  | .ipv4 => 4
  | .ipv6 => 8

def ipSize : Family → Nat
  | .ipv4 => 4
  | .ipv6 => 16

structure Buffers where
  input : Address
  output : Address

abbrev Bytes := Address → BitVec 8

def expectedByte (family : Family) (b : Buffers) (read : Bytes) (i : Nat) : BitVec 8 :=
  if i < 8 then (BitVec.ofNat 64 family.portableCode).extractLsb' (8*i) 8
  else if i < 16 then
    (BitVec.ofNat 64 (port (read (b.input + 2)) (read (b.input + 3)))).extractLsb' (8*(i-8)) 8
  else if i < 16 + ipSize family then read (b.input + BitVec.ofNat 64 (ipOffset family + (i-16)))
  else 0

structure EntryBuffers (family : Family) (b : Buffers) (code : Address) (codeBytes : Nat) : Prop where
  inputExtent : Span b.input (nativeLength family)
  outputExtent : Span b.output 32
  outputInput : Apart b.output 32 b.input (nativeLength family)
  outputCode : Apart b.output 32 code codeBytes

def ByteResult (family : Family) (b : Buffers) (before after : Bytes) : Prop :=
  (∀ i : Fin 32, after (b.output + BitVec.ofNat 64 i.val) = expectedByte family b before i.val) ∧
  (∀ p, ¬ Within b.output 32 p → after p = before p)

end Quic.ShellAddress
