import Reference.QuicShellSockaddr

namespace Quic.ShellSockaddr

abbrev Address := BitVec 64

def Span (ptr : Address) (bytes : Nat) : Prop :=
  ptr.toNat % 8 = 0 ∧ ptr.toNat + bytes ≤ 2 ^ 64

def Within (ptr : Address) (bytes : Nat) (address : Address) : Prop :=
  ∃ i < bytes, address = ptr + BitVec.ofNat 64 i

def Apart (p : Address) (n : Nat) (q : Address) (m : Nat) : Prop :=
  ∀ address, Within p n address → ¬ Within q m address

structure Buffers where
  input : Address
  output : Address
  length : Address

structure EntryBuffers (b : Buffers) (code : Address) (codeBytes : Nat) : Prop where
  inputExtent : Span b.input 32
  outputExtent : Span b.output 32
  lengthExtent : Span b.length 8
  outputInput : Apart b.output 32 b.input 32
  lengthInput : Apart b.length 8 b.input 32
  outputLength : Apart b.output 32 b.length 8
  outputCode : Apart b.output 32 code codeBytes
  lengthCode : Apart b.length 8 code codeBytes

def ipAt (read : Address → BitVec 8) (p : Address) : Vector UInt8 16 :=
  Vector.ofFn fun i => UInt8.ofBitVec (read (p + 16 + BitVec.ofNat 64 i.val))

def portAt (read : Address → BitVec 8) (p : Address) : BitVec 16 :=
  read (p + 9) ++ read (p + 8)

def expectedBytes (os : OS) (family : Family) (b : Buffers)
    (read : Address → BitVec 8) : List UInt8 :=
  nativeAddress os family (portAt read b.input) (ipAt read b.input)

def ByteResult (os : OS) (family : Family) (b : Buffers)
    (before after : Address → BitVec 8) : Prop :=
  (∀ i : Fin 32, after (b.output + BitVec.ofNat 64 i.val) =
      ((expectedBytes os family b before)[i.val]?.getD 0).toBitVec) ∧
  (∀ i : Fin 8, after (b.length + BitVec.ofNat 64 i.val) = (lengthOutput family)[i].toBitVec) ∧
  (∀ p, ¬ Within b.output 32 p → ¬ Within b.length 8 p → after p = before p)

abbrev TraceEvent := Address × Option (Address × Nat) × Option (Address × Nat)

end Quic.ShellSockaddr
