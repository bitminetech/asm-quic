import Expected.QuicPut24Contract

namespace Quic.ConnIndex.Registered

open Quic.Baseline Quic.Put24.Contract

inductive Caller where | connection | stream
  deriving DecidableEq

structure Site where
  caller : Caller
  offset : Nat
  call : List UInt8
  continuation : List UInt8

private def le (n value : Nat) : List UInt8 :=
  (List.range n).map fun i => UInt8.ofNat (value >>> (8 * i))

def linkedEntry : Profile → Address
  | .linuxX86 => 0x239e80
  | .windowsX86 => 0x140014550
  | .macosX86 => 0x100009d00
  | .linuxArm => 0x248550
  | .windowsArm => 0x140012a50
  | .macosArm => 0x100009470
  | .linuxRV => 0x4c4e0

def incoming : Profile → List Site
  | .linuxX86 | .windowsX86 | .macosX86 =>
    [⟨.connection, 37713, le 5 0xffff6caae8, le 9 0x604389662824448b48⟩,
     ⟨.stream, 45340, le 5 0xffff4edfe8, le 9 0x084589492824448b48⟩]
  | .linuxArm | .windowsArm | .macosArm =>
    [⟨.connection, 36980, le 4 0x97ffdbe3, le 8 0x7900c260f94037e0⟩,
     ⟨.stream, 44640, le 4 0x97ffd468, le 8 0xf90006c0f94037e0⟩]
  | .linuxRV =>
    [⟨.connection, 30896, le 4 0xf50f80ef, le 6 0x06a490237566⟩,
     ⟨.stream, 37556, le 4 0xd4df60ef, le 6 0x00aa34237566⟩]

/-- The linked setup starts with the state-relative slot calculation and
    passes the metadata address and two distinct caller-frame cells. -/
def setup : Profile → List UInt8
  | .linuxX86 | .windowsX86 | .macosX86 =>
    [0x48,0x89,0xd8,0x4c,0x29,0xf8,0x48,0x89,0x44,0x24,0x20,0x49,0x8d,
     0xbf,0x90,0x03,0x00,0x00,0x48,0x8d,0x74,0x24,0x20,0x48,0x8d,0x54,0x24,0x28]
  | .linuxArm | .windowsArm | .macosArm =>
    [0xcb1b0269, 0xf90033e9, 0x910e4360, 0x910183e1, 0x9101a3e2].flatMap (le 4)
  | .linuxRV => [0xb3,0x82,0x94,0x41,0x96,0xf8,0x13,0x85,0x0c,0x39,0x8c,0x18,0xb0,0x18]

def stackInputs : Profile → Nat × Nat
  | .linuxX86 | .windowsX86 | .macosX86 => (32, 40)
  | .linuxArm | .windowsArm | .macosArm => (96, 104)
  | .linuxRV => (112, 120)

def LinkedCall (p : Profile) (load : Load p) (byte : Address → BitVec 8)
    (executable : Address → Nat → Prop) (slot output callerStack : Address) : Prop :=
  load.linkedEntry = linkedEntry p ∧
    ∃ site ∈ incoming p, load.linkedCall = linkedEntry p + BitVec.ofNat 64 site.offset ∧
      slot = callerStack + BitVec.ofNat 64 (stackInputs p).1 ∧
      output = callerStack + BitVec.ofNat 64 (stackInputs p).2 ∧
      let bytes := setup p ++ site.call ++ site.continuation
      let base := load.actualCall - BitVec.ofNat 64 (setup p).length
      (Region.mk base bytes.length).Valid ∧ executable base bytes.length ∧
      (Region.mk output 8).Disjoint ⟨base, bytes.length⟩ ∧
      ∀ i (h : i < bytes.length),
        byte (base + BitVec.ofNat 64 i) = bytes[i].toBitVec

def image : Profile → List UInt8
  | .linuxX86 | .windowsX86 | .macosX86 =>
    [0x48,0x8b,0x06,0x48,0x2b,0x07,0x48,0x69,0xc0,0x1b,0xa0,0x01,0x00,
     0x48,0xc1,0xe8,0x1c,0x48,0x89,0x02,0x31,0xc0,0xc3]
  | .linuxArm | .windowsArm | .macosArm =>
    [0xf9400023, 0xf9400004, 0xcb040063, 0xd2940365, 0xf2a00025,
     0x9b057c63, 0xd35cfc63, 0xf9000043, 0xd2800000, 0xd65f03c0].flatMap (le 4)
  | .linuxRV =>
    [0x94,0x61,0x18,0x61,0x99,0x8e,0xe9,0x67,0xed,0x07,0xb3,0x86,0xf6,0x02,
     0xf1,0x82,0x14,0xe2,0x01,0x45,0x82,0x80]

def fetchPadding : Profile → List UInt8
  | .linuxRV => [0x13, 0x00]
  | _ => []

end Quic.ConnIndex.Registered
