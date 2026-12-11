import Expected.QuicPut24Contract

namespace Quic.StreamAt.Registered

open Quic.Baseline Quic.Put24.Contract

/-- Direct incoming edges and the two instructions that materialize the
    caller's stream pointer in the independently linked development runners. -/
structure Site where
  offset : Nat
  call : List UInt8
  continuation : List UInt8
  stackOffset : Nat

private def le (n value : Nat) : List UInt8 :=
  (List.range n).map fun i => UInt8.ofNat (value >>> (8 * i))

def linkedEntry : Profile → Address
  | .linuxX86 => 0x237e60
  | .windowsX86 => 0x1400138a0
  | .macosX86 => 0x1000095b0
  | .linuxArm => 0x247f80
  | .windowsArm => 0x140011c10
  | .macosArm => 0x100008d20
  | .linuxRV => 0x4e060

def incoming : Profile → List Site
  | .linuxX86 | .windowsX86 | .macosX86 =>
    [⟨0x7caf, le 5 0xffff834ce8, le 9 0x7048d492824448b48, 40⟩,
     ⟨0x8980, le 5 0xffff767be8, le 9 0x7048d492824448b48, 40⟩,
     ⟨0x9488, le 5 0xffff6b73e8, le 9 0x7048d492824448b48, 40⟩,
     ⟨0x9507, le 5 0xffff6af4e8, le 9 0x7048d492824448b48, 40⟩,
     ⟨0x957b, le 5 0xffff6a80e8, le 9 0x7048d492824448b48, 40⟩,
     ⟨0x95c8, le 5 0xffff6a33e8, le 9 0x7048d492824448b48, 40⟩,
     ⟨0xd9b8, le 5 0xffff2643e8, le 9 0x7048d492824448b48, 40⟩,
     ⟨0xddcd, le 5 0xffff222ee8, le 9 0x7048d496824448b48, 104⟩,
     ⟨0xf3c8, le 5 0xffff0c33e8, le 9 0x7048d493824448b48, 56⟩]
  | .linuxArm | .windowsArm | .macosArm =>
    [⟨0x8040, le 4 0x97ffdff0, le 8 0x8b000360f94037e0, 104⟩,
     ⟨0x8dd0, le 4 0x97ffdc8c, le 8 0x8b000360f94037e0, 104⟩,
     ⟨0x98d4, le 4 0x97ffd9cb, le 8 0x8b000360f94037e0, 104⟩,
     ⟨0x9960, le 4 0x97ffd9a8, le 8 0x8b000360f94037e0, 104⟩,
     ⟨0x99e0, le 4 0x97ffd988, le 8 0x8b000360f94037e0, 104⟩,
     ⟨0x9a2c, le 4 0x97ffd975, le 8 0x8b000360f94037e0, 104⟩,
     ⟨0xdff8, le 4 0x97ffc802, le 8 0x8b000360f94037e0, 104⟩,
     ⟨0xe3e8, le 4 0x97ffc706, le 8 0x8b000360f94057e0, 168⟩,
     ⟨0xfbe4, le 4 0x97ffc107, le 8 0x8b000360f9403fe0, 120⟩]
  | .linuxRV =>
    [⟨0x6b0a, le 4 0xcf6f90ef, le 4 0x95667566, 120⟩,
     ⟨0x7704, le 4 0x8fdf80ef, le 4 0x95667566, 120⟩,
     ⟨0x803c, le 4 0xfc5f70ef, le 4 0x95667566, 120⟩,
     ⟨0x80b8, le 4 0xf49f70ef, le 4 0x95667566, 120⟩,
     ⟨0x8128, le 4 0xed9f70ef, le 4 0x95667566, 120⟩,
     ⟨0x8168, le 4 0xe99f70ef, le 4 0x95667566, 120⟩,
     ⟨0xbd42, le 4 0xabef40ef, le 4 0x95667566, 120⟩,
     ⟨0xc0e2, le 4 0xf1ff30ef, le 4 0x9566652e, 200⟩,
     ⟨0xd5a8, le 4 0xa59f20ef, le 4 0x9566652a, 136⟩]

def LinkedCall (p : Profile) (load : Load p) (byte : Address → BitVec 8)
    (executable : Address → Nat → Prop) (output callerStack : Address) : Prop :=
  load.linkedEntry = linkedEntry p ∧
    ∃ site ∈ incoming p, load.linkedCall = linkedEntry p + BitVec.ofNat 64 site.offset ∧
      output = callerStack + BitVec.ofNat 64 site.stackOffset ∧
      let bytes := site.call ++ site.continuation
      (Region.mk load.actualCall bytes.length).Valid ∧
      executable load.actualCall bytes.length ∧
      (Region.mk output 8).Disjoint ⟨load.actualCall, bytes.length⟩ ∧
      ∀ i (h : i < bytes.length),
        byte (load.actualCall + BitVec.ofNat 64 i) = bytes[i].toBitVec

def image : Profile → List UInt8
  | .linuxX86 | .windowsX86 | .macosX86 =>
    [0x48, 0x8b, 0x06, 0x48, 0x8d, 0x0c, 0x80, 0x48, 0x8d, 0x04, 0x48, 0x48, 0xc1, 0xe0, 0x05, 0x48, 0x03, 0x07, 0x48, 0x89, 0x02, 0x31, 0xc0, 0xc3]
  | .linuxArm | .windowsArm | .macosArm =>
    [0x23, 0x00, 0x40, 0xf9, 0x04, 0x00, 0x40, 0xf9, 0x65, 0x08, 0x03, 0x8b, 0x63, 0x04, 0x05, 0x8b, 0x83, 0x14, 0x03, 0x8b, 0x43, 0x00, 0x00, 0xf9, 0x00, 0x00, 0x80, 0xd2, 0xc0, 0x03, 0x5f, 0xd6]
  | .linuxRV =>
    [0x94, 0x61, 0x18, 0x61, 0x93, 0x07, 0x00, 0x16, 0xb3, 0x86, 0xf6, 0x02, 0xba, 0x96, 0x14, 0xe2, 0x01, 0x45, 0x82, 0x80]

end Quic.StreamAt.Registered
