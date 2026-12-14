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
  | .linuxX86 => 0x238740
  | .windowsX86 => 0x140014590
  | .macosX86 => 0x10000a0c0
  | .linuxArm => 0x248940
  | .windowsArm => 0x140012aa0
  | .macosArm => 0x1000097f0
  | .linuxRV => 0x4e980

def incoming : Profile → List Site
  | .linuxX86 | .windowsX86 | .macosX86 =>
    [⟨0x9567, le 5 0xffff6a94e8, le 9 0x7048d492824448b48, 40⟩,
     ⟨0xb26c, le 5 0xffff4d8fe8, le 9 0x7048d492824448b48, 40⟩,
     ⟨0x1084b, le 5 0xfffef7b0e8, le 9 0x7048d496824448b48, 104⟩,
     ⟨0x120c5, le 5 0xfffedf36e8, le 9 0x7048d493824448b48, 56⟩]
  | .linuxArm | .windowsArm | .macosArm =>
    [⟨0x9240, le 4 0x97ffdb70, le 8 0x8b000360f94037e0, 104⟩,
     ⟨0xaf94, le 4 0x97ffd41b, le 8 0x8b000360f94037e0, 104⟩,
     ⟨0x103dc, le 4 0x97ffbf09, le 8 0x8b000360f94057e0, 168⟩,
     ⟨0x11d7c, le 4 0x97ffb8a1, le 8 0x8b000360f9403fe0, 120⟩]
  | .linuxRV =>
    [⟨0x7a22, le 4 0xddef80ef, le 4 0x95667566, 120⟩,
     ⟨0x93c2, le 4 0xc3ff60ef, le 4 0x95667566, 120⟩,
     ⟨0xdb9e, le 4 0xc62f20ef, le 4 0x9566652e, 200⟩,
     ⟨0xf1d2, le 4 0xe2ff00ef, le 4 0x9566652a, 136⟩]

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
