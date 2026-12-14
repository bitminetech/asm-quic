import Expected.QuicPut24Contract

namespace Quic.ConnAt.Registered

open Quic.Baseline Quic.Put24.Contract

/-- Direct incoming edges and the two instructions that materialize the
    caller's connection pointer in the independently linked development runners. -/
structure Site where
  offset : Nat
  call : List UInt8
  continuation : List UInt8
  stackOffset : Nat

private def le (n value : Nat) : List UInt8 :=
  (List.range n).map fun i => UInt8.ofNat (value >>> (8 * i))

def linkedEntry : Profile → Address
  | .linuxX86 => 0x238720
  | .windowsX86 => 0x140014570
  | .macosX86 => 0x10000a0a0
  | .linuxArm => 0x248920
  | .windowsArm => 0x140012a80
  | .macosArm => 0x1000097d0
  | .linuxRV => 0x4e960

def incoming : Profile → List Site
  | .linuxX86 | .windowsX86 | .macosX86 =>
    [⟨0xb1cb, le 5 0xffff4e30e8, le 9 0x7048d492824448b48, 40⟩,
     ⟨0x11d02, le 5 0xfffee2f9e8, le 9 0x7048d492824448b48, 40⟩]
  | .linuxArm | .windowsArm | .macosArm =>
    [⟨0xaf04, le 4 0x97ffd43f, le 8 0x8b000360f94037e0, 104⟩,
     ⟨0x11910, le 4 0x97ffb9bc, le 8 0x8b000360f94037e0, 104⟩]
  | .linuxRV =>
    [⟨0x935c, le 4 0xca5f60ef, le 4 0x95667566, 120⟩,
     ⟨0xedf2, le 4 0xa0ef10ef, le 4 0x95667566, 120⟩]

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
    [0x48, 0x8b, 0x06, 0x48, 0x69, 0xc0, 0xd8, 0x09, 0x00, 0x00,
     0x48, 0x03, 0x07, 0x48, 0x89, 0x02, 0x31, 0xc0, 0xc3]
  | .linuxArm | .windowsArm | .macosArm =>
    ([(0xf9400023 : Nat), 0xf9400004, 0xd2813b05, 0x9b057c63, 0x8b040063,
      0xf9000043, 0xd2800000, 0xd65f03c0]).flatMap (le 4)
  | .linuxRV =>
    [0x94, 0x61, 0x18, 0x61, 0x93, 0x07, 0xb0, 0x13, 0xb3, 0x86, 0xf6, 0x02,
     0x8e, 0x06, 0xba, 0x96, 0x14, 0xe2, 0x01, 0x45, 0x82, 0x80]

/-- The RV64 aligned fetch of the compressed return reads two bytes past
    the symbol. They are the low halfword of the linked alignment NOP. -/
def fetchPadding : Profile → List UInt8
  | .linuxRV => [0x13, 0x00]
  | _ => []

end Quic.ConnAt.Registered
