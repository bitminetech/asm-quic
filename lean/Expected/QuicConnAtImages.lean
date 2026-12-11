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
  | .linuxX86 => 0x237e40
  | .windowsX86 => 0x140013880
  | .macosX86 => 0x100009590
  | .linuxArm => 0x247f60
  | .windowsArm => 0x140011bf0
  | .macosArm => 0x100008d00
  | .linuxRV => 0x4e040

def incoming : Profile → List Site
  | .linuxX86 | .windowsX86 | .macosX86 =>
    [⟨0x7f19, le 5 0xffff80e2e8, le 9 0x7048d492824448b48, 40⟩,
     ⟨0x7fa9, le 5 0xffff8052e8, le 9 0x7048d492824448b48, 40⟩,
     ⟨0x961b, le 5 0xffff69e0e8, le 9 0x7048d492824448b48, 40⟩,
     ⟨0xf272, le 5 0xffff0d89e8, le 9 0x7048d492824448b48, 40⟩]
  | .linuxArm | .windowsArm | .macosArm =>
    [⟨0x837c, le 4 0x97ffdf21, le 8 0x8b000360f94037e0, 104⟩,
     ⟨0x8420, le 4 0x97ffdef8, le 8 0x8b000360f94037e0, 104⟩,
     ⟨0x9b14, le 4 0x97ffd93b, le 8 0x8b000360f94037e0, 104⟩,
     ⟨0xfa40, le 4 0x97ffc170, le 8 0x8b000360f94037e0, 104⟩]
  | .linuxRV =>
    [⟨0x6db6, le 4 0xa4af90ef, le 4 0x95667566, 120⟩,
     ⟨0x6e4a, le 4 0x9b6f90ef, le 4 0x95667566, 120⟩,
     ⟨0x81fc, le 4 0xe05f70ef, le 4 0x95667566, 120⟩,
     ⟨0xd3f2, le 4 0xc0ff20ef, le 4 0x95667566, 120⟩]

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
