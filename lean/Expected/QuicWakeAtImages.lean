import Expected.QuicPut24Contract

namespace Quic.WakeAt.Registered

open Quic.Baseline Quic.Put24.Contract

/-- Offsets and directly linked instructions from the sealed development runners. -/
structure Site where
  offset : Nat
  call : List UInt8
  continuation : List UInt8

private def le (n value : Nat) : List UInt8 :=
  (List.range n).map fun i => UInt8.ofNat (value >>> (8 * i))

def linkedEntry : Profile → Address
  | .linuxArm => 0x247da0
  | .linuxRV => 0x4dee0
  | .linuxX86 => 0x237d10
  | .macosArm => 0x100008ac0
  | .macosX86 => 0x1000093e0
  | .windowsArm => 0x1400119b0
  | .windowsX86 => 0x1400136d0

def incoming : Profile → List Site
  | .linuxX86 | .windowsX86 | .macosX86 =>
    [⟨0xd346, le 5 0xffff2cb5e8, le 8 0x1046c749⟩,
     ⟨0xd976, le 5 0xffff2685e8, le 5 0x8de9⟩,
     ⟨0xd98b, le 5 0xffff2670e8, le 7 0x908bb8d48⟩,
     ⟨0xd99b, le 5 0xffff2660e8, le 7 0x920bb8d48⟩,
     ⟨0xd9ab, le 5 0xffff2650e8, le 7 0x928bb8d48⟩,
     ⟨0xd9bb, le 5 0xffff2640e8, le 7 0x7d8bb8d48⟩,
     ⟨0xd9cb, le 5 0xffff2630e8, le 7 0x568bb8d48⟩,
     ⟨0xd9db, le 5 0xffff2620e8, le 8 0x104843f748⟩,
     ⟨0xda08, le 5 0xffff25f3e8, le 4 0x8c48348⟩]
  | .linuxArm | .windowsArm | .macosArm =>
    [⟨0xd074, le 4 0x97ffcbe3, le 4 0xf9000b9f⟩,
     ⟨0xd7f0, le 4 0x97ffca04, le 4 0x1400001f⟩,
     ⟨0xd800, le 4 0x97ffca00, le 4 0x91242260⟩,
     ⟨0xd80c, le 4 0x97ffc9fd, le 4 0x91248260⟩,
     ⟨0xd818, le 4 0x97ffc9fa, le 4 0x9124a260⟩,
     ⟨0xd824, le 4 0x97ffc9f7, le 4 0x911f6260⟩,
     ⟨0xd830, le 4 0x97ffc9f4, le 4 0x9115a260⟩,
     ⟨0xd83c, le 4 0x97ffc9f1, le 4 0xf9402669⟩,
     ⟨0xd86c, le 4 0x97ffc9e5, le 4 0xa94573fb⟩]
  | .linuxRV =>
    [⟨0xacd6, le 4 0xb2af50ef, le 4 0xd3823⟩,
     ⟨0xb38e, le 4 0xc73f40ef, le 2 0xa069⟩,
     ⟨0xb3a0, le 4 0xc61f40ef, le 4 0x7ff48513⟩,
     ⟨0xb3b0, le 4 0xc51f40ef, le 4 0x7ff48513⟩,
     ⟨0xb3c0, le 4 0xc41f40ef, le 4 0x7ff48513⟩,
     ⟨0xb3d0, le 4 0xc31f40ef, le 4 0x7d848513⟩,
     ⟨0xb3dc, le 4 0xc25f40ef, le 4 0x56848513⟩,
     ⟨0xb3e8, le 4 0xc19f40ef, le 4 0x484b283⟩,
     ⟨0xb418, le 4 0xbe9f40ef, le 2 0x6082⟩]

def LinkedCall (p : Profile) (load : Load p) (byte : Address → BitVec 8)
    (executable : Address → Nat → Prop) (output : Address) : Prop :=
  load.linkedEntry = linkedEntry p ∧
    ∃ site ∈ incoming p, load.linkedCall = linkedEntry p + BitVec.ofNat 64 site.offset ∧
      let bytes := site.call ++ site.continuation
      (Region.mk load.actualCall bytes.length).Valid ∧
      executable load.actualCall bytes.length ∧
      (Region.mk output 8).Disjoint ⟨load.actualCall, bytes.length⟩ ∧
      ∀ i (h : i < bytes.length),
        byte (load.actualCall + BitVec.ofNat 64 i) = bytes[i].toBitVec

def image : Profile → List UInt8
  | .linuxX86 | .windowsX86 | .macosX86 =>
    [0x48, 0x8b, 0x17, 0x48, 0x3b, 0x16, 0x73, 0x03, 0x48, 0x89, 0x16, 0x31, 0xc0, 0xc3]
  | .linuxArm | .windowsArm | .macosArm =>
    [0x09, 0x00, 0x40, 0xf9, 0x2a, 0x00, 0x40, 0xf9, 0x3f, 0x01, 0x0a, 0xeb, 0x42, 0x00, 0x00, 0x54, 0x29, 0x00, 0x00, 0xf9, 0x00, 0x00, 0x80, 0xd2, 0xc0, 0x03, 0x5f, 0xd6]
  | .linuxRV =>
    [0x10, 0x61, 0x94, 0x61, 0x63, 0x73, 0xd6, 0x00, 0x90, 0xe1, 0x01, 0x45, 0x82, 0x80]

/-- The aligned four-byte fetch of RV64 RET also reads a trailing C.NOP. -/
def rvFetchImage : List UInt8 := image .linuxRV ++ [1, 0]

end Quic.WakeAt.Registered
