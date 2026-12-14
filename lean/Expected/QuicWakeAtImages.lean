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
  | .linuxArm => 0x2486d0
  | .linuxRV => 0x4e6f0
  | .linuxX86 => 0x2384d0
  | .macosArm => 0x100009580
  | .macosX86 => 0x100009e50
  | .windowsArm => 0x140012830
  | .windowsX86 => 0x140014320

def incoming : Profile → List Site
  | .linuxX86 | .windowsX86 | .macosX86 =>
    [⟨0x11bb6, le 5 0xfffee445e8, le 8 0x1046c749⟩,
     ⟨0x12496, le 5 0xfffedb65e8, le 5 0x8de9⟩,
     ⟨0x124ab, le 5 0xfffedb50e8, le 7 0x908bb8d48⟩,
     ⟨0x124bb, le 5 0xfffedb40e8, le 7 0x920bb8d48⟩,
     ⟨0x124cb, le 5 0xfffedb30e8, le 7 0x928bb8d48⟩,
     ⟨0x124db, le 5 0xfffedb20e8, le 7 0x7d8bb8d48⟩,
     ⟨0x124eb, le 5 0xfffedb10e8, le 7 0x568bb8d48⟩,
     ⟨0x124fb, le 5 0xfffedb00e8, le 8 0x104843f748⟩,
     ⟨0x12528, le 5 0xfffedad3e8, le 4 0x8c48348⟩]
  | .linuxArm | .windowsArm | .macosArm =>
    [⟨0x11724, le 4 0x97ffba37, le 4 0xf9000b9f⟩,
     ⟨0x12160, le 4 0x97ffb7a8, le 4 0x1400001f⟩,
     ⟨0x12170, le 4 0x97ffb7a4, le 4 0x91242260⟩,
     ⟨0x1217c, le 4 0x97ffb7a1, le 4 0x91248260⟩,
     ⟨0x12188, le 4 0x97ffb79e, le 4 0x9124a260⟩,
     ⟨0x12194, le 4 0x97ffb79b, le 4 0x911f6260⟩,
     ⟨0x121a0, le 4 0x97ffb798, le 4 0x9115a260⟩,
     ⟨0x121ac, le 4 0x97ffb795, le 4 0xf9402669⟩,
     ⟨0x121dc, le 4 0x97ffb789, le 4 0xa94573fb⟩]
  | .linuxRV =>
    [⟨0xecc6, le 4 0xb3af10ef, le 4 0xd3823⟩,
     ⟨0xf59e, le 4 0xa63f00ef, le 2 0xa069⟩,
     ⟨0xf5b0, le 4 0xa51f00ef, le 4 0x7ff48513⟩,
     ⟨0xf5c0, le 4 0xa41f00ef, le 4 0x7ff48513⟩,
     ⟨0xf5d0, le 4 0xa31f00ef, le 4 0x7ff48513⟩,
     ⟨0xf5e0, le 4 0xa21f00ef, le 4 0x7d848513⟩,
     ⟨0xf5ec, le 4 0xa15f00ef, le 4 0x56848513⟩,
     ⟨0xf5f8, le 4 0xa09f00ef, le 4 0x484b283⟩,
     ⟨0xf628, le 4 0x9d9f00ef, le 2 0x6082⟩]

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
