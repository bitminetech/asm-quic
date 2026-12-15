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
     ⟨0x124a2, le 5 0xfffedb59e8, le 5 0x86e9⟩,
     ⟨0x124b6, le 5 0xfffedb45e8, le 7 0x908bb8d48⟩,
     ⟨0x124c5, le 5 0xfffedb36e8, le 7 0x920bb8d48⟩,
     ⟨0x124d4, le 5 0xfffedb27e8, le 7 0x928bb8d48⟩,
     ⟨0x124e3, le 5 0xfffedb18e8, le 7 0x7d8bb8d48⟩,
     ⟨0x124f2, le 5 0xfffedb09e8, le 7 0x568bb8d48⟩,
     ⟨0x12501, le 5 0xfffedafae8, le 8 0x104843f748⟩,
     ⟨0x1252d, le 5 0xfffedacee8, le 4 0x10c48348⟩]
  | .linuxArm | .windowsArm | .macosArm =>
    [⟨0x11724, le 4 0x97ffba37, le 4 0xf9000b9f⟩,
     ⟨0x12160, le 4 0x97ffb7a8, le 4 0x1400001f⟩,
     ⟨0x12170, le 4 0x97ffb7a4, le 4 0x91242260⟩,
     ⟨0x1217c, le 4 0x97ffb7a1, le 4 0x91248260⟩,
     ⟨0x12188, le 4 0x97ffb79e, le 4 0x9124a260⟩,
     ⟨0x12194, le 4 0x97ffb79b, le 4 0x911f6260⟩,
     ⟨0x121a0, le 4 0x97ffb798, le 4 0x9115a260⟩,
     ⟨0x121ac, le 4 0x97ffb795, le 4 0xf9402669⟩,
     ⟨0x121dc, le 4 0x97ffb789, le 4 0xa9425bf5⟩]
  | .linuxRV =>
    [⟨0xecc6, le 4 0xb3af10ef, le 4 0xd3823⟩,
     ⟨0xf590, le 4 0xa71f00ef, le 2 0xa8b5⟩,
     ⟨0xf5a0, le 4 0xa61f00ef, le 4 0x7ff48513⟩,
     ⟨0xf5ae, le 4 0xa53f00ef, le 4 0x7ff48513⟩,
     ⟨0xf5bc, le 4 0xa45f00ef, le 4 0x7ff48513⟩,
     ⟨0xf5ca, le 4 0xa37f00ef, le 4 0x7d848513⟩,
     ⟨0xf5d4, le 4 0xa2df00ef, le 4 0x56848513⟩,
     ⟨0xf5de, le 4 0xa23f00ef, le 4 0x484b283⟩,
     ⟨0xf60c, le 4 0x9f5f00ef, le 2 0x6082⟩]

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
