import Expected.QuicSetLossTimerARM64Artifact
import Expected.QuicSetLossTimerX86_64Artifact
import Expected.QuicSetLossTimerRISCV64Artifact

namespace Quic.SetLossTimer.Relinked

open Quic.PTOPeriod (Word)
open Quic.PTOPeriod.Linked (Profile callLength)
open Quic.SetLossTimer.Linked (Site Callee callOffset)

def entry : Profile → Word
  | .linuxX86 => 0x241030
  | .linuxArm => 0x251560
  | .linuxRV => 0x55e70
  | .windowsX86 => 0x14001ca70
  | .windowsArm => 0x14001b230
  | .macosX86 => 0x100012780
  | .macosArm => 0x100012340

def incoming : Profile → List Site
  | .linuxX86 | .macosX86 | .windowsX86 => [
      ⟨"quic_discard_space", (-3643), [0xe8, 0x36, 0x0e, 0x00, 0x00], [0x48, 0x83, 0xc4, 0x38], none⟩,
      ⟨"quic_record_sent", (-2478), [0xe8, 0xa9, 0x09, 0x00, 0x00], [0x48, 0x83, 0xc4, 0x58], none⟩,
      ⟨"quic_on_ack", (-830), [0xe8, 0x39, 0x03, 0x00, 0x00], [0x48, 0x83, 0xc4, 0x68], none⟩,
      ⟨"quic_on_loss_timer", 496, [0xe8, 0x0b, 0xfe, 0xff, 0xff], [0xe9, 0x44, 0x01, 0x00, 0x00], none⟩,
      ⟨"quic_on_loss_timer", 825, [0xe8, 0xc2, 0xfc, 0xff, 0xff], [0x48, 0x83, 0xc4, 0x48], none⟩,
      ⟨"quic_on_retry", 9018, [0xe8, 0xc1, 0xdc, 0xff, 0xff], [0x48, 0x81, 0xc4, 0xb8, 0x00, 0x00, 0x00], none⟩
    ]
  | .linuxArm | .macosArm | .windowsArm => [
      ⟨"quic_discard_space", (-3700), [0x9d, 0x03, 0x00, 0x94], [0xfb, 0x73, 0x45, 0xa9], none⟩,
      ⟨"quic_record_sent", (-2448), [0x64, 0x02, 0x00, 0x94], [0xfb, 0x73, 0x45, 0xa9], none⟩,
      ⟨"quic_on_ack", (-804), [0xc9, 0x00, 0x00, 0x94], [0xff, 0x83, 0x00, 0x91], none⟩,
      ⟨"quic_on_loss_timer", 524, [0x7d, 0xff, 0xff, 0x97], [0x52, 0x00, 0x00, 0x14], none⟩,
      ⟨"quic_on_loss_timer", 852, [0x2b, 0xff, 0xff, 0x97], [0xfb, 0x73, 0x45, 0xa9], none⟩,
      ⟨"quic_on_retry", 9576, [0xa6, 0xf6, 0xff, 0x97], [0xff, 0xc3, 0x01, 0x91], none⟩
    ]
  | .linuxRV => [
      ⟨"quic_discard_space", (-3256), [0xef, 0x00, 0x90, 0x4b], [0x82, 0x60], none⟩,
      ⟨"quic_record_sent", (-2190), [0xef, 0x00, 0xf0, 0x08], [0x82, 0x60], none⟩,
      ⟨"quic_on_ack", (-726), [0xef, 0x00, 0x60, 0x2d], [0x82, 0x60], none⟩,
      ⟨"quic_on_loss_timer", 378, [0xef, 0xf0, 0x7f, 0xe8], [0xf5, 0xa0], none⟩,
      ⟨"quic_on_loss_timer", 614, [0xef, 0xf0, 0xbf, 0xd9], [0x82, 0x60], none⟩,
      ⟨"quic_on_retry", 8326, [0xef, 0xd0, 0xbf, 0xf7], [0x82, 0x60], none⟩
    ]

def nested : Profile → List Site
  | .linuxX86 | .macosX86 | .windowsX86 => [
      ⟨"quic_space", 43, [0xe8, 0x70, 0xed, 0xff, 0xff], [0x48, 0x8b, 0x44, 0x24, 0x08], (some .space)⟩,
      ⟨"quic_space", 117, [0xe8, 0x26, 0xed, 0xff, 0xff], [0x48, 0x8b, 0x44, 0x24, 0x08], (some .space)⟩,
      ⟨"quic_pto_period", 179, [0xe8, 0x68, 0xee, 0xff, 0xff], [0x48, 0x85, 0xc0], (some .pto)⟩,
      ⟨"quic_pto_period", 287, [0xe8, 0xfc, 0xed, 0xff, 0xff], [0x48, 0x85, 0xc0], (some .pto)⟩
    ]
  | .linuxArm | .macosArm | .windowsArm => [
      ⟨"quic_space", 48, [0x44, 0xfb, 0xff, 0x97], [0xe0, 0x1f, 0x40, 0xf9], (some .space)⟩,
      ⟨"quic_space", 124, [0x31, 0xfb, 0xff, 0x97], [0xe0, 0x1f, 0x40, 0xf9], (some .space)⟩,
      ⟨"quic_pto_period", 188, [0x8d, 0xfb, 0xff, 0x97], [0x60, 0x00, 0x00, 0xb5], (some .pto)⟩,
      ⟨"quic_pto_period", 300, [0x71, 0xfb, 0xff, 0x97], [0x60, 0x00, 0x00, 0xb5], (some .pto)⟩
    ]
  | .linuxRV => [
      ⟨"quic_space", 28, [0xef, 0xe0, 0x5f, 0xf6], [0x62, 0x75], (some .space)⟩,
      ⟨"quic_space", 80, [0xef, 0xe0, 0x1f, 0xf3], [0x62, 0x75], (some .space)⟩,
      ⟨"quic_pto_period", 126, [0xef, 0xf0, 0x2f, 0x88], [0x19, 0xe1], (some .pto)⟩,
      ⟨"quic_pto_period", 206, [0xef, 0xf0, 0x2f, 0x83], [0x19, 0xe1], (some .pto)⟩
    ]

def calleeOffset : Profile → Callee → Word
  | .linuxX86 | .macosX86 | .windowsX86 => fun
    | .space => X86_64.Artifact.spaceOffset
    | .pto => X86_64.Artifact.periodOffset
  | .linuxArm | .macosArm | .windowsArm => fun
    | .space => ARM64.Artifact.spaceOffset
    | .pto => ARM64.Artifact.periodOffset
  | .linuxRV => fun
    | .space => -4224
    | .pto => -(BitVec.ofNat 64 RISCV64.Artifact.periodDistance)

/-- Position of a statically measured call under the loader's common slide. -/
def callPC (p : Profile) (slide : Word) (s : Site) : Word :=
  entry p + slide + BitVec.ofInt 64 s.offset

def returnPC (p : Profile) (slide : Word) (s : Site) : Word :=
  callPC p slide s + callLength p

def destination (p : Profile) (slide : Word) (s : Site) : Word :=
  entry p + slide + (s.target.map (calleeOffset p)).getD 0

def validEncoding (p : Profile) (s : Site) : Bool :=
  BitVec.ofNat 64 s.call.length == callLength p &&
    (callOffset p s.call).map (BitVec.ofInt 64 s.offset + ·) ==
      some ((s.target.map (calleeOffset p)).getD 0)

def PlacementsExpected : Prop :=
  ∀ p slide s, s ∈ incoming p ++ nested p →
    (callOffset p s.call).map (callPC p slide s + ·) = some (destination p slide s) ∧
    callPC p slide s + BitVec.ofNat 64 s.call.length = returnPC p slide s

end Quic.SetLossTimer.Relinked
