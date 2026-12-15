import Expected.QuicPersistentCongestionReference
import Requirements.QuicCCLost
import Expected.QuicPut24Contract

namespace Quic.PersistentCongestion.Linked

open scoped Classical

open Quic.CCLost (Apart connectionSize relativeAddress)
open Quic.Put24.Contract (Profile Load)

structure Site where
  distance : Nat
  setup : List UInt8
  call : List UInt8
  continuation : List UInt8

def linkedEntry : Profile → Word
  | .linuxX86 => 0x244ec0
  | .windowsX86 => 0x14001f590
  | .macosX86 => 0x100014d40
  | .linuxArm => 0x2532d0
  | .windowsArm => 0x14001d7d0
  | .macosArm => 0x1000141f0
  | .linuxRV => 0x556b0

def incoming : Profile → Site
  | .linuxX86 | .windowsX86 | .macosX86 =>
    ⟨1352, [0xe8,0xa8,0x00,0x00,0x00,0x48,0x83,0x7c,0x24,0x60,0x00,0x74,0x0d,0x48,0x89,0xdf,0x48,0x8d,0x74,0x24,0x60],
      [0xe8,0x43,0x05,0x00,0x00], [0x31,0xc0]⟩
  | .linuxArm | .windowsArm | .macosArm =>
    ⟨1420, [0x38,0x00,0x00,0x94,0xe9,0x53,0x40,0xf9,0x89,0x00,0x00,0xb4,0xe0,0x03,0x13,0xaa,0xe1,0x83,0x02,0x91],
      [0x63,0x01,0x00,0x94], [0x00,0x00,0x80,0xd2]⟩
  | .linuxRV =>
    ⟨1172, [0xef,0x00,0x20,0x0d,0xca,0x72,0x63,0x86,0x02,0x00,0x26,0x85,0x0c,0x19],
      [0xef,0x00,0x40,0x49], [0x01,0x45]⟩

def returnPC {p : Profile} (l : Load p) : Word :=
  relativeAddress l.actualCall (incoming p).call.length

def littleEndian (bytes : List UInt8) : Nat :=
  bytes.foldr (fun b n => b.toNat + 256*n) 0

/-- Signed call displacement, with x86 relative to the following instruction
and BL/JAL relative to the call instruction itself. -/
def callDisplacement (p : Profile) : Word :=
  let bytes := (incoming p).call
  let raw := littleEndian bytes
  match p with
  | .linuxX86 | .windowsX86 | .macosX86 =>
      (BitVec.ofNat 32 (littleEndian (bytes.drop 1))).signExtend 64 + BitVec.ofNat 64 bytes.length
  | .linuxArm | .windowsArm | .macosArm =>
      (BitVec.ofNat 28 (4*(raw % 2^26))).signExtend 64
  | .linuxRV =>
      (BitVec.ofNat 21 (raw / 2^31 * 2^20 + (raw / 2^12 % 256)*2^12 +
        (raw / 2^20 % 2)*2^11 + (raw / 2^21 % 1024)*2)).signExtend 64

def CallerImage {p : Profile} (l : Load p) (byte : Word → BitVec 8) (conn : Word) : Prop :=
  let site := incoming p
  let first := l.actualCall - BitVec.ofNat 64 site.setup.length
  let text := site.setup ++ site.call ++ site.continuation
  l.linkedEntry = linkedEntry p ∧ l.linkedCall = linkedEntry p - BitVec.ofNat 64 site.distance ∧
  l.displacement = BitVec.ofNat 64 site.distance ∧
  (Quic.Baseline.Region.mk first text.length).Valid ∧ Apart conn connectionSize first text.length ∧
  ∀ i (h : i < text.length), byte (relativeAddress first i) = text[i].toBitVec

def CallTargetExpected : Prop :=
  ∀ p (l : Load p), l.displacement = BitVec.ofNat 64 (incoming p).distance →
    l.actualCall + callDisplacement p = l.actualEntry

/-- The machine reads the submitted history summary. The producer owns the
invariant tying the summary and supplied history to the loss batch. -/
def ExactSummary (st : RecoveryState) (history : List Packet) (summary : Word) : Prop :=
  summary.toNat = maximumSpan st.firstRTT history

end Quic.PersistentCongestion.Linked
