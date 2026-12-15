import Requirements.QuicV2ARM64Prologue

namespace Quic.V2.ARM64
open Arm64

def entryWire (s : State) : Word := s.readReg64 (.gpr 0)
def entryCount (s : State) : Word := s.readReg64 (.gpr 1)
def entryOut (s : State) : Word := s.readReg64 (.gpr 2)
def wireExtent (s : State) : Word := s.mem.read64 (entryCount s)

structure FirstShortEntry (base : Word) (s : State) : Prop extends PrologueEntry base s where
  frameAligned : (frameBase s).toNat % 16 = 0
  leafImage : Quic.Vget.ARM64.HasImage (base - 57008) s.mem
  leafCode : (Quic.Baseline.Region.mk (base - 57008) Quic.Vget.ARM64.imageBytes.length).Valid
  linkAligned : (base + 52).toNat % 4 = 0
  wire : Quic.Vget.AlignedExtent (entryWire s) (wireExtent s).toNat
  count : Quic.Vget.AlignedExtent (entryCount s) 8
  scratch : Quic.Vget.AlignedExtent (frameBase s + 112) 16
  frameCode : Quic.Vget.Apart (base - 57008) Quic.Vget.ARM64.imageBytes.length (frameBase s) 144
  frameWire : Quic.Vget.Apart (entryWire s) (wireExtent s).toNat (frameBase s) 144
  frameCount : Quic.Vget.Apart (entryCount s) 8 (frameBase s) 144
  frameOut : Quic.Vget.Apart (entryOut s) 24 (frameBase s) 144
  countReadable : s.mem.canRead (entryCount s) 8 = true
  wireReadable : ∀ i, i < min (wireExtent s).toNat 8 →
    s.mem.canRead (Quic.Vget.relativeAddress (entryWire s) i) 1 = true
  writeWidth : s.mem.canWrite (frameBase s + 112) 8 = true
  writeValue : s.mem.canWrite (frameBase s + 120) 8 = true
  savesReadable : ∀ r off, (r, off) ∈ savedRegisters →
    (frameMemory s).canRead (frameBase s + off) 8 = true

def FirstShortExpected : Prop :=
  ∀ (base : Word) (s : State), FirstShortEntry base s →
    (¬ (wireExtent s ≠ 0 ∧ Quic.Vget.width (wireExtent s) s.mem.read8
      (entryWire s) ≤ (wireExtent s).toNat)) →
    ∃ q leaf t u,
      FetchedReturn (program base) s (prologueTrace base s) q ∧
      Quic.Vget.ARM64.Fetched (program base) q
        (firstCallTrace base q ++ Quic.Vget.ARM64.expectedTrace (base - 57008) leaf) t ∧
      FetchedReturn (program base) t (rejectTrace base (frameBase s)) u ∧
      u.pc = s.readReg64 .lr ∧ u.status = .Running ∧ u.mem = frameMemory s ∧ u.sp = s.sp ∧
      u.readReg64 (.gpr 0) = 2 ∧
      (∀ r off, (r, off) ∈ savedRegisters → u.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
      (∀ i < 24, u.mem.cells (Quic.Vget.relativeAddress (entryOut s) i) =
        s.mem.cells (Quic.Vget.relativeAddress (entryOut s) i))

end Quic.V2.ARM64
