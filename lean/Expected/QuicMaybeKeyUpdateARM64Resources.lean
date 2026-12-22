import Expected.QuicMaybeKeyUpdateARM64Entry
import Expected.QuicStreamAdvanceARM64Memory

namespace Quic.KeyUpdate.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.MessageHash (offset)
open Quic.ExpandLabel.ARM64 (OS)

structure Resources (os : OS) (base : Address) (s : State) : Prop where
  codeEnd : base.toNat+504 ≤ 2^64
  code : HasImage base s.mem
  codeFree : ∀ i < 504, clear s (offset base i)
  readStack : ∀ i < 14, s.mem.canRead (offset (stack s) (8*i)) 8 = true
  writeStack : ∀ i < 14, s.mem.canWrite (offset (stack s) (8*i)) 8 = true
  inputs : Buffers (bottom s) 1824 (pointers base s)
  labels : Constants (pointers base s) s.mem.read8
  allowed : role (pointers base s) s.mem.read8 = 0 ∨ role (pointers base s) s.mem.read8 = 1
  phaseBit : phase (pointers base s) s.mem.read8 = 0 ∨ phase (pointers base s) s.mem.read8 = 1
  roleRead : s.mem.canRead (reg s 19+16) 8 = true
  phaseRead : s.mem.canRead (reg s 19+1992) 8 = true
  phaseWrite : s.mem.canWrite (reg s 19+1992) 8 = true
  sentWrite : s.mem.canWrite (reg s 19+2016) 8 = true
  firstWrite : s.mem.canWrite (reg s 19+2000) 8 = true
  hpRead : ∀ i < 2, s.mem.canRead (offset (reg s 19+1688) (8*i)) 8 = true
  hpWrite : ∀ i < 2, s.mem.canWrite (offset (reg s 19+1688) (8*i)) 8 = true
  workRead : ∀ i k, i+k ≤ 32 → s.mem.canRead (offset (inner s) i) k = true
  workWrite : ∀ i k, i+k ≤ 32 → s.mem.canWrite (offset (inner s) i) k = true
  copyCode : Quic.Copy.ARM64.HasImage (copyPC base) s.mem
  copyFree : ∀ i < 56, clear s (offset (copyPC base) i)
  copyRead : ∀ a, a = reg s 19+1608 ∨ a = reg s 19+1896 →
    ∀ i k, i+k ≤ 48 → s.mem.canRead (offset a i) k = true
  copyWrite : ∀ a, a = reg s 19+1944 ∨ a = reg s 19+1608 →
    ∀ i k, i+k ≤ 48 → s.mem.canWrite (offset a i) k = true
  slotWrite : ∀ d i k, i+k ≤ 32 → s.mem.canWrite (offset (KeyUpdate.slot (pointers base s) d) i) k = true
  grants : Grants os base s

end Quic.KeyUpdate.ARM64

namespace Quic.PhaseStart.ARM64
open Arm64
open Quic.PTOPeriodUncapped (apart extent connectionSize delayOffset smoothOffset varianceOffset countOffset)
open Quic.PTOPeriodUncapped.ARM64 (ptr addr)

structure Resources (base : Word) (s : State) : Prop where
  image : HasImage base s.mem
  ptoImage : Quic.PTOPeriodUncapped.ARM64.HasImage (ptoBase base) s.mem
  codeStack : apart base (4 * words.length) (stackBase s) 48
  ptoStack : apart (ptoBase base) (4 * Quic.PTOPeriodUncapped.ARM64.words.length) (stackBase s) 48
  codeConn : apart base (4 * words.length) (ptr s 0) connectionSize
  ptoConn : apart (ptoBase base) (4 * Quic.PTOPeriodUncapped.ARM64.words.length) (ptr s 0) connectionSize
  readClock : s.mem.canRead (ptr s 1) 8 = true
  readVariance : s.mem.canRead (ptr s 0 + varianceOffset) 8 = true
  readSmooth : s.mem.canRead (ptr s 0 + smoothOffset) 8 = true
  readDelay : s.mem.canRead (ptr s 0 + delayOffset) 8 = true
  readCount : s.mem.canRead (ptr s 0 + countOffset) 8 = true
  readNext : s.mem.canRead (ptr s 0 + nextOffset) 8 = true
  writeFirst : s.mem.canWrite (ptr s 0 + phaseFirstOffset) 8 = true
  writeClose : s.mem.canWrite (ptr s 0 + previousUntilOffset) 8 = true
  readStack : ∀ i : Fin 6, s.mem.canRead (stackBase s + BitVec.ofNat 64 (8 * i.val)) 8 = true
  writeStack : ∀ i : Fin 6, s.mem.canWrite (stackBase s + BitVec.ofNat 64 (8 * i.val)) 8 = true

end Quic.PhaseStart.ARM64

namespace Quic.MaybeKeyUpdate.ARM64
open Arm64 Quic.Baseline
open Quic.ExpandLabel.ARM64 (OS)
open Quic.StreamAdvance.ARM64 (MemoryFrame)

structure Grants (os : OS) (base : Address) (s : State) : Prop where
  update : ∀ t : State, t.sp = stack s → reg t 19 = reg s 19 →
    MemoryFrame (fun _ => True) s.mem t.mem →
    (∀ a, free s a → t.mem.cells a = s.mem.cells a) →
      Quic.KeyUpdate.ARM64.Resources os (updatePC base) t
  timer : ∀ t : State, t.sp = stack s → reg t 0 = reg s 19 → reg t 1 = reg s 27+208 →
    MemoryFrame (fun _ => True) s.mem t.mem →
    (∀ a, free s a → ¬Quic.KeyUpdate.writable (pointers base s) a → t.mem.cells a = s.mem.cells a) →
      Quic.PhaseStart.ARM64.Resources (timerPC base) t

end Quic.MaybeKeyUpdate.ARM64
