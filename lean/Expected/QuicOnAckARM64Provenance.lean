import Models.QuicOnAckARM64Provenance
import Expected.QuicOnAckARM64History

namespace Quic.OnAck.ARM64.Provenance

open Arm64

abbrev eligibleInfo (s : State) : Prop := reg s 11#5 &&& 12#64 = 8#64

abbrev coveredLargest (s : State) : Prop :=
  reg s 12#5 = s.mem.read64 (reg s 21#5 + 8#64)

def sampleMemory (s : State) : Memory :=
  s.mem.write64 s.sp (s.mem.read64 (reg s 9#5 + 8#64))

/-- The already matched history row reaches the candidate block precisely
when ACKED is clear and NONELICITING is set. -/
def ProvenanceGateExpected : Prop :=
  ∀ (base : Word) (s : State), s.status = .Running → s.pc = addr base 0x104 →
    (∀ i : Fin 3, code base s.mem (0x104 + 4 * i.val)) →
    ∃ t events, Fetched (program base) s events t ∧ t.status = .Running ∧
      t.pc = addr base (if eligibleInfo s then 0x110 else 0x12c) ∧
      t.sp = s.sp ∧ t.mem = s.mem ∧ events.length = 3 ∧
      (∀ r, r ≠ 13#5 → reg t r = reg s r)

/-- A fresh covered non-eliciting row updates the batch presence flag.
Only the frame's largest carries a sample candidate. -/
def CaptureExpected : Prop :=
  ∀ (base : Word) (s : State), s.status = .Running → s.pc = addr base 0x110 →
    (∀ i : Fin 7, code base s.mem (0x110 + 4 * i.val)) →
    s.mem.canRead (reg s 21#5 + 8#64) 8 = true →
    (coveredLargest s → s.mem.canRead (reg s 9#5 + 8#64) 8 = true ∧
      s.spAligned = true ∧ s.mem.canWrite s.sp 8 = true) →
    ∃ t events, Fetched (program base) s events t ∧ t.status = .Running ∧
      t.pc = addr base 0x12c ∧ t.sp = s.sp ∧
      t.mem = (if coveredLargest s then sampleMemory s else s.mem) ∧
      reg t 25#5 = reg s 25#5 ||| (if coveredLargest s then 5#64 else 1#64) ∧
      events.length = (if coveredLargest s then 7 else 4) ∧
      (∀ r, r ≠ 13#5 → r ≠ 25#5 → reg t r = reg s r)

def markedMemory (s : State) : Memory :=
  s.mem.write64 (reg s 9#5 + 16#64) (reg s 11#5 ||| 4#64)

def MarkExpected : Prop :=
  ∀ (base : Word) (s : State), s.status = .Running → s.pc = addr base 0x12c →
    (∀ i : Fin 2, code base s.mem (0x12c + 4 * i.val)) →
    s.mem.canWrite (reg s 9#5 + 16#64) 8 = true →
    ∃ t events, Fetched (program base) s events t ∧ t.status = .Running ∧
      t.pc = addr base 0x134 ∧ t.sp = s.sp ∧ t.mem = markedMemory s ∧
      events.length = 2 ∧ (∀ r, r ≠ 11#5 → reg t r = reg s r)

def memoryBeforeMark (s : State) : Memory :=
  if eligibleInfo s ∧ coveredLargest s then sampleMemory s else s.mem

def flagsAfterCapture (s : State) : Word :=
  if eligibleInfo s then reg s 25#5 ||| (if coveredLargest s then 5#64 else 1#64)
  else reg s 25#5

/-- Fetch from the successful range comparison through the history ACKED
write. The scanner has already checked the packet number space and ranges
when it enters this slice. -/
def CoveredRowExpected : Prop :=
  ∀ (base : Word) (s : State), s.status = .Running → s.pc = addr base 0x104 →
    (∀ i : Fin 10, code base s.mem (0x104 + 4 * i.val)) →
    (∀ i : Fin 2, code base (memoryBeforeMark s) (0x12c + 4 * i.val)) →
    (eligibleInfo s → s.mem.canRead (reg s 21#5 + 8#64) 8 = true) →
    (eligibleInfo s ∧ coveredLargest s → s.mem.canRead (reg s 9#5 + 8#64) 8 = true ∧
      s.spAligned = true ∧ s.mem.canWrite s.sp 8 = true) →
    (memoryBeforeMark s).canWrite (reg s 9#5 + 16#64) 8 = true →
    ∃ t events, Fetched (program base) s events t ∧ t.status = .Running ∧
      t.pc = addr base 0x134 ∧ t.sp = s.sp ∧
      t.mem = (memoryBeforeMark s).write64 (reg s 9#5 + 16#64) (reg s 11#5 ||| 4#64) ∧
      reg t 25#5 = flagsAfterCapture s ∧
      (∀ r, r ≠ 11#5 → r ≠ 13#5 → r ≠ 25#5 → reg t r = reg s r)

def RTTGuardExpected : Prop :=
  ∀ (base : Word) (s : State), s.status = .Running → s.pc = addr base 0x21c →
    (∀ i : Fin 9, code base s.mem (0x21c + 4 * i.val)) →
    (rttFlags s → s.mem.canRead (reg s 27#5 + 0xd0#64) 8 = true ∧
      s.spAligned = true ∧ s.mem.canRead s.sp 8 = true) →
    ∃ t events, Fetched (program base) s events t ∧
      t.status = .Running ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
      t.pc = addr base (if rttEligible s then 0x240 else 0x268) ∧
      (∀ r, r ≠ 9#5 → r ≠ 10#5 → reg t r = reg s r) ∧
      (rttEligible s → reg t 9#5 = rttNow s - rttSent s) ∧ events.length ≤ 9

end Quic.OnAck.ARM64.Provenance
