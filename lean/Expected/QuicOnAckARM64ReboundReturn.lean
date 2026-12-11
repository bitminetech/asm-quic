import Expected.QuicOnAckARM64Epilogue
import Expected.QuicOnAckARM64ReboundBody

namespace Quic.OnAck.ARM64.Rebound

open Arm64

/-- A zero-count call returns without a recovery load, state store, or internal call. -/
def ZeroCountExpected : Prop :=
  ∀ (base : Word) (s : Arm64.State), s.status = .Running → s.pc = base →
    Portable.PrologueMemory base s → loadedBody base (Portable.prologueMem s 8) →
    (∀ j : Fin 4,
      (Portable.prologueMem s 8).canRead (reg s 1#5 + BitVec.ofNat 64 (8 * j.val)) 8 = true) →
    (Portable.prologueMem s 8).read64 (reg s 1#5 + 16#64) = 0#64 →
    (∀ i : Fin 12, (Portable.prologueMem s 8).canRead
      (Portable.saveArea s + BitVec.ofNat 64 (8 * i.val)) 8 = true) →
    ∃ t events, Fetched (program base) s events t ∧ t.status = .Running ∧
      t.pc = reg s 30#5 ∧ t.sp = s.sp ∧ t.mem = Portable.prologueMem s 8 ∧
      reg t 0#5 = 0#64 ∧ (∀ r, 19 ≤ r.toNat → r.toNat ≤ 30 → reg t r = reg s r) ∧
      events.length = 24

/-- Marshal the two timer arguments and follow the checked direct edge. -/
def TimerCallExpected : Prop :=
  ∀ (base target : Word) (s : Arm64.State), s.status = .Running →
    s.pc = addr base 0x310 → addr base 0x318 + 1080#64 = target →
    (∀ i : Fin 3, code base s.mem (0x310 + 4 * i.val)) →
    ∃ entry events, Fetched (program base) s events entry ∧ entry.status = .Running ∧
      entry.pc = target ∧ entry.sp = s.sp ∧ entry.mem = s.mem ∧
      reg entry 0#5 = reg s 19#5 ∧ reg entry 1#5 = reg s 27#5 + 208#64 ∧
      reg entry 30#5 = addr base 0x31c ∧ events.length = 3

/-- The first Handshake ACK can retime with no newly acknowledged
records. The fetched path up to the timer entry leaves PTO count and all
other memory unchanged. -/
def EmptyHandshakeTimerExpected : Prop :=
  ∀ (base target : Word) (s : Arm64.State), s.status = .Running →
    s.pc = addr base 0x1f0 → loadedBody base s.mem →
    reg s 25#5 = 8#64 → addr base 0x318 + 1080#64 = target →
    ∃ entry events, Fetched (program base) s events entry ∧
      entry.status = .Running ∧ entry.pc = target ∧ entry.sp = s.sp ∧ entry.mem = s.mem ∧
      reg entry 0#5 = reg s 19#5 ∧ reg entry 1#5 = reg s 27#5 + 208#64 ∧
      reg entry 30#5 = addr base 0x31c ∧ events.length = 8

/-- Read the sender-owned pre-ACK window-usage flag before recovery
updates and persist the selected bit in the caller's stack frame. -/
def UnderuseSnapshotExpected : Prop :=
  ∀ (base : Word) (s : Arm64.State), s.status = .Running →
    s.pc = addr base 0x3c → (∀ i : Fin 3, code base s.mem (0x3c + 4 * i.val)) →
    s.spAligned = true → s.mem.canRead (reg s 19#5 + 72#64) 8 = true →
    s.mem.canWrite (s.sp + 32#64) 8 = true →
    let selected := s.mem.read64 (reg s 19#5 + 72#64) &&& 0x40000#64
    ∃ t events, Fetched (program base) s events t ∧ t.status = .Running ∧
      t.pc = addr base 0x48 ∧ t.sp = s.sp ∧
      t.mem = s.mem.write64 (s.sp + 32#64) selected ∧ reg t 9#5 = selected ∧
      (∀ r, r ≠ 9#5 → reg t r = reg s r) ∧ events.length = 3

/-- The growth call passes pointers to the per-packet send time,
acknowledged size, and the pre-ACK underuse slot. -/
def CongestionCallExpected : Prop :=
  ∀ (base target : Word) (s : Arm64.State), s.status = .Running →
    s.pc = addr base 0x2ac → addr base 0x2bc + 948#64 = target →
    (∀ i : Fin 5, code base s.mem (0x2ac + 4 * i.val)) →
    ∃ entry events, Fetched (program base) s events entry ∧ entry.status = .Running ∧
      entry.pc = target ∧ entry.sp = s.sp ∧ entry.mem = s.mem ∧
      reg entry 0#5 = reg s 19#5 + 0x8b8#64 ∧ reg entry 1#5 = s.sp + 8#64 ∧
      reg entry 2#5 = s.sp + 16#64 ∧ reg entry 3#5 = s.sp + 32#64 ∧
      reg entry 30#5 = addr base 0x2c0 ∧ events.length = 5

def detectionMemory (s : Arm64.State) : Memory :=
  (s.mem.write64 (s.sp + 8#64) (reg s 19#5 - reg s 27#5)).write64
    (s.sp + 8#64 + 8#64) (reg s 20#5)

/-- Marshal the state pointer and the portable loss request containing a
connection offset and packet number space. -/
def DetectionCallExpected : Prop :=
  ∀ (base target : Word) (s : Arm64.State), s.status = .Running →
    s.pc = addr base 0x244 → addr base 0x254 + 428#64 = target →
    (∀ i : Fin 5, code base (if i.val < 2 then s.mem else detectionMemory s) (0x244 + 4 * i.val)) →
    s.spAligned = true → s.mem.canWrite (s.sp + 8#64) 8 = true →
    s.mem.canWrite (s.sp + 16#64) 8 = true →
    ∃ entry events, Fetched (program base) s events entry ∧ entry.status = .Running ∧
      entry.pc = target ∧ entry.sp = s.sp ∧ entry.mem = detectionMemory s ∧
      reg entry 0#5 = reg s 27#5 ∧ reg entry 1#5 = s.sp + 8#64 ∧
      reg entry 30#5 = addr base 0x258 ∧ events.length = 5

/-- For an unconfirmed client, the sticky Handshake largest-ACK word
has already been loaded into x9. A finite packet number, including zero,
qualifies for the PTO reset. The all-ones sentinel bypasses the store. -/
def PTOValidationExpected : Prop :=
  ∀ (base : Word) (s : Arm64.State), s.status = .Running →
    s.pc = addr base 0x304 →
    (∀ i : Fin 3, code base s.mem (0x304 + 4 * i.val)) →
    (reg s 9#5 ≠ -1#64 → s.mem.canWrite (reg s 19#5 + 0x8f8#64) 8 = true) →
    ∃ t events, Fetched (program base) s events t ∧ t.status = .Running ∧
      t.pc = addr base 0x310 ∧ t.sp = s.sp ∧
      (∀ r, reg t r = reg s r) ∧
      t.mem = (if reg s 9#5 = -1#64 then s.mem else s.mem.write64 (reg s 19#5 + 0x8f8#64) 0#64) ∧
      events.length = (if reg s 9#5 = -1#64 then 2 else 3)

/-- Servers and confirmed clients can reset PTO directly. Other clients
continue to the explicit lookup of the Handshake packet number space. -/
def PTORoleExpected : Prop :=
  ∀ (base : Word) (s : Arm64.State), s.status = .Running →
    s.pc = addr base 0x2d4 → (∀ i : Fin 4, code base s.mem (0x2d4 + 4 * i.val)) →
    s.mem.canRead (reg s 19#5 + 16#64) 8 = true →
    (s.mem.read64 (reg s 19#5 + 16#64) = 0#64 →
      s.mem.canRead (reg s 19#5 + 72#64) 8 = true) →
    let server := s.mem.read64 (reg s 19#5 + 16#64) != 0#64
    let confirmed := (s.mem.read64 (reg s 19#5 + 72#64)).getLsbD 3
    ∃ t events, Fetched (program base) s events t ∧ t.status = .Running ∧
      t.pc = addr base (if server || confirmed then 0x30c else 0x2e4) ∧
      t.sp = s.sp ∧ t.mem = s.mem ∧ (∀ r, r ≠ 9#5 → reg t r = reg s r) ∧
      events.length = (if server then 2 else 4)

def handshakeWordAddress (s : Arm64.State) : Word :=
  reg s 19#5 + s.mem.read64 (s.sp + 168#64) + 16#64

/-- Read the Handshake largest-ACK word from the connection and the
offset returned by the packet-number-space lookup. -/
def HandshakeWordExpected : Prop :=
  ∀ (base : Word) (s : Arm64.State), s.status = .Running →
    s.pc = addr base 0x2f8 → (∀ i : Fin 3, code base s.mem (0x2f8 + 4 * i.val)) →
    s.spAligned = true → s.mem.canRead (s.sp + 168#64) 8 = true →
    s.mem.canRead (handshakeWordAddress s) 8 = true →
    ∃ t events, Fetched (program base) s events t ∧ t.status = .Running ∧
      t.pc = addr base 0x304 ∧ t.sp = s.sp ∧ t.mem = s.mem ∧
      reg t 9#5 = s.mem.read64 (handshakeWordAddress s) ∧
      (∀ r, r ≠ 0#5 → r ≠ 9#5 → reg t r = reg s r) ∧ events.length = 3

end Quic.OnAck.ARM64.Rebound
