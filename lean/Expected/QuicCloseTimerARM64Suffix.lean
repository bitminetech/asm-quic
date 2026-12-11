import Expected.QuicCloseTimerARM64
import Expected.QuicCloseTimerArithmetic

namespace Quic.CloseTimer.ARM64

open Arm64
open Quic.PTOPeriodUncapped.ARM64 (addr ptr)

def postPeriod (entry : State) : Option Word := (Quic.PTOPeriodUncapped.result (ptoInputs entry)).2

def snapshot (entry : State) : Word := entry.mem.read64 (ptr entry 1)

def finalMemory (entry : State) : Memory :=
  let conn := ptr entry 0
  let deadline := checkedDeadline (snapshot entry) (postPeriod entry)
  let m := (throughCallMemory entry).write64 (conn + closeOffset) deadline
  let m := m.write64 (conn + lossOffset) (-1)
  m.write64 (conn + pingOffset) (-1)

def plain (base : Word) (n : Nat) : Event := (addr base n, [], [])

def additionTrace (base : Word) (n : Nat) : List Event :=
  [plain base n, plain base (n + 1)]

def deadlineTrace (base : Word) (now : Word) (pto : Option Word) : List Event :=
  match pto with
  | none => [plain base 21]
  | some p =>
    additionTrace base 13 ++
      match checkedAdd now p with
      | none => [plain base 21]
      | some once =>
        additionTrace base 15 ++
          match checkedAdd once p with
          | none => [plain base 21]
          | some twice =>
            additionTrace base 17 ++
              match checkedAdd twice p with
              | none => [plain base 21]
              | some thrice => [plain base 19, plain base 20] ++
                  (if thrice = -1 then [plain base 21] else [])

def suffixTrace (base : Word) (entry : State) : List Event :=
  let f := stackBase entry
  let conn := ptr entry 0
  [plain base 9] ++
  (match postPeriod entry with
   | none => []
   | some _ => [(addr base 10, [(f + 40, 8)], []), (addr base 11, [(f + 24, 8)], []),
                (addr base 12, [(ptr entry 1, 8)], [])]) ++
  deadlineTrace base (snapshot entry) (postPeriod entry) ++
  [(addr base 22, [(f + 16, 8)], []), (addr base 23, [], [(conn + closeOffset, 8)]),
   plain base 24, (addr base 25, [], [(conn + lossOffset, 8)]),
   (addr base 26, [], [(conn + pingOffset, 8)]), plain base 27,
   (addr base 28, [(f, 16)], []), plain base 29]

def SuffixExpected : Prop :=
  ∀ base entry ret, Entry base entry →
    ret.pc = continuation base →
    ret.sp = stackBase entry →
    ret.status = .Running →
    ptr ret 0 = (Quic.PTOPeriodUncapped.result (ptoInputs entry)).1 →
    ret.mem = throughCallMemory entry →
    ∃ final, Fetched (program base) ret (suffixTrace base entry) final ∧
      final.pc = ptr entry 30 ∧ final.sp = entry.sp ∧ final.status = .Running ∧
      ptr final 0 = 0 ∧ ptr final 29 = ptr entry 29 ∧ ptr final 30 = ptr entry 30 ∧
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat < 29 → ptr final r = ptr ret r) ∧
      (Quic.PTOPeriodUncapped.ARM64.ambient final).writeReg64 .sp ret.sp = Quic.PTOPeriodUncapped.ARM64.ambient ret ∧
      final.mem = finalMemory entry ∧ (suffixTrace base entry).length ≤ 21


def expectedMemory (entry : State) : Memory :=
  let conn := ptr entry 0
  let w := ptoInputs entry
  let (_, update) := reference (snapshot entry) w.smooth w.variance w.delay
  let m := (throughCallMemory entry).write64 (conn + closeOffset) update.closeAt
  let m := m.write64 (conn + lossOffset) update.lossAt
  m.write64 (conn + pingOffset) update.pingAt

structure PreparedPrefix (base : Word) (entry initial : State) : Prop where
  history : Fetched (program base) entry (prefixTrace base entry) initial
  memory : initial.mem = prefixMemory entry
  stack : initial.sp = stackBase entry
  output : ptr initial 2 = stackBase entry + 40
  link : ptr initial 30 = continuation base
  callEntry : Quic.PTOPeriodUncapped.ARM64.Entry (ptoBase base) initial
  inputs : Quic.PTOPeriodUncapped.ARM64.inputs initial = ptoInputs entry
  registers : ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat < 29 → ptr initial r = ptr entry r
  ambient : (Quic.PTOPeriodUncapped.ARM64.ambient initial).writeReg64 .sp entry.sp = Quic.PTOPeriodUncapped.ARM64.ambient entry

/-- Execution from the timer's first fetch to its caller's continuation. The
middle segment uses the leaf's checked fetch relation at the actual BL target. -/
def WholeExpected (base : Word) : Prop :=
  ∀ entry, Entry base entry →
    ∃ initial resumed final,
      PreparedPrefix base entry initial ∧
      Quic.PTOPeriodUncapped.ARM64.Fetched (Quic.PTOPeriodUncapped.ARM64.program (ptoBase base))
        initial (Quic.PTOPeriodUncapped.ARM64.fullTrace (ptoBase base) initial) resumed ∧
      Fetched (program base) resumed (suffixTrace base entry) final ∧
      final.pc = ptr entry 30 ∧ final.sp = entry.sp ∧ final.status = .Running ∧
      ptr final 0 = 0 ∧ ptr final 29 = ptr entry 29 ∧ ptr final 30 = ptr entry 30 ∧
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat < 29 → ptr final r = ptr entry r) ∧
      Quic.PTOPeriodUncapped.ARM64.ambient final = Quic.PTOPeriodUncapped.ARM64.ambient entry ∧
      final.mem = expectedMemory entry ∧
      (prefixTrace base entry ++ (Quic.PTOPeriodUncapped.ARM64.fullTrace (ptoBase base) initial).map embed ++
        suffixTrace base entry).length ≤ 59

def LinkedExpected (p : Quic.PTOPeriodUncapped.Linked.Profile) : Prop :=
  ∀ slide : Word,
    let loaded := Linked.sites p
    let base := loaded.timer + slide
    ptoBase base = loaded.pto + slide ∧ continuation base = loaded.continuation + slide ∧ WholeExpected base

end Quic.CloseTimer.ARM64
