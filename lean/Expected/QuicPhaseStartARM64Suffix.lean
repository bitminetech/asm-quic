import Expected.QuicPhaseStartARM64
import Expected.QuicPhaseStartContract

namespace Quic.PhaseStart.ARM64
open Quic.CloseTimer (checkedDeadline checkedAdd)

open Arm64
open Quic.PTOPeriodUncapped.ARM64 (addr ptr)

def postPeriod (entry : State) : Option Word := (Quic.PTOPeriodUncapped.result (ptoInputs entry)).2

def snapshot (entry : State) : Word := entry.mem.read64 (ptr entry 1)

def finalMemory (entry : State) : Memory :=
  let conn := ptr entry 0
  let deadline := checkedDeadline (snapshot entry) (postPeriod entry)
  (throughCallMemory entry).write64 (conn + previousUntilOffset) deadline

def plain (base : Word) (n : Nat) : Event := (addr base n, [], [])

def additionTrace (base : Word) (n : Nat) : List Event :=
  [plain base n, plain base (n + 1)]

def deadlineTrace (base : Word) (now : Word) (pto : Option Word) : List Event :=
  match pto with
  | none => [plain base 22]
  | some p =>
    additionTrace base 14 ++
      match checkedAdd now p with
      | none => [plain base 22]
      | some once =>
        additionTrace base 16 ++
          match checkedAdd once p with
          | none => [plain base 22]
          | some twice =>
            additionTrace base 18 ++
              match checkedAdd twice p with
              | none => [plain base 22]
              | some thrice => [plain base 20, plain base 21] ++
                  (if thrice = -1 then [plain base 22] else [])

def suffixTrace (base : Word) (entry : State) : List Event :=
  let f := stackBase entry
  let conn := ptr entry 0
  [plain base 10] ++
  (match postPeriod entry with
   | none => []
   | some _ => [(addr base 11, [(f + 40, 8)], []), (addr base 12, [(f + 24, 8)], []),
                (addr base 13, [(ptr entry 1, 8)], [])]) ++
  deadlineTrace base (snapshot entry) (postPeriod entry) ++
  [(addr base 23, [(f + 16, 8)], []), (addr base 24, [], [(conn + previousUntilOffset, 8)]),
   plain base 25, (addr base 26, [(f, 16)], []), plain base 27]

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
      final.mem = finalMemory entry ∧ (suffixTrace base entry).length ≤ 18


def expectedMemory (entry : State) : Memory :=
  let conn := ptr entry 0
  let w := ptoInputs entry
  let (_, update) := reference (nextPN entry) (snapshot entry) w.smooth w.variance w.delay w.count
  (throughCallMemory entry).write64 (conn + previousUntilOffset) update.previousUntil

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

def LinkedExpected (p : Quic.PTOPeriod.Linked.Profile) : Prop :=
  ∀ slide : Word,
    let loaded := Linked.sites p
    let base := loaded.timer + slide
    ptoBase base = loaded.pto + slide ∧ continuation base = loaded.continuation + slide ∧ WholeExpected base

end Quic.PhaseStart.ARM64
