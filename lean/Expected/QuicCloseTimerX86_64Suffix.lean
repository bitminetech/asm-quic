import Expected.QuicCloseTimerX86_64Call

namespace Quic.CloseTimer.X86_64
open X86
open Quic.PTOPeriodUncapped (Event)
open Quic.PTOPeriodUncapped.X86_64 (address)

def postPeriod (entry : Cpu) : Option Word := (Quic.PTOPeriodUncapped.result (ptoInputs entry)).2

def snapshot (entry : Cpu) : Word := entry.mem.readSize .q entry.regs.rsi

def finalMemory (base : Word) (entry : Cpu) : Mem :=
  let conn := entry.regs.rdi
  let deadline := checkedDeadline (snapshot entry) (postPeriod entry)
  let m := (throughCallMemory base entry).writeSize .q (conn + closeOffset) deadline
  let m := m.writeSize .q (conn + lossOffset) (-1)
  m.writeSize .q (conn + pingOffset) (-1)

def plain (base : Word) (n : Nat) : Event := (address base n, none, none)

def additionTrace (base : Word) (n : Nat) : List Event :=
  [plain base n, plain base (n + 3)]

def deadlineTrace (base : Word) (now : Word) (pto : Option Word) : List Event :=
  match pto with
  | none => [plain base 87]
  | some p =>
    additionTrace base 66 ++
      match checkedAdd now p with
      | none => [plain base 87]
      | some once =>
        additionTrace base 71 ++
          match checkedAdd once p with
          | none => [plain base 87]
          | some twice =>
            additionTrace base 76 ++
              match checkedAdd twice p with
              | none => [plain base 87]
              | some thrice => [plain base 81, plain base 85] ++
                  (if thrice = -1 then [plain base 87] else [])

def readClockTrace (base : Word) (entry : Cpu) : List Event :=
  [(address base 53, some (stackBase entry + 32, 8), none),
   (address base 58, some (stackBase entry + 16, 8), none),
   (address base 63, some (entry.regs.rsi, 8), none)]

def storesTrace (base : Word) (entry : Cpu) : List Event :=
  let conn := entry.regs.rdi
  [(address base 94, some (stackBase entry + 8, 8), none),
   (address base 98, none, some (conn + closeOffset, 8)),
   (address base 105, none, some (conn + lossOffset, 8)),
   (address base 116, none, some (conn + pingOffset, 8)), plain base 127, plain base 129,
   (address base 133, some (entry.regs.rsp, 8), none)]

def suffixTrace (base : Word) (entry : Cpu) : List Event :=
  [plain base 48, plain base 51] ++
  (match postPeriod entry with | none => [] | some _ => readClockTrace base entry) ++
  deadlineTrace base (snapshot entry) (postPeriod entry) ++ storesTrace base entry

def SuffixExpected : Prop :=
  ∀ base entry ret r w x, Entry base entry r w x →
    ret.rip = continuation base →
    ret.regs.rsp = stackBase entry + 8 →
    ret.ms = none →
    ret.regs.rax = (Quic.PTOPeriodUncapped.result (ptoInputs entry)).1 →
    ret.mem = throughCallMemory base entry →
    ∃ final, Fetched base ret (suffixTrace base entry) final ∧
      final.rip = entry.mem.readSize .q entry.regs.rsp ∧ final.regs.rsp = entry.regs.rsp + 8 ∧
      final.ms = none ∧ final.regs.rax = 0 ∧
      Quic.PTOPeriodUncapped.X86_64.nonvolatile final = Quic.PTOPeriodUncapped.X86_64.nonvolatile ret ∧
      Quic.PTOPeriodUncapped.X86_64.ambient final = Quic.PTOPeriodUncapped.X86_64.ambient ret ∧
      final.mem = finalMemory base entry ∧ (suffixTrace base entry).length ≤ 21

def expectedMemory (base : Word) (entry : Cpu) : Mem :=
  let conn := entry.regs.rdi
  let w := ptoInputs entry
  let (_, update) := reference (snapshot entry) w.smooth w.variance w.delay
  let m := (throughCallMemory base entry).writeSize .q (conn + closeOffset) update.closeAt
  let m := m.writeSize .q (conn + lossOffset) update.lossAt
  m.writeSize .q (conn + pingOffset) update.pingAt

/-- Fetched timer instructions on both sides of the checked PTO execution. -/
def WholeExpected (base : Word) : Prop :=
  ∀ entry r w x, Entry base entry r w x →
    ∃ initial resumed final,
      Fetched base entry (prefixTrace base entry) initial ∧
      Quic.PTOPeriodUncapped.X86_64.FetchedFull (ptoBase base) initial
        (Quic.PTOPeriodUncapped.X86_64.fullTrace (ptoBase base) initial) resumed ∧
      Fetched base resumed (suffixTrace base entry) final ∧
      final.rip = entry.mem.readSize .q entry.regs.rsp ∧ final.regs.rsp = entry.regs.rsp + 8 ∧
      final.ms = none ∧ final.regs.rax = 0 ∧
      Quic.PTOPeriodUncapped.X86_64.nonvolatile final = Quic.PTOPeriodUncapped.X86_64.nonvolatile entry ∧
      Quic.PTOPeriodUncapped.X86_64.ambient final = Quic.PTOPeriodUncapped.X86_64.ambient entry ∧
      final.mem = expectedMemory base entry ∧
      (prefixTrace base entry ++ Quic.PTOPeriodUncapped.X86_64.fullTrace (ptoBase base) initial ++
        suffixTrace base entry).length ≤ 59

def LinkedExpected (p : Quic.PTOPeriodUncapped.Linked.Profile) : Prop :=
  ∀ slide : Word,
    let loaded := Linked.sites p
    let base := loaded.timer + slide
    ptoBase base = loaded.pto + slide ∧ continuation base = loaded.continuation + slide ∧ WholeExpected base

end Quic.CloseTimer.X86_64
