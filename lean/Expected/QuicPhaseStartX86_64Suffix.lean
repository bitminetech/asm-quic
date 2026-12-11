import Expected.QuicPhaseStartX86_64Call

namespace Quic.PhaseStart.X86_64
open Quic.CloseTimer (checkedDeadline checkedAdd)
open X86
open Quic.PTOPeriodUncapped (Event)
open Quic.PTOPeriodUncapped.X86_64 (address)

def postPeriod (entry : Cpu) : Option Word := (Quic.PTOPeriodUncapped.result (ptoInputs entry)).2

def snapshot (entry : Cpu) : Word := entry.mem.readSize .q entry.regs.rsi

def finalMemory (base : Word) (entry : Cpu) : Mem :=
  let conn := entry.regs.rdi
  let deadline := checkedDeadline (snapshot entry) (postPeriod entry)
  (throughCallMemory base entry).writeSize .q (conn + previousUntilOffset) deadline

def plain (base : Word) (n : Nat) : Event := (address base n, none, none)

def additionTrace (base : Word) (n : Nat) : List Event :=
  [plain base n, plain base (n + 3)]

def deadlineTrace (base : Word) (now : Word) (pto : Option Word) : List Event :=
  match pto with
  | none => [plain base 90]
  | some p =>
    additionTrace base 69 ++
      match checkedAdd now p with
      | none => [plain base 90]
      | some once =>
        additionTrace base 74 ++
          match checkedAdd once p with
          | none => [plain base 90]
          | some twice =>
            additionTrace base 79 ++
              match checkedAdd twice p with
              | none => [plain base 90]
              | some thrice => [plain base 84, plain base 88] ++
                  (if thrice = -1 then [plain base 90] else [])

def readClockTrace (base : Word) (entry : Cpu) : List Event :=
  [(address base 56, some (stackBase entry + 32, 8), none),
   (address base 61, some (stackBase entry + 16, 8), none),
   (address base 66, some (entry.regs.rsi, 8), none)]

def storesTrace (base : Word) (entry : Cpu) : List Event :=
  let conn := entry.regs.rdi
  [(address base 97, some (stackBase entry + 8, 8), none),
   (address base 101, none, some (conn + previousUntilOffset, 8)),
   plain base 108, plain base 110,
   (address base 114, some (entry.regs.rsp, 8), none)]

def suffixTrace (base : Word) (entry : Cpu) : List Event :=
  [plain base 51, plain base 54] ++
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
      final.mem = finalMemory base entry ∧ (suffixTrace base entry).length ≤ 19

def expectedMemory (base : Word) (entry : Cpu) : Mem :=
  let conn := entry.regs.rdi
  let w := ptoInputs entry
  let (_, update) := reference (nextPN entry) (snapshot entry) w.smooth w.variance w.delay w.count
  (throughCallMemory base entry).writeSize .q (conn + previousUntilOffset) update.previousUntil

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

def LinkedExpected (p : Quic.PTOPeriod.Linked.Profile) : Prop :=
  ∀ slide : Word,
    let loaded := Linked.sites p
    let base := loaded.timer + slide
    ptoBase base = loaded.pto + slide ∧ continuation base = loaded.continuation + slide ∧ WholeExpected base

end Quic.PhaseStart.X86_64
