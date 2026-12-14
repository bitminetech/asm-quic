import Expected.QuicSetLossTimerRFCX86_64Dispatch
import Expected.QuicSetLossTimerRFCX86_64EntrySpills
import Expected.QuicSetLossTimerRFCX86_64Finish

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86
open Quic.PTOPeriod (apart connectionSize)
open Quic.PTOPeriod.X86_64 (ambient)

def entryWorkspace (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp - 56, rbx := s.regs.rdi}, mem := entrySpills s}

def originalInputs (s : Cpu) : Inputs :=
  inputsAt (s.mem.readSize .q) s.regs.rdi s.regs.rsi

structure ExecutionEntry (base : Val) (s : Cpu) (r w x : Val → Prop) : Prop where
  scan : EntryScan base s
  dispatch : DispatchEntry base {entryWorkspace s with rip := base + 78} r w x
  connFrame : apart s.regs.rdi connectionSize (timerStack s) 64
  ptoImage : Quic.PTOPeriodUncapped.X86_64.memoryImage (ptoBase base) s.mem = Quic.PTOPeriodUncapped.X86_64.byteImage
  ptoFrame : apart (ptoBase base) Quic.PTOPeriodUncapped.X86_64.byteImage.length (timerStack s) 64
  clockFrame : apart s.regs.rsi 8 (timerStack s) 64
  deadlineCode : apart base image.length (s.regs.rdi + lossTimerOffset) 8
  deadlineStack : apart (s.regs.rsp - 32) 40 (s.regs.rdi + lossTimerOffset) 8
  returnTarget : canonical (s.mem.readSize .q s.regs.rsp) = true

def ExecutionExpected : Prop :=
  ∀ base s r w x, ExecutionEntry base s r w x →
    ∃ trace t, AllFetched base s trace t ∧ trace.length ≤ 370 ∧
      t.rip = s.mem.readSize .q s.regs.rsp ∧ t.ms = none ∧
      t.regs.rsp = s.regs.rsp + 8 ∧ t.regs.rax = 0 ∧
      t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧
      t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 ∧
      ambient t = ambient s ∧
      t.mem.readSize .q (s.regs.rdi + lossTimerOffset) = choose (originalInputs s) ∧
      (∀ a, apart a 1 (timerStack s) 64 → apart a 1 (s.regs.rdi + lossTimerOffset) 8 →
        t.mem.read a = s.mem.read a)

end Quic.SetLossTimer.RFC9002.X86_64
