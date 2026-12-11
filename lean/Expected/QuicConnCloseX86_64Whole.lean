import Expected.QuicConnCloseX86_64

namespace Quic.ConnClose.X86_64

open X86

def scratch (s : Cpu) : List (Word × Word) :=
  let f := Quic.CloseTimer.X86_64.stackBase s
  [(f + 8, s.regs.rdi), (f + 16, s.regs.rsi), (f + 24, 2)]

def scratchResult (base : Word) (s : Cpu) : List (Word × Word) :=
  let f := Quic.CloseTimer.X86_64.stackBase s
  [(f, Quic.CloseTimer.X86_64.continuation (timerBase base))] ++
    ((Quic.PTOPeriodUncapped.result (Quic.CloseTimer.X86_64.ptoInputs s)).2.toList.map
      fun period => (f + 32, period))

def expectedMemory (base : Word) (s : Cpu) : Mem :=
  let read := s.mem.readSize .q
  let stores := (outcome read s.regs.rdi s.regs.rsi s.regs.rdx s.regs.rcx).2
  if 3 ≤ (lifecycle s).toNat then s.mem
  else
    let beforeTimer := if priorReason s = 0#64 then 4 else 3
    let timer := stores.drop beforeTimer
    applyStores s.mem
      (stores.take beforeTimer ++ scratch s ++ timer.take 1 ++ scratchResult base s ++ timer.drop 1)

def TimerHistory (base : Word) (s : Cpu) (trace : List Event) (t : Cpu) : Prop :=
  ∃ initial resumed,
    Quic.CloseTimer.X86_64.LeafArgs s initial ∧
    Quic.CloseTimer.X86_64.Fetched base s (Quic.CloseTimer.X86_64.prefixTrace base s) initial ∧
    Quic.PTOPeriodUncapped.X86_64.FetchedFull (Quic.CloseTimer.X86_64.ptoBase base) initial
      (Quic.PTOPeriodUncapped.X86_64.fullTrace (Quic.CloseTimer.X86_64.ptoBase base) initial) resumed ∧
    Quic.CloseTimer.X86_64.Fetched base resumed (Quic.CloseTimer.X86_64.suffixTrace base s) t ∧
    trace = Quic.CloseTimer.X86_64.scheduleTrace base s initial

def WholeExpected (base : Word) : Prop :=
  ∀ s r w x, Entry base s r w x →
    ∃ middle t trace,
      Fetched base s (frontTrace base s) middle ∧ Saved s middle ∧
      (if 3 ≤ (lifecycle s).toNat then t = middle ∧ trace = []
       else Quic.CloseTimer.X86_64.Entry (timerBase base) middle r w x ∧
         middle.regs.rdi = s.regs.rdi ∧ middle.regs.rsi = s.regs.rsi ∧
         middle.regs.rsp = s.regs.rsp ∧ middle.mem = applyStores s.mem (prefixStores s) ∧
         TimerHistory (timerBase base) middle trace t) ∧
      Saved s t ∧ t.rip = s.mem.readSize .q s.regs.rsp ∧ t.regs.rax = 0 ∧
      t.regs.rsp = s.regs.rsp + 8 ∧ t.mem = expectedMemory base s ∧
      (frontTrace base s ++ trace).length ≤ 75

end Quic.ConnClose.X86_64
