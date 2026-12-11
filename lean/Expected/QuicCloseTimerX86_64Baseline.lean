import Expected.QuicCloseTimerBaseline
import Expected.QuicCloseTimerX86_64Suffix

namespace Quic.CloseTimer.X86_64

open X86
open Quic.PTOPeriodUncapped.Linked (Profile)
open Registered (Load LoadedCall)
open Quic.PTOPeriodUncapped.X86_64 (address)

structure BaselineState where
  machine : Cpu
  readable : Word → Prop
  writable : Word → Prop
  executable : Word → Prop

def publicView (s : BaselineState) : Registered.Public :=
  ⟨s.machine.rip, s.machine.regs.rdi, s.machine.regs.rsi, s.machine.regs.rsp,
    s.machine.mem.readSize .q s.machine.regs.rsp, snapshot s.machine, ptoInputs s.machine⟩

def EntryAt {p} (l : Load p) (s : BaselineState) : Prop :=
  Entry l.base s.machine s.readable s.writable s.executable ∧
    (publicView s).returnPC = l.returnPC ∧ (publicView s).clock.toNat % 8 = 0 ∧
    LoadedCall l s.machine.mem.read

def LeafArgs (s initial : Cpu) : Prop :=
  Quic.PTOPeriodUncapped.X86_64.inputs initial = ptoInputs s ∧
    initial.regs.rdi = s.regs.rdi ∧ initial.regs.rsi = stackBase s + 24 ∧
    initial.regs.rdx = stackBase s + 32 ∧ initial.regs.rsp = stackBase s

def scheduleTrace (base : Word) (s initial : Cpu) : List Registered.Event :=
  (prefixTrace base s ++ Quic.PTOPeriodUncapped.X86_64.fullTrace (ptoBase base) initial ++
    suffixTrace base s).map Registered.embed

def schedule (s : BaselineState) (trace : List Registered.Event) : Prop :=
  ∃ initial, LeafArgs s.machine initial ∧ trace = scheduleTrace s.machine.rip s.machine initial

def fetched (s : BaselineState) (trace : List Registered.Event) (t : BaselineState) : Prop :=
  let base := s.machine.rip
  ∃ initial resumed, Fetched base s.machine (prefixTrace base s.machine) initial ∧
    Quic.PTOPeriodUncapped.X86_64.FetchedFull (ptoBase base) initial
      (Quic.PTOPeriodUncapped.X86_64.fullTrace (ptoBase base) initial) resumed ∧
    Fetched base resumed (suffixTrace base s.machine) t.machine ∧ trace = scheduleTrace base s.machine initial

def Abi (s t : BaselineState) : Prop :=
  t.machine.rip = (publicView s).returnPC ∧ t.machine.regs.rsp = s.machine.regs.rsp + 8 ∧
    t.machine.regs.rax = 0 ∧ t.machine.ms = none ∧
    Quic.PTOPeriodUncapped.X86_64.nonvolatile t.machine = Quic.PTOPeriodUncapped.X86_64.nonvolatile s.machine ∧
    Quic.PTOPeriodUncapped.X86_64.ambient t.machine = Quic.PTOPeriodUncapped.X86_64.ambient s.machine

def Calls {p} (l : Load p) (s : BaselineState) (trace : List Registered.Event) (t : BaselineState) : Prop :=
  ptoBase l.base = l.pto ∧ continuation l.base = l.continuation ∧
  ∃ initial resumed, LeafArgs s.machine initial ∧
    Fetched l.base s.machine (prefixTrace l.base s.machine) initial ∧
    Quic.PTOPeriodUncapped.X86_64.Entry l.pto initial s.readable s.writable s.executable ∧
    Quic.PTOPeriodUncapped.X86_64.PeriodIO initial s.readable ∧
    initial.mem.readSize .q initial.regs.rsp = l.continuation ∧ resumed.rip = l.continuation ∧
    Quic.PTOPeriodUncapped.X86_64.FetchedFull l.pto initial
      (Quic.PTOPeriodUncapped.X86_64.fullTrace l.pto initial) resumed ∧
    Fetched l.base resumed (suffixTrace l.base s.machine) t.machine ∧ trace = scheduleTrace l.base s.machine initial

def model (p : Profile) : Registered.Target p where
  State := BaselineState
  Memory := Mem
  image := byteImage
  publicView := publicView
  entry := EntryAt
  fetched := fetched
  schedule := schedule
  memory := (·.machine.mem)
  referenceMemory := fun s => expectedMemory s.machine.rip s.machine
  status := (·.machine.regs.rax)
  pc := (·.machine.rip)
  abi := Abi
  calls := Calls
  noExternalEffect := fun s t => t.machine.ms = none ∧
    Quic.PTOPeriodUncapped.X86_64.ambient t.machine = Quic.PTOPeriodUncapped.X86_64.ambient s.machine

def LinuxBaseline : Prop := Quic.Baseline.Equal (Registered.requirements .linuxX86 (model .linuxX86))
def MacosBaseline : Prop := Quic.Baseline.Equal (Registered.requirements .macosX86 (model .macosX86))
def WindowsBaseline : Prop := Quic.Baseline.Equal (Registered.requirements .windowsX86 (model .windowsX86))

end Quic.CloseTimer.X86_64
