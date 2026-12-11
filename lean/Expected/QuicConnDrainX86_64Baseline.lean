import Expected.QuicConnDrainX86_64Whole
import Expected.QuicConnDrainBaseline

namespace Quic.ConnDrain.X86_64

open X86
open Quic.PTOPeriod.Linked (Profile)
open Linked (Load LoadedCall)

abbrev State := Quic.CloseTimer.X86_64.BaselineState

def short : Profile → Bool
  | .linuxX86 => true
  | _ => false

def timerEntryState (s : State) : State :=
  { s with machine := { s.machine with rip := timerBase s.machine.rip } }

def publicView (s : State) : Registered.Public :=
  ⟨s.machine.rip, Quic.CloseTimer.X86_64.publicView (timerEntryState s),
    s.machine.regs.rdx, lifecycle s.machine⟩

def EntryAt {p} (l : Load p) (s : State) : Prop :=
  Entry (short p) l.base s.machine s.readable s.writable s.executable ∧
    (publicView s).timer.returnPC = l.returnPC ∧ LoadedCall l s.machine.mem.read

def schedule (p : Profile) (s : State) (trace : List Event) : Prop :=
  ∃ tail, trace = frontTrace (short p) s.machine.rip s.machine ++ tail ∧
    if 4 ≤ (lifecycle s.machine).toNat then tail = []
    else Quic.CloseTimer.X86_64.schedule (timerEntryState s) tail

def fetched {p} (l : Load p) (s : State) (trace : List Event) (t : State) : Prop :=
  ∃ middle tail, Fetched (short p) l.base s.machine (frontTrace (short p) l.base s.machine) middle ∧
    trace = frontTrace (short p) l.base s.machine ++ tail ∧
    if 4 ≤ (lifecycle s.machine).toNat then t.machine = middle ∧ tail = []
    else TimerHistory l.timer middle tail t.machine

def calls {p} (l : Load p) (s : State) (trace : List Event) (t : State) : Prop :=
  timerBase l.base = l.timer ∧ l.timer + 43 = l.timerCall ∧
  Quic.CloseTimer.X86_64.ptoBase l.timer = l.pto ∧
  ∃ middle tail, Fetched (short p) l.base s.machine (frontTrace (short p) l.base s.machine) middle ∧
    trace = frontTrace (short p) l.base s.machine ++ tail ∧
    if 4 ≤ (lifecycle s.machine).toNat then t.machine = middle ∧ tail = []
    else Quic.CloseTimer.X86_64.Entry l.timer middle s.readable s.writable s.executable ∧
      middle.regs.rdi = s.machine.regs.rdi ∧ middle.regs.rsi = s.machine.regs.rsi ∧
      middle.regs.rsp = s.machine.regs.rsp ∧ middle.mem.readSize .q middle.regs.rsp = l.returnPC ∧
      TimerHistory l.timer middle tail t.machine

def Abi (s t : State) : Prop :=
  Saved s.machine t.machine ∧ t.machine.rip = s.machine.mem.readSize .q s.machine.regs.rsp ∧
    t.machine.regs.rax = 0 ∧ t.machine.regs.rsp = s.machine.regs.rsp + 8

def model (p : Profile) : Registered.Target p where
  State := State
  Memory := Mem
  image := image (short p)
  publicView := publicView
  entry := EntryAt
  fetched := fetched
  schedule := schedule p
  memory := (·.machine.mem)
  referenceStatus := fun s =>
    (outcome (s.machine.mem.readSize .q) s.machine.regs.rdi s.machine.regs.rdx s.machine.regs.rsi).1
  referenceMemory := fun s => expectedMemory s.machine.rip s.machine
  status := (·.machine.regs.rax)
  pc := (·.machine.rip)
  abi := Abi
  calls := calls
  noExternalEffect := fun s t => t.machine.ms = none ∧
    Quic.PTOPeriodUncapped.X86_64.ambient t.machine = Quic.PTOPeriodUncapped.X86_64.ambient s.machine

def LinuxBaseline : Prop := Quic.Baseline.Equal (Registered.requirements .linuxX86 (model .linuxX86))
def MacosBaseline : Prop := Quic.Baseline.Equal (Registered.requirements .macosX86 (model .macosX86))
def WindowsBaseline : Prop := Quic.Baseline.Equal (Registered.requirements .windowsX86 (model .windowsX86))

end Quic.ConnDrain.X86_64
