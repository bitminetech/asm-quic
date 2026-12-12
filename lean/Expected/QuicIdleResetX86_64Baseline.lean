import Expected.QuicIdleResetBaseline
import Expected.QuicIdleResetX86_64Core

namespace Quic.IdleReset.X86_64

open X86
open Quic.PTOPeriodUncapped.Linked (Profile)
open Registered (Load LoadedCall)

def publicView (s : Cpu) : Registered.Public :=
  ⟨s.rip, s.regs.rdi, s.regs.rsi, s.regs.rdx, s.regs.rsp, s.mem.readSize .q s.regs.rsp, inputs s⟩

def EntryAt {p} (l : Load p) (s : Cpu) : Prop :=
  (∃ r w x, Entry l.base s r w x) ∧ (s.mem.readSize .q s.regs.rsp = l.returnPC) ∧
    LoadedCall l s.mem.read

def Calls {p} (l : Load p) (s : Cpu) (trace : List Registered.Event) (t : Cpu) : Prop :=
  ptoBase l.base = l.pto ∧ continuation l.base = l.continuation ∧
  if waitWord s = 0 then trace = (disabledTrace l.base s).map Registered.embed
  else ∃ events, leaves l.base s events t ∧ trace = events.map Registered.embed

def model (p : Profile) : Registered.Target p where
  State := Cpu
  Memory := Mem
  image := byteImage
  publicView := publicView
  entry := EntryAt
  fetched := fun s tr t => ∃ events, fetchedInvocation s events t ∧ tr = events.map Registered.embed
  schedule := fun s tr => ∃ events, schedule s events ∧ tr = events.map Registered.embed
  memory := (·.mem)
  referenceMemory := finalMemory
  status := (·.regs.rax)
  pc := (·.rip)
  abi := Abi
  calls := Calls
  noExternalEffect := fun s t => t.ms = none ∧
    Quic.PTOPeriodUncapped.X86_64.ambient t = Quic.PTOPeriodUncapped.X86_64.ambient s

def LinuxBaseline : Prop := Quic.Baseline.Equal (Registered.requirements .linuxX86 (model .linuxX86))
def MacosBaseline : Prop := Quic.Baseline.Equal (Registered.requirements .macosX86 (model .macosX86))
def WindowsBaseline : Prop := Quic.Baseline.Equal (Registered.requirements .windowsX86 (model .windowsX86))

end Quic.IdleReset.X86_64
