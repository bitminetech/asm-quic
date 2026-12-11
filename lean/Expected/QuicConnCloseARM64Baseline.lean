import Expected.QuicConnCloseARM64
import Expected.QuicConnCloseBaseline

namespace Quic.ConnClose.ARM64

open Arm64
open Quic.PTOPeriod.Linked (Profile)
open Quic.PTOPeriodUncapped.ARM64 (ptr)
open Quic.CloseTimer.ARM64 (Event)
open Linked (Load LoadedCall)

def publicView (s : State) : Registered.Public :=
  ⟨s.pc, Quic.CloseTimer.ARM64.publicView (s.setPC (timerBase s.pc)), ptr s 2, ptr s 3, lifecycle s, decide (priorReason s = 0#64)⟩

def EntryAt {p} (l : Load p) (s : State) : Prop :=
  Entry l.base s ∧ ptr s 30 = l.returnPC ∧ LoadedCall l (fun a => s.mem.read8 a)

def schedule (s : State) (trace : List Event) : Prop :=
  ∃ tail, trace = frontTrace s.pc s ++ tail ∧
    if 3 ≤ (lifecycle s).toNat then tail = []
    else Quic.CloseTimer.ARM64.schedule (s.setPC (timerBase s.pc)) tail

def fetched {p} (l : Load p) (s : State) (trace : List Event) (t : State) : Prop :=
  ∃ middle tail, Quic.CloseTimer.ARM64.Fetched (program l.base) s (frontTrace l.base s) middle ∧
    trace = frontTrace l.base s ++ tail ∧
    if 3 ≤ (lifecycle s).toNat then t = middle ∧ tail = []
    else TimerHistory l.timer middle tail t

def calls {p} (l : Load p) (s : State) (trace : List Event) (t : State) : Prop :=
  timerBase l.base = l.timer ∧ l.timer + 32 = l.timerCall ∧
  Quic.CloseTimer.ARM64.ptoBase l.timer = l.pto ∧
  ∃ middle tail, Quic.CloseTimer.ARM64.Fetched (program l.base) s (frontTrace l.base s) middle ∧
    trace = frontTrace l.base s ++ tail ∧
    if 3 ≤ (lifecycle s).toNat then t = middle ∧ tail = []
    else Quic.CloseTimer.ARM64.Entry l.timer middle ∧ ptr middle 0 = ptr s 0 ∧
      ptr middle 1 = ptr s 1 ∧ ptr middle 30 = l.returnPC ∧ TimerHistory l.timer middle tail t

def Abi (s t : State) : Prop := Saved s t ∧ t.pc = ptr s 30 ∧ ptr t 0 = 0

def image : List UInt8 :=
  words.flatMap fun word => [0, 8, 16, 24].map fun n => UInt8.ofNat ((word >>> n).toNat)

def model (p : Profile) : Registered.Target p where
  State := State
  Memory := Memory
  image := image
  publicView := publicView
  entry := EntryAt
  fetched := fetched
  schedule := schedule
  memory := (·.mem)
  referenceStatus := fun s => (outcome s.mem.read64 (ptr s 0) (ptr s 1) (ptr s 2) (ptr s 3)).1
  referenceMemory := expectedMemory
  status := (ptr · 0)
  pc := (·.pc)
  abi := Abi
  calls := calls
  noExternalEffect := fun s t => t.status = .Running ∧
    Quic.PTOPeriodUncapped.ARM64.ambient t = Quic.PTOPeriodUncapped.ARM64.ambient s

def LinuxBaseline : Prop := Quic.Baseline.Equal (Registered.requirements .linuxArm (model .linuxArm))
def MacosBaseline : Prop := Quic.Baseline.Equal (Registered.requirements .macosArm (model .macosArm))
def WindowsBaseline : Prop := Quic.Baseline.Equal (Registered.requirements .windowsArm (model .windowsArm))

end Quic.ConnClose.ARM64
