import Expected.QuicIdleResetBaseline
import Expected.QuicIdleResetARM64Core

namespace Quic.IdleReset.ARM64

open Arm64
open Quic.PTOPeriodUncapped.Linked (Profile)
open Registered (Load LoadedCall)
open Quic.PTOPeriodUncapped.ARM64 (ptr)

def publicView (s : State) : Registered.Public :=
  ⟨s.pc, ptr s 0, ptr s 1, ptr s 2, s.sp, ptr s 30, inputs s⟩

def EntryAt {p} (l : Load p) (s : State) : Prop :=
  Entry l.base s ∧ ptr s 30 = l.returnPC ∧ LoadedCall l (fun a => s.mem.read8 a)

def LeafArgs (s initial : State) : Prop :=
  Quic.PTOPeriodUncapped.ARM64.inputs initial = ptoInputs (inputs s) ∧
  ptr initial 0 = ptr s 0 ∧ ptr initial 1 = frameBase s+48 ∧ ptr initial 2 = frameBase s+56

def localTrace (base : Word) (s : State) : List Event := saveTrace base s ++ selectionTrace base s

def disabledTrace (base : Word) (s : State) : List Event :=
  localTrace base s ++ [plain base 21, plain base 44] ++ tailTrace base s

def checkedTrace (base : Word) (s initial : State) : List Event :=
  localTrace base s ++ callTrace base s ++
    (Quic.PTOPeriodUncapped.ARM64.fullTrace (ptoBase base) initial).map Registered.embed ++
    activeOffsets base (frameBase s) (ptr s 1) (waitWord s) (inputs s).clockUs (ptoResult s) ++
    tailTrace base s

def schedule (s : State) (trace : List Event) : Prop :=
  if waitWord s = 0 then trace = disabledTrace s.pc s else
    ∃ initial, LeafArgs s initial ∧ trace = checkedTrace s.pc s initial

def fetched (s : State) (trace : List Event) (t : State) : Prop :=
  ∃ u, InitialTrace s.pc s u ∧ Fetched (program s.pc) u (tailTrace s.pc s) t ∧
    if waitWord s = 0 then trace = disabledTrace s.pc s else
      ∃ initial returned, CallPrepared s.pc s initial ∧
        Quic.PTOPeriodUncapped.ARM64.Fetched (Quic.PTOPeriodUncapped.ARM64.program (ptoBase s.pc)) initial
          (Quic.PTOPeriodUncapped.ARM64.fullTrace (ptoBase s.pc) initial) returned ∧
        returned.pc = resume s.pc ∧
        Fetched (program s.pc) returned (activeOffsets s.pc (frameBase s) (ptr s 1)
          (waitWord s) (inputs s).clockUs (ptoResult s)) u ∧ trace = checkedTrace s.pc s initial

def Calls {p} (l : Load p) (s : State) (trace : List Event) (t : State) : Prop :=
  ptoBase l.base = l.pto ∧ resume l.base = l.continuation ∧
  if waitWord s = 0 then trace = disabledTrace l.base s else
    ∃ initial returned u, LeafArgs s initial ∧ CallPrepared l.base s initial ∧
      ptr initial 30 = l.continuation ∧ returned.pc = l.continuation ∧
      Quic.PTOPeriodUncapped.ARM64.Fetched (Quic.PTOPeriodUncapped.ARM64.program l.pto) initial
        (Quic.PTOPeriodUncapped.ARM64.fullTrace l.pto initial) returned ∧
      Fetched (program l.base) returned (activeOffsets l.base (frameBase s) (ptr s 1)
        (waitWord s) (inputs s).clockUs (ptoResult s)) u ∧
      Fetched (program l.base) u (tailTrace l.base s) t ∧ trace = checkedTrace l.base s initial

def imageBytes : List UInt8 :=
  words.flatMap fun word => [0,8,16,24].map fun n => UInt8.ofNat ((word >>> n).toNat)

def model (p : Profile) : Registered.Target p where
  State := State
  Memory := Memory
  image := imageBytes
  publicView := publicView
  entry := EntryAt
  fetched := fetched
  schedule := schedule
  memory := (·.mem)
  referenceMemory := finalMemory
  status := (ptr · 0)
  pc := (·.pc)
  abi := Abi
  calls := Calls
  noExternalEffect := fun s t => t.status = .Running ∧ frame t = frame s

def LinuxBaseline : Prop := Quic.Baseline.Equal (Registered.requirements .linuxArm (model .linuxArm))
def MacosBaseline : Prop := Quic.Baseline.Equal (Registered.requirements .macosArm (model .macosArm))
def WindowsBaseline : Prop := Quic.Baseline.Equal (Registered.requirements .windowsArm (model .windowsArm))

end Quic.IdleReset.ARM64
