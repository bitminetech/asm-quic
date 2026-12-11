import Expected.QuicCloseTimerBaseline
import Expected.QuicCloseTimerARM64Suffix

namespace Quic.CloseTimer.ARM64

open Arm64
open Quic.PTOPeriodUncapped.Linked (Profile)
open Registered (Load LoadedCall)
open Quic.PTOPeriodUncapped.ARM64 (ptr)

def publicView (s : State) : Registered.Public :=
  ⟨s.pc, ptr s 0, ptr s 1, s.sp, ptr s 30, snapshot s, ptoInputs s⟩

def EntryAt {p} (l : Load p) (s : State) : Prop :=
  Entry l.base s ∧ (publicView s).returnPC = l.returnPC ∧ (publicView s).clock.toNat % 8 = 0 ∧
    LoadedCall l (fun a => s.mem.read8 a)

def LeafArgs (s initial : State) : Prop :=
  Quic.PTOPeriodUncapped.ARM64.inputs initial = ptoInputs s ∧
    ptr initial 0 = ptr s 0 ∧ ptr initial 1 = stackBase s + 32 ∧ ptr initial 2 = stackBase s + 40

def scheduleTrace (base : Word) (s initial : State) : List Registered.Event :=
  prefixTrace base s ++ (Quic.PTOPeriodUncapped.ARM64.fullTrace (ptoBase base) initial).map embed ++ suffixTrace base s

def schedule (s : State) (trace : List Registered.Event) : Prop :=
  ∃ initial, LeafArgs s initial ∧ trace = scheduleTrace s.pc s initial

def fetched (s : State) (trace : List Registered.Event) (t : State) : Prop :=
  ∃ initial resumed, Fetched (program s.pc) s (prefixTrace s.pc s) initial ∧
    Quic.PTOPeriodUncapped.ARM64.Fetched (Quic.PTOPeriodUncapped.ARM64.program (ptoBase s.pc)) initial
      (Quic.PTOPeriodUncapped.ARM64.fullTrace (ptoBase s.pc) initial) resumed ∧
    Fetched (program s.pc) resumed (suffixTrace s.pc s) t ∧ trace = scheduleTrace s.pc s initial

def Abi (s t : State) : Prop :=
  t.pc = ptr s 30 ∧ t.sp = s.sp ∧ t.status = .Running ∧
    ptr t 0 = 0 ∧ ptr t 29 = ptr s 29 ∧ ptr t 30 = ptr s 30 ∧
    (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat < 29 → ptr t r = ptr s r) ∧
    Quic.PTOPeriodUncapped.ARM64.ambient t = Quic.PTOPeriodUncapped.ARM64.ambient s

def Calls {p} (l : Load p) (s : State) (trace : List Registered.Event) (t : State) : Prop :=
  ptoBase l.base = l.pto ∧ continuation l.base = l.continuation ∧
  ∃ initial resumed, LeafArgs s initial ∧ PreparedPrefix l.base s initial ∧ ptr initial 30 = l.continuation ∧
    resumed.pc = l.continuation ∧
    Quic.PTOPeriodUncapped.ARM64.Fetched (Quic.PTOPeriodUncapped.ARM64.program l.pto) initial
      (Quic.PTOPeriodUncapped.ARM64.fullTrace l.pto initial) resumed ∧
    Fetched (program l.base) resumed (suffixTrace l.base s) t ∧ trace = scheduleTrace l.base s initial

def imageBytes : List UInt8 :=
  words.flatMap fun word => [0, 8, 16, 24].map fun n => UInt8.ofNat ((word >>> n).toNat)


def model (p : Profile) : Registered.Target p where
  State := State
  Memory := Memory
  image := imageBytes
  publicView := publicView
  entry := EntryAt
  fetched := fetched
  schedule := schedule
  memory := (·.mem)
  referenceMemory := expectedMemory
  status := (ptr · 0)
  pc := (·.pc)
  abi := Abi
  calls := Calls
  noExternalEffect := fun s t => t.status = .Running ∧
    Quic.PTOPeriodUncapped.ARM64.ambient t = Quic.PTOPeriodUncapped.ARM64.ambient s

def LinuxBaseline : Prop := Quic.Baseline.Equal (Registered.requirements .linuxArm (model .linuxArm))
def MacosBaseline : Prop := Quic.Baseline.Equal (Registered.requirements .macosArm (model .macosArm))
def WindowsBaseline : Prop := Quic.Baseline.Equal (Registered.requirements .windowsArm (model .windowsArm))

end Quic.CloseTimer.ARM64
