import Expected.QuicDropSpaceRecordsRISCV64Platform
import Expected.QuicRingTidyRVRegistered
import Expected.QuicRecordAtRVBaseline

noncomputable section
namespace Quic.DropSpaceRecords.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Vget (TraceEvent relativeAddress)
open Quic.Put24.Contract (Load)
open Registered (Public Input Loan Buffers Loaded Valid Mirrors Fits)
set_option maxRecDepth 50000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false


def ABI (g : Guest) (t : RAMMachine) := stop g t ∧ t.regs.get? .x2 = some g.stack ∧
  (∀ r, ¬ ScratchRegister r → t.regs.get? r = g.s.regs.get? r) ∧ RetainsRAM g.s t

def loadedRegs (g : Guest) (m : RAMMachine) := restoreState m g.base g.saved 13
def unwound (g : Guest) (m : RAMMachine) := restoredStack (loadedRegs g m) g.base g.fp
def finish (g : Guest) (m : RAMMachine) := returnedState (unwound g m) g.base g.resume

inductive Route (g : Guest) : RAMMachine → List TraceEvent → RAMMachine → Prop where
  | setup (path : ProloguePath g.s (g.base :: (List.range 13).map (savePC g.base)) (saved g)) :
      Route g g.s (saves g.key) (saved g)
  | body {m es t} (path : Chain g m es t) : Route g m es t
  | restore {m} (entry : RestoreEntry m g.base g.fp g.resume g.saved)
      (steps : ∀ i : Fin 13, (retireFetched executeRestore).run (restoreState m g.base g.saved i.val) =
        .ok true (restoreState m g.base g.saved (i.val+1)))
      (up : (retireFetched executeRestore).run (loadedRegs g m) = .ok true (unwound g m))
      (ret : (retireFetched executeRestore).run (unwound g m) = .ok true (finish g m)) :
      Route g m (restores g.key) (finish g m)
  | append {s t u xs ys} : Route g s xs t → Route g t ys u → Route g s (xs ++ ys) u

def model : Registered.Model .linuxRV where
  callees := Quic.RecordAt.RISCV64.LinuxExpected ∧ Quic.Space.RISCV64.LinuxExpected ∧
    Quic.RingTidy.Registered.LinuxRV64Expected
  Call := {g : Guest // Platform g}
  State := RAMMachine
  Event := TraceEvent
  input := fun a => a.val.a
  initial := fun a => a.val.s
  step := fun a => advance a.val
  stop := fun a => stop a.val
  execution := fun a t es => Route a.val a.val.s es t
  abi := fun a => ABI a.val
  status := fun t => t.regs.get? .x10
  frame := fun a t => MemoryFrame a.val t a.val.extent
  bytes := fun a t => Registered.view (a.val.read t) a.val.a.b.ram
  plan := schedule.events

def LinuxExpected := Quic.Baseline.Equal (Registered.requirements model)

end Quic.DropSpaceRecords.RISCV64
