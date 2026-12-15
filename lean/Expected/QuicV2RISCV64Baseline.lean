import Expected.QuicV2RISCV64Plan

noncomputable section
namespace Quic.V2.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Vget (TraceEvent relativeAddress wireBytes)
open Quic.Put24.Contract (Load)
open Registered (Public)
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false


def advance (g : Guest) (s : RAMMachine) : Option RAMMachine := do
  let pc ← s.regs.get? .PC
  let off := (pc-g.base).toNat
  let exec := if off < 28 then executePrologue else if off < 156 then executeBody
    else if off < 186 then executeRestore else Quic.Vget.RISCV64.executeSite
  match (retireFetched exec).run s with
  | .ok true t => some t
  | _ => none

def stop (g : Guest) (s : RAMMachine) := s.regs.get? .PC = some g.resume
def ABI (g : Guest) (t : RAMMachine) := stop g t ∧ t.regs.get? .x2 = some g.stack ∧
  ∀ r, ¬ ScratchRegister r → t.regs.get? r = g.s.regs.get? r
def Unchanged (g : Guest) (t : RAMMachine) :=
  MemoryFrame g t 0 ∧ ∀ i < 24, g.read t (outAt g i) = g.read g.s (outAt g i)
def Published (g : Guest) (t : RAMMachine) (v : Output) :=
  MemoryFrame g t 24 ∧ g.word t (outAt g 0) = BitVec.ofNat 64 v.2.1 ∧
    g.word t (outAt g 8) = BitVec.ofNat 64 v.2.2 ∧ g.word t (outAt g 16) = BitVec.ofNat 64 v.1

def loadedRegs (g : Guest) (m : RAMMachine) := restoreState m g.base g.saved 13
def unwound (g : Guest) (m : RAMMachine) := restoredStack (loadedRegs g m) g.base g.fp
def finish (g : Guest) (m : RAMMachine) := returnedState (unwound g m) g.base g.resume
def Execution (g : Guest) (t : RAMMachine) (es : List TraceEvent) :=
  ProloguePath g.s (g.base :: (List.range 13).map (savePC g.base)) (saved g) ∧
  ∃ m events, es = startRows g.key ++ events ++ endRows g.key ∧
    Chain g (saved g) events m ∧ t = finish g m ∧
    RestoreEntry m g.base g.fp g.resume g.saved ∧
    (∀ i : Fin 13, (retireFetched executeRestore).run (restoreState m g.base g.saved i.val) =
      .ok true (restoreState m g.base g.saved (i.val+1))) ∧
    (retireFetched executeRestore).run (loadedRegs g m) = .ok true (unwound g m) ∧
    (retireFetched executeRestore).run (unwound g m) = .ok true t

def model : Registered.Model .linuxRV where
  image := bytes.map UInt8.ofBitVec
  callee := Quic.Baseline.Equal (Quic.Vget.RISCV64.requirementsFor .linux)
  Call := { g : Guest // Grants g }
  State := RAMMachine
  input := fun a => a.val.input
  key := fun a => a.val.key
  lease := fun a => a.val.lease
  initial := fun a => a.val.s
  step := fun a => advance a.val
  stop := fun a => stop a.val
  abi := fun a => ABI a.val
  status := fun t => t.regs.get? .x10
  unchanged := fun a => Unchanged a.val
  published := fun a => Published a.val
  execution := fun a => Execution a.val
  plan := plan

def LinuxExpected := Quic.Baseline.Equal (Registered.requirements model)

end Quic.V2.RISCV64
