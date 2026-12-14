import Expected.QuicMayElicitARM64Execution
import Expected.QuicMayElicitARM64Trace

namespace Quic.MayElicit.ARM64Frame

open Arm64 Quic.Put24.Contract Resources Contract
open Quic.RingFree.ARM64 (OS LoadedEntry CountedSteps modeledTrace)
open Quic.RingFree.Registered (fetchSites)

def observedRing (p : Profile) (trace : List Quic.RingFree.Registered.TraceEvent) : Observations :=
  (fetchSites p).zipWith (fun site event =>
    some (⟨Access.fetch, event.1, site.2⟩ ::
      (event.2.1.toList.map fun (a, n) => ⟨Access.read, a, n⟩) ++
      (event.2.2.toList.map fun (a, n) => ⟨Access.write, a, n⟩))) trace

structure Invocation (os : OS) where
  load : Load os.profile
  base : Word
  cpu : State

def run (a : Invocation os) (obs : Observations) (t : State) : Prop :=
  ∃ c r first last, Logged a.base a.cpu first c ∧ first.length = 7 ∧
    CountedSteps (Quic.RingFree.ARM64.program a.load.actualEntry) 7 c r ∧
    Logged a.base r last t ∧ last.length = 31 ∧
    obs = first ++ observedRing os.profile (modeledTrace a.load.actualEntry c) ++ last

def machine (os : OS) : Machine os.profile where
  Entry := Invocation os
  State := State
  image := (words.flatMap Program.wordToBytesLE).map (fun b => UInt8.ofNat b.toNat)
  load := Invocation.load
  publicKey := fun a => gateKey a.cpu a.base a.load.actualEntry
  input := fun a => entryInput a.cpu
  grant := fun a mode addr => match mode with
    | .read => a.cpu.mem.canRead addr 1 = true
    | .write => a.cpu.mem.canWrite addr 1 = true
    | .fetch => a.cpu.mem.canExec addr 1 = true
  ready := fun a => ExecutionEntry os a.load a.base a.cpu
  run := run
  callee := fun a => ∀ c, CountedSteps (program a.base) 7 a.cpu c → LoadedEntry os a.load c
  status := fun t => some (reg t 0)
  returned := fun a t => t.status = .Running ∧ t.sp = a.cpu.sp ∧
    reg t 29 = reg a.cpu 29 ∧ reg t 30 = reg a.cpu 30 ∧ t.pc = reg a.cpu 30 ∧ abi t = abi a.cpu
  exactMemory := fun a t v => t.mem = (afterRing a.cpu).write64 (reg a.cpu 4) v
  byte := fun a t i => some (t.mem.read8 (reg a.cpu 4 + BitVec.ofNat 64 i))
  unchanged := fun a t => t.mem = a.cpu.mem

def LinuxExpected := Baseline.Equal (machine .linux).Requirements
def WindowsExpected := Baseline.Equal (machine .windows).Requirements
def MacosExpected := Baseline.Equal (machine .macos).Requirements

end Quic.MayElicit.ARM64Frame
