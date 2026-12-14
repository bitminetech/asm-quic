import Expected.QuicMayElicitContract
import Expected.QuicMayElicitX86Observed

namespace Quic.MayElicit.X86Frame

open X86 Quic.Put24.Contract
open Quic.RingFree.X86_64 (OS LoadedEntry runFetched)
open Quic.MayElicit.Contract

structure Invocation (os : OS) where
  load : Load os.profile
  base : Val
  grants : Grants
  cpu : Cpu

def run (a : Invocation os) (obs : Observations) (t : Cpu) : Prop :=
  ∃ c r u, fetched a.base a.cpu 8 = some c ∧
    runFetched a.load.actualEntry c 7 = some r ∧
    middleFetched (a.base + 38) r 24 = some u ∧
    exitFetched (a.base + 38 + 109) u 5 = some t ∧
    obs = observed os.profile a.base a.cpu c r u

def machine (os : OS) : Machine os.profile where
  Entry := Invocation os
  State := Cpu
  image := prefixBytes ++ middleBytes ++ exitBytes
  load := Invocation.load
  publicKey := fun a => gateKey a.cpu a.base a.load.actualEntry
  input := fun a => entryInput a.cpu
  grant := fun a mode => match mode with
    | .read => a.grants.read
    | .write => a.grants.write
    | .fetch => a.grants.exec
  ready := fun a => ExecutionEntry os a.load a.base a.grants a.cpu
  run := run
  callee := fun a => ∀ c, fetched a.base a.cpu 8 = some c → Nonempty (LoadedEntry os a.load c)
  status := fun t => some t.regs.rax
  returned := fun a t => t.ms = none ∧ t.regs.rsp = a.cpu.regs.rsp + 8 ∧
    t.rip = a.cpu.mem.readSize .q a.cpu.regs.rsp ∧ abi t = abi a.cpu
  exactMemory := fun a t v => t.mem = (afterRing a.cpu).writeSize .q a.cpu.regs.r8 v
  byte := fun a t i => some (t.mem.read (a.cpu.regs.r8 + BitVec.ofNat 64 i))
  unchanged := fun a t => t.mem = a.cpu.mem

def LinuxExpected := Baseline.Equal (machine .linux).Requirements
def WindowsExpected := Baseline.Equal (machine .windows).Requirements
def MacosExpected := Baseline.Equal (machine .macos).Requirements

end Quic.MayElicit.X86Frame
