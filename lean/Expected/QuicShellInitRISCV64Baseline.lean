import Expected.QuicShellInitRISCV64
import Expected.QuicShellInitContract

noncomputable section
namespace Quic.ShellInit.RISCV64

open Quic.ShellSockaddr (Address TraceEvent OS)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM hiding Address
open Quic.ShellSockaddr.RISCV64 (read)
open Quic.Put24.Contract Registered

set_option maxRecDepth 9000
set_option maxHeartbeats 3000000

structure Invocation where
  ctx : Context
  extent : Nat

def key (_l : Load .linuxRV) (s : Invocation) : Registered.Public :=
  ⟨s.ctx.base, s.ctx.ctx, s.ctx.stack, s.extent, s.ctx.target⟩

structure Admitted (l : Load .linuxRV) (s : Invocation) : Prop where
  placement : Placement l (bytes).length (key l s)
  entry : Entry s.ctx s.extent

def registered : Model .linuxRV where
  Initial := Invocation
  Final := RAMMachine
  os := .linux
  image := bytes
  initial := Admitted
  key := key
  plan := plan
  fetched := fun _ s => Fetched s.ctx.base s.ctx.entry
  pc := fun t => t.regs.get? .PC
  result := fun t => t.regs.get? .x10
  dest := fun s => s.ctx.physicalCount - 8
  scratch := fun s => s.ctx.physicalStack
  before := fun s => read s.ctx.entry
  after := fun t => read t
  abi := fun _ s t => NormalReturn s.ctx t

def LinuxExpected : Prop := Quic.Baseline.Equal registered.Requirements

end Quic.ShellInit.RISCV64
