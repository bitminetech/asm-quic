import Expected.QuicShellSockaddrRISCV64
import Expected.QuicShellSockaddrContract

noncomputable section
namespace Quic.ShellSockaddr.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM hiding Address
open Quic.Put24.Contract Registered

set_option maxRecDepth 9000
set_option maxHeartbeats 3000000

def plan (family : Family) : List Site :=
  [⟨0, 4, .output 0 8⟩, ⟨4, 4, .output 8 8⟩, ⟨8, 4, .output 16 8⟩,
      ⟨12, 4, .output 24 8⟩, ⟨16, 4, .input 8 8⟩, ⟨20, 4, .none⟩,
      ⟨24, 4, .none⟩, ⟨28, 4, .none⟩, ⟨32, 4, .none⟩,
      ⟨34, 4, .none⟩, ⟨38, 4, .output 2 2⟩, ⟨42, 2, .input 0 8⟩,
      ⟨44, 4, .none⟩, ⟨46, 4, .none⟩] ++
  match family with
  | .ipv4 =>
    [⟨50, 2, .none⟩, ⟨52, 4, .output 0 2⟩, ⟨56, 4, .input 16 4⟩,
      ⟨60, 4, .output 4 4⟩, ⟨62, 2, .none⟩, ⟨64, 4, .length⟩,
      ⟨66, 2, .none⟩, ⟨68, 4, .none⟩]
  | .ipv6 =>
    [⟨70, 2, .none⟩, ⟨72, 4, .output 0 2⟩, ⟨76, 4, .input 16 8⟩,
      ⟨78, 2, .input 24 8⟩, ⟨80, 4, .output 8 8⟩, ⟨82, 2, .output 16 8⟩,
      ⟨84, 4, .none⟩, ⟨86, 2, .length⟩, ⟨88, 4, .none⟩,
      ⟨90, 2, .none⟩]

structure Invocation where
  ctx : Context
  family : Family

def key (_l : Load .linuxRV) (s : Invocation) : Registered.Public :=
  ⟨s.ctx.base, s.ctx.buffers, s.ctx.stack, s.family, s.ctx.target⟩

structure Admitted (l : Load .linuxRV) (s : Invocation) : Prop where
  placement : Placement l (bytes).length (key l s)
  entry : Entry s.ctx s.family

  alignment : s.ctx.base.toNat % 4 = 0
  outputFrame : s.ctx.physicalOutput.toNat + 32 ≤ 2^64
  lengthFrame : s.ctx.physicalLength.toNat + 8 ≤ 2^64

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
  input := fun s => s.ctx.mapping.byteAt
  dest := fun s => s.ctx.physicalOutput
  len := fun s => s.ctx.physicalLength
  before := fun s => read s.ctx.entry
  after := fun t => read t
  abi := fun _ s t => NormalReturn s.ctx t

def LinuxExpected : Prop := Quic.Baseline.Equal registered.Requirements

end Quic.ShellSockaddr.RISCV64
