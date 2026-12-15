import Expected.QuicShellAddressRISCV64
import Expected.QuicShellAddressContract

noncomputable section
namespace Quic.ShellAddress.RISCV64

open Quic.ShellSockaddr hiding Buffers EntryBuffers ByteResult
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM hiding Address
open Quic.ShellSockaddr.RISCV64 (read)
open Quic.Put24.Contract Registered

set_option maxRecDepth 9000
set_option maxHeartbeats 3000000

def plan (family : Family) : List Site :=
  [⟨0, 4, .output 8 8⟩, ⟨4, 4, .output 16 8⟩, ⟨8, 4, .output 24 8⟩,
      ⟨12, 4, .input 2 2⟩, ⟨16, 4, .none⟩, ⟨20, 4, .none⟩,
      ⟨24, 4, .none⟩, ⟨26, 4, .none⟩, ⟨30, 2, .output 8 8⟩,
      ⟨32, 4, .input 0 2⟩, ⟨36, 4, .none⟩, ⟨38, 4, .none⟩] ++
  match family with
  | .ipv4 =>
    [⟨42, 2, .none⟩, ⟨44, 4, .output 0 8⟩, ⟨46, 4, .input 4 4⟩,
      ⟨50, 2, .output 16 4⟩, ⟨52, 4, .none⟩, ⟨54, 2, .none⟩]
  | .ipv6 =>
    [⟨56, 4, .none⟩, ⟨58, 2, .output 0 8⟩, ⟨60, 4, .input 8 8⟩,
      ⟨62, 2, .input 16 8⟩, ⟨64, 4, .output 16 8⟩, ⟨66, 2, .output 24 8⟩,
      ⟨68, 4, .none⟩, ⟨70, 2, .none⟩]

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
  before := fun s => read s.ctx.entry
  after := fun t => read t
  abi := fun _ s t => NormalReturn s.ctx t

def LinuxExpected : Prop := Quic.Baseline.Equal registered.Requirements

end Quic.ShellAddress.RISCV64
