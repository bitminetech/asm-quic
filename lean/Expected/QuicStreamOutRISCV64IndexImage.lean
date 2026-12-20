import Expected.QuicStreamOutIndexCall
import Expected.QuicStreamOutRISCV64Platform
import Expected.QuicStreamIndexRV

noncomputable section
namespace Quic.StreamOut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamOut.Registered

def indexKeep (a : Invocation) (i : Nat) : Prop :=
  ∀ j < 8, i ≠ (a.physical (indexOutput .linuxRV a.b) + BitVec.ofNat 64 j).toNat

def indexScope (b : Buffers) (v : Address) (n : Nat)
    (access : MemoryAccessType mem_payload) : Prop :=
  (access = .InstructionFetch () ∧ ∃ off ∈ StreamIndex.RISCV64.offsets,
    let pc := b.child .index + BitVec.ofNat 64 off
    (v = pc ∧ (n = 4 ∨ n = 2)) ∨ (v = pc + 2 ∧ n = 2)) ∨
  (access = .Load .Data ∧ n = 8 ∧ (v = tablePtr b ∨ v = indexInput .linuxRV b))

structure IndexImage (a : Invocation) : Prop where
  region : IndexRegion .linuxRV a.b
  aligned : (a.b.child .index).toNat % 4 = 0
  executable : ∀ i < 28, a.executable (a.b.child .index + BitVec.ofNat 64 i)
  platform : ∀ s, PlatformFrame a s → StableOrdinaryRAM s (mapping a s) (indexKeep a) (indexScope a.b)
  words : ∀ s, PlatformFrame a s → StableWordRAM s (indexKeep a)
  code : ∀ s, PlatformFrame a s → ∀ off ∈ StreamIndex.RISCV64.offsets,
    let pc := a.b.child .index + BitVec.ofNat 64 off
    InitialFetchGranules (mapping a s) s pc
      (StreamIndex.RISCV64.imageHalf off) (StreamIndex.RISCV64.imageHalf (off+2))

def indexGrant (a : Invocation) (s : RAMMachine) : Prop :=
  ∃ c : StreamIndex.RISCV64.Context, c.mapping = mapping a s ∧
    c.p.physical = a.physical (indexOutput .linuxRV a.b) ∧
    StreamIndex.RISCV64.Entry (a.calls (indexSite .linuxRV)) ⟨c,s⟩

def indexRun (_ : Invocation) (s : RAMMachine) (log : List StreamIndex.Registered.TraceEvent)
    (t : RAMMachine) : Prop :=
  (StreamIndex.RISCV64.retireSteps 10).run s = .ok true t ∧
    ∃ c : StreamIndex.RISCV64.Context, log = StreamIndex.RISCV64.events ⟨c,s⟩

def indexChild (a : Invocation) (rest : Children RAMMachine) : Children RAMMachine :=
  withIndex rest (indexRun a) (indexGrant a)

end Quic.StreamOut.RISCV64
