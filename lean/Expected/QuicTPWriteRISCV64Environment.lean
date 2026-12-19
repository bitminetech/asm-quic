import Expected.QuicTPWriteRISCV64Children

noncomputable section
namespace Quic.TPWrite.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView)
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load)
open Quic.TPWrite.Registered
open Quic.TPInt.RISCV64.RegisteredTarget (body width writer)

def frameBase (b : Buffers) := b.stackBase .linuxRV
def temp (b : Buffers) (n : Nat) := frameBase b + BitVec.ofNat 64 n

def leafScope (pc : Address) (sites : List Nat) (args : List Address)
    (v : Address) (n : Nat) : MemoryAccessType mem_payload → Prop
  | .InstructionFetch _ => ∃ i ∈ sites,
      let x := pc + BitVec.ofNat 64 i
      (v = x ∧ (n = 4 ∨ n = 2)) ∨ (v = x + 2 ∧ n = 2)
  | .Load .Data => v ∈ args ∧ n = 8
  | _ => False

def lengthScope (b : Buffers) := leafScope (widthCode b).base Vlen.RISCV64.sites [b.work .linuxRV + 8]
def encodeScope (b : Buffers) := leafScope (writerCode b).base Vput.RISCV64.sites [temp b 144,temp b 152]

def exceptSlot (a : Invocation) (off n : Nat) (i : Nat) : Prop :=
  ∀ j < n, (a.physical (temp a.b off) + BitVec.ofNat 64 j).toNat ≠ i

/-- Platform obligations for the three linked routines. All grant transport
    starts at an invocation state with unchanged translation data. The two
    helpers may overwrite only their own designated physical output slots. -/
structure Environment (a : Invocation) : Prop where
  slide : Relocation a.caller
  mapped : ∀ l : TPInt.Registered.Load .linuxRV, l.slide = a.caller.slide →
    ∀ pair ∈ TPInt.Registered.ranges l body width writer,
      let r : Region := ⟨pair.1,pair.2.length⟩
      r.Disjoint (a.b.scratch .linuxRV) ∧
      TPInt.Registered.Loaded (mappedRead a.physical a.initial) (exec a) pair.1 pair.2 ∧
      ∀ v, r.Contains v → ¬ Writable .linuxRV a.b v
  code : ∀ v, exec a v → a.footprint (a.physical v).toNat ∧
    (a.initial.mem[(a.physical v).toNat]?).isSome
  separated : ∀ r ∈ [integerCode a.b, widthCode a.b, writerCode a.b],
    r.Valid ∧ r.Disjoint (a.b.scratch .linuxRV)
  aligned : (a.b.child .integer).toNat % 4 = 0
  contiguous : ∀ i < 16, a.physical (temp a.b 160 + BitVec.ofNat 64 i) =
    a.physical (temp a.b 160) + BitVec.ofNat 64 i
  lengthOutput : (Region.mk (a.physical (temp a.b 136)) 8).Valid
  encodeOutput : (Region.mk (a.physical (temp a.b 160)) 16).Valid
  lengthRAM : ∀ s, PlatformFrame a s →
    StableOrdinaryRAM s (mapping a s) (exceptSlot a 136 8) (lengthScope a.b) ∧
    StableWordRAM s (exceptSlot a 136 8)
  encodeRAM : ∀ s, PlatformFrame a s →
    StableOrdinaryRAM s (mapping a s) (exceptSlot a 160 16) (encodeScope a.b) ∧
    StableWordRAM s (exceptSlot a 160 16)
  bodyFetch : ∀ s, PlatformFrame a s → ∀ off < 368, off % 2 = 0 →
    InitialFetchGranules (mapping a s) s (a.b.child .integer + BitVec.ofNat 64 off)
      (TPInt.RISCV64.halfword off) (TPInt.RISCV64.halfword (off+2))
  lengthFetch : ∀ s, PlatformFrame a s → ∀ off ∈ Vlen.RISCV64.sites,
    InitialFetchGranules (mapping a s) s ((widthCode a.b).base + BitVec.ofNat 64 off)
      (Vlen.RISCV64.halfword off) (if off = 46 then 0 else Vlen.RISCV64.halfword (off+2))
  encodeFetch : ∀ s, PlatformFrame a s → ∀ off ∈ Vput.RISCV64.sites,
    InitialFetchGranules (mapping a s) s ((writerCode a.b).base + BitVec.ofNat 64 off)
      (Vput.RISCV64.halfword off) (if off = 80 then 1 else Vput.RISCV64.halfword (off+2))

structure Guest where
  call : Invocation
  env : Environment call
  job : Input

def Admitted (l : Load .linuxRV) (g : Guest) :=
  Loaded l g.call ∧ Inputs g.call.b (mappedBytesView g.call.physical g.call.initial) g.job

end Quic.TPWrite.RISCV64
