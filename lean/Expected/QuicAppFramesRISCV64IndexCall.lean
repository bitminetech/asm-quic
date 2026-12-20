import Expected.QuicAppFramesIndexCall
import Expected.QuicAppFramesRISCV64Platform
import Expected.QuicStreamAtRV

noncomputable section
namespace Quic.AppFrames.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Baseline (Region)
open Quic.AppFrames.Registered
open Quic.Put24.Contract (Load Profile)

def indexScope (b : Buffers) (v : Address) (n : Nat) : MemoryAccessType mem_payload → Prop
  | .InstructionFetch _ => ∃ i ∈ StreamAt.RISCV64.offsets,
      let pc := b.child .index + BitVec.ofNat 64 i
      (v = pc ∧ (n = 4 ∨ n = 2)) ∨ (v = pc+2 ∧ n = 2)
  | .Load .Data => (v = tablePtr b ∨ v = indexInput .linuxRV b) ∧ n = 8
  | _ => False

structure IndexImage (a : Invocation) where
  text : IndexRegion .linuxRV a.b
  aligned : (a.b.child .index).toNat % 4 = 0
  executable : ∀ v, (indexText .linuxRV a.b).Contains v → a.executable v
  protectedBytes : Nat → Prop
  reserve : ∀ i < 8, ¬ protectedBytes (a.physical (indexOutput .linuxRV a.b) + BitVec.ofNat 64 i).toNat
  stable : ∀ s, PlatformFrame a s → StableOrdinaryRAM s (mapping a s) protectedBytes (indexScope a.b)
  words : ∀ s, PlatformFrame a s → StableWordRAM s protectedBytes
  read : ∀ s, PlatformFrame a s → ∀ v, v = tablePtr a.b ∨ v = indexInput .linuxRV a.b →
    OrdinaryRead (mapping a s) s v 8 (.Load .Data)
  image : ∀ s, PlatformFrame a s → ∀ i ∈ StreamAt.RISCV64.offsets,
    InitialFetchGranules (mapping a s) s (a.b.child .index + BitVec.ofNat 64 i)
      (StreamAt.RISCV64.imageHalf i) (StreamAt.RISCV64.imageHalf (i+2))

def indexRun (s t : RAMMachine) := (StreamAt.RISCV64.retireSteps 8).run s = .ok true t

def indexChildren (a : Invocation) (rest : Children RAMMachine) :=
  withIndex rest indexRun fun s t es =>
    let d := a.calls (indexSite .linuxRV)
    ∃ c : StreamAt.RISCV64.Context, c.p.entry = s ∧ c.mapping = mapping a s ∧
      c.p.physical = a.physical (indexOutput .linuxRV a.b) ∧
      StreamAt.RISCV64.Entry d ⟨c,s⟩ ∧
      StreamAt.RISCV64.registered.fetched d ⟨c,s⟩ es ⟨c,t⟩ ∧
      StreamAt.Registered.Footprint .linuxRV (StreamAt.RISCV64.registered.publicKey d ⟨c,s⟩)

end Quic.AppFrames.RISCV64
