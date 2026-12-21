import Expected.QuicFramesOutMark
import Expected.QuicFramesOutRISCV64Platform
import Expected.QuicElicitRVBaseline

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Baseline (Region)
open Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)

def markFetch (b : Buffers) (v : Address) (n : Nat) : MemoryAccessType mem_payload → Prop
  | .InstructionFetch _ => ∃ i ∈ Elicit.RISCV64.offsets,
      let pc := b.child .mark + BitVec.ofNat 64 i
      (v = pc ∧ (n = 4 ∨ n = 2)) ∨ (v = pc+2 ∧ n = 2)
  | _ => False

structure MarkImage (a : Invocation) : Prop where
  text : MarkText .linuxRV a.b
  aligned : (a.b.child .mark).toNat % 4 = 0
  executable : ∀ v, (markCode .linuxRV a.b).Contains v → a.executable v
  flags : (Region.mk (a.physical (a.b.packet+40)) 8).Valid
  stable : ∀ s, PlatformFrame a s → StableOrdinaryRAM s (mapping a s) a.footprint (markFetch a.b)
  words : ∀ s, PlatformFrame a s → StableWordRAM s a.footprint
  image : ∀ s, PlatformFrame a s → ∀ i ∈ Elicit.RISCV64.offsets,
    InitialFetchGranules (mapping a s) s (a.b.child .mark + BitVec.ofNat 64 i)
      (Elicit.RISCV64.imageHalf i) (Elicit.RISCV64.highHalf (mapping a s) (a.b.child .mark) i)

def markRun (s t : RAMMachine) := (Elicit.RISCV64.retireSteps 5).run s = .ok true t

def markChildren (a : Invocation) (rest : Children RAMMachine) :=
  withMark rest markRun fun s t es =>
    ∃ k : GateUse,
    let d := a.calls (markSite .linuxRV k)
    ∃ c : Elicit.RISCV64.Context, c.p.entry = s ∧ c.mapping = mapping a s ∧
      c.p.physical = a.physical (a.b.packet+40) ∧
      Elicit.RISCV64.LoadedEntry d ⟨c,s⟩ ∧
      Elicit.RISCV64.registered.fetched d ⟨c,s⟩ es ⟨c,t⟩ ∧
      Elicit.Registered.Footprint .linuxRV (Elicit.RISCV64.registered.publicKey d ⟨c,s⟩)

end Quic.FramesOut.RISCV64
