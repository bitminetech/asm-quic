import Expected.QuicOnClientHelloRISCV64OctetDecoder

noncomputable section
namespace Quic.OnClientHello.RISCV64.Octet
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Baseline (Region)
open Quic.OnClientHello.Registered
open Quic.Rd8 (relativeAddress)

/-- Image and RAM stability for the decoder. Its argument values, register
    contents, byte reads, output permission and separation are proved by the caller. -/
structure DecoderResources (a : Invocation) (s : RAMMachine)
    (scope : Address → Nat → MemoryAccessType mem_payload → Prop) : Prop where
  platform : StableOrdinaryRAM s (mapping a s) a.footprint scope
  wordRAM : StableWordRAM s a.footprint
  codeScope : ∀ i ∈ Quic.Rd8.RISCV64.offsets,
    scope (relativeAddress (a.b.child .rd8) i) 4 (.InstructionFetch ()) ∧
    scope (relativeAddress (a.b.child .rd8) i) 2 (.InstructionFetch ()) ∧
    scope (relativeAddress (a.b.child .rd8) i + 2) 2 (.InstructionFetch ())
  code : ∀ i ∈ Quic.Rd8.RISCV64.offsets,
    InitialFetchGranules (mapping a s) s (relativeAddress (a.b.child .rd8) i)
      (Quic.Rd8.RISCV64.halfword i) (Quic.Rd8.RISCV64.highHalf (mapping a s) (a.b.child .rd8) i)
  padding : Quic.Rd8.RISCV64.highHalf (mapping a s) (a.b.child .rd8) 20 = 0x0013
  countScope : scope (a.b.fp .linuxRV + 120) 8 (.Load .Data)
  wireScope : ∀ i < 1, scope (relativeAddress (a.b.fp .linuxRV + 112) i) 1 (.Load .Data)

structure DecoderImage (a : Invocation) : Prop where
  code : (Region.mk (a.b.child .rd8) 24).Valid
  apart : (a.b.stack .linuxRV).Disjoint ⟨a.b.child .rd8,24⟩
  image : ∀ s, PlatformFrame a s → ∃ scope, DecoderResources a s scope

end Quic.OnClientHello.RISCV64.Octet
