import Expected.QuicFrameAckSingleSlots
import Init.Data.BitVec.Bitblast
import Requirements.QuicVgetRISCV64

noncomputable section
namespace Quic.FrameAck.RISCV64.Decoder
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Vget Quic.Vget.RISCV64
open Quic.FrameAck.Registered
/-- Fetch, translation and physical memory obligations at a nested call. -/
structure Environment (c : Quic.Vget.RISCV64.Context) : Prop where
  platform : StableOrdinaryRAM c.initial c.mapping c.footprint c.scope
  wordRAM : StableWordRAM c.initial c.footprint
  codeScope : ∀ i ∈ Quic.Vget.RISCV64.sites,
    c.scope (relativeAddress c.base i) 4 (.InstructionFetch ()) ∧
    c.scope (relativeAddress c.base i) 2 (.InstructionFetch ()) ∧
    c.scope (relativeAddress c.base i + 2) 2 (.InstructionFetch ())
  baseAligned : c.base.toNat % 2 = 0
  targetAligned : Sail.BitVec.access c.target 0 = 0#1
  codeRegion : (Quic.Baseline.Region.mk c.base imageBytes.length).Valid
  physicalRegion : (Quic.Baseline.Region.mk c.physical 16).Valid
  outputUnprotected : ∀ i < 16, ¬ c.footprint (c.physical + BitVec.ofNat 64 i).toNat
  misa : c.initial.regs.get? .misa = some 0x800000000014112d#64
  supervisor : c.initial.regs.get? .senvcfg = some 0#64
  machine : c.initial.regs.get? .menvcfg = some 0#64
  privilege : c.initial.regs.get? .cur_privilege = some .User
  statusReg : c.initial.regs.get? .mstatus = some c.status
  mp : _get_Mstatus_MPRV c.status = 0#1
  modeGrant : (translationMode .User).run c.initial = .ok c.mode c.initial
  unmaskedInput : ∀ i, i < min (available c).toNat 8 →
    (transform_effective_address (.Virtaddr (relativeAddress c.input i)) (.Load .Data)).run c.initial =
      .ok (.Virtaddr (relativeAddress c.input i)) c.initial
  unmaskedCapacity : (transform_effective_address (.Virtaddr c.capacity) (.Load .Data)).run c.initial =
    .ok (.Virtaddr c.capacity) c.initial
  readInput : ∀ i, i < min (available c).toNat 8 →
    OrdinaryRead c.mapping c.initial (relativeAddress c.input i) 1 (.Load .Data)
  readCapacity : OrdinaryRead c.mapping c.initial c.capacity 8 (.Load .Data)
  writeWidth : OrdinaryWordWrite c.initial c.output c.physical
  writeValue : OrdinaryWordWrite c.initial (relativeAddress c.output 8) (relativeAddress c.physical 8)
  fetchAt : ∀ offset ∈ Quic.Vget.RISCV64.sites,
    InitialFetchGranules c.mapping c.initial (c.base + BitVec.ofNat 64 offset)
      (halfword offset) (if offset = 58 then c.upper else halfword (offset + 2))

end Quic.FrameAck.RISCV64.Decoder
