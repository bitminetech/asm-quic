import Expected.QuicFrameCloseRISCV64Platform

noncomputable section
namespace Quic.FrameClose.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.FrameClose.Registered


open Quic.RISCV64.WordRAM
open Quic.Lookup (atByte)

/-- Stable mappings for the decoder. Its input and code lie in the preserved
    physical footprint. No initial value of the private output is fixed. -/
def Preserved (a : Invocation) (s : RAMMachine) :=
  (∀ r, ¬ platformReg r → a.initial.regs.get? r = s.regs.get? r) ∧
  ∀ i, a.footprint i → a.initial.mem[i]? = s.mem[i]?

def decoderMap (a : Invocation) (s : RAMMachine) : LinuxMapping :=
  ⟨mappedRead a.physical s, Executable .linuxRV a.b, Readable .linuxRV a.b⟩

structure DecoderLease (a : Invocation) : Prop where
  bytes : readsImage (mappedRead a.physical a.initial) a.b.decoder (V3.Linked.text .linuxRV)
  packet : ∀ v, a.b.wire.Contains v → a.footprint (a.physical v).toNat
  controls : ∀ s, Preserved a s →
    s.regs.get? .misa = some 0x800000000014112d#64 ∧
    s.regs.get? .senvcfg = some 0#64 ∧ s.regs.get? .menvcfg = some 0#64 ∧
    s.regs.get? .cur_privilege = some .User ∧
    (currentlyEnabled .Ext_Zca).run s = .ok true s ∧
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  fetch : ∀ s, Preserved a s → ∀ off ∈ V3.Linked.offsets .linuxRV,
    InitialFetchGranules (decoderMap a s) s (atByte a.b.decoder off)
      (V3.RVBody.halfword off) (V3.RVBody.halfword (off+2))
  read : ∀ s, Preserved a s → ∀ v n,
    (n = 1 ∧ a.b.wire.Contains v) ∨ (n = 8 ∧ v.toNat % 8 = 0 ∧ inside a.b.input v 8) →
    OrdinaryRead (decoderMap a s) s v n (.Load .Data) ∧
    (transform_effective_address (.Virtaddr v) (.Load .Data)).run s = .ok (.Virtaddr v) s ∧
    (split_on_page_boundary v n).run s = .ok (n, 0) s
  store : ∀ s, Preserved a s → ∀ v, canWrite a.b v 8 → inside (a.b.scratch .linuxRV) v 8 →
    OrdinaryWordWrite s v (a.physical v)

end Quic.FrameClose.RISCV64
