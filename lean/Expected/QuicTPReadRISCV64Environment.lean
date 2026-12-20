import Expected.QuicTPReadGrants
import Expected.QuicTPReadRISCV64ABI
import Expected.QuicTPReadRISCV64Varint
import Expected.QuicTPReadRISCV64CID
import Expected.QuicTPReadRISCV64Copy

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (mappedBytesView)
open Quic.Baseline (Region Equal Address)
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (inside)
open Quic.TPRead.Registered
open Quic.Vget (relativeAddress)


namespace Decoder
open Quic.Vget Quic.Vget.RISCV64

/-- Fetch, translation and physical memory obligations at a nested call. -/
structure Resources (c : Quic.Vget.RISCV64.Context) : Prop where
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
      (Quic.Vget.RISCV64.halfword offset) (if offset = 58 then c.upper else Quic.Vget.RISCV64.halfword (offset + 2))

end Decoder

structure DecoderImage (a : Invocation) : Prop where
  apart : (a.b.stack .linuxRV).Disjoint ⟨a.b.child .varint,Quic.Vget.RISCV64.imageBytes.length⟩
  padded : (Region.mk (a.b.child .varint) (Quic.Vget.RISCV64.imageBytes.length + 2)).Valid
  separate : (a.b.stack .linuxRV).Disjoint ⟨a.b.child .varint,Quic.Vget.RISCV64.imageBytes.length + 2⟩
  contiguous : ∀ i < 16, a.physical (relativeAddress (a.b.fp .linuxRV + 112 + 16) i) =
    relativeAddress (a.physical (a.b.fp .linuxRV + 112 + 16)) i
  available : ∀ off ∈ [134,218,376], ∀ s, PlatformFrame a s →
    ∃ scope status mode,
      Decoder.Resources {
        mapping := mapping a s
        footprint := a.footprint
        scope := scope
        initial := s
        base := a.b.child .varint
        input := a.b.fp .linuxRV + 112
        capacity := a.b.fp .linuxRV + 112 + 8
        output := a.b.fp .linuxRV + 112 + 16
        physical := a.physical (a.b.fp .linuxRV + 112 + 16)
        target := a.b.entry + BitVec.ofNat 64 off
        stack := a.b.fp .linuxRV
        upper := 0x0013
        status := status
        mode := mode } ∧
      ∀ v n, inside (a.b.scratch .linuxRV) v n → 0 < n → n ≤ 8 → scope v n (.Load .Data)

def comparisonArgs (b : Buffers) (site : Nat × Nat) : Quic.CidIs.RISCV64.Public :=
  ⟨b.child .cid,cidTail b,b.fp .linuxRV + 112,b.fp .linuxRV + 160,
    Quic.Equal.address b.connection site.1,b.fp .linuxRV + 168,
    b.stackBase .linuxRV,b.entry + BitVec.ofNat 64 site.2⟩

def comparisons : List (Nat × Nat) := [(232,600),(264,772),(296,860)]

structure Comparison (a : Invocation) : Prop where
  code : ∀ k ∈ comparisons, ComparisonImage .linuxRV a.b (cidTail a.b) (a.b.entry + BitVec.ofNat 64 k.2)
  image : ∀ s, PlatformFrame a s → ∀ i : Quic.CidIs.RISCV64.Site,
    InitialFetchGranules (mapping a s) s (Quic.Equal.address (a.b.child .cid) i.off) i.lo i.hi
  tail : ∀ s, PlatformFrame a s → ∀ i ∈ Quic.Equal.RISCV64.sites,
    InitialFetchGranules (mapping a s) s (Quic.Equal.address (cidTail a.b) i)
      (Quic.Equal.RISCV64.halfword i) (Quic.Equal.RISCV64.halfword (i+2))
  stable : ∀ s, PlatformFrame a s → ∀ k ∈ comparisons,
    StableOrdinaryRAM s (mapping a s) (cidFootprint a) (Quic.CidIs.RISCV64.scope (comparisonArgs a.b k))
  words : ∀ s, PlatformFrame a s → StableWordRAM s (cidFootprint a)
  tailRAM : ∀ s, PlatformFrame a s → ∀ k ∈ comparisons,
    let args := comparisonArgs a.b k
    Quic.CidIs.RISCV64.compares args (mapping a s) →
    ∀ t, ProtectedFrame (cidFootprint a) s t →
      StableOrdinaryRAM t (mapping a s) (cidFootprint a)
        (Quic.Equal.RISCV64.scope (args.equalKey (mapping a s))) ∧
      StableWordRAM t (cidFootprint a)

open Quic.Copy.RISCV64 (EntryInput EntryReady LoopGrants DestinationPlacement)

structure TokenImage (a : Invocation) : Prop where
  code : CopyCode .linuxRV a.b (a.b.entry + 656)
  access : ∀ s cur, PlatformFrame a s →
    s.regs.get? .PC = some (a.b.child .copy) →
    s.regs.get? .x1 = some (a.b.entry + 656) →
    s.regs.get? .x2 = some (a.b.fp .linuxRV) →
    s.regs.get? .x10 = some (a.b.fp .linuxRV + 248) →
    s.regs.get? .x11 = some cur →
    s.regs.get? .x12 = some (a.b.fp .linuxRV + 160) →
    mappedBytes (mapping a s) (a.b.fp .linuxRV + 160) 8 = 16 →
    ((a.b.fp .linuxRV + 248 ||| cur) &&& 7) = 0 →
    inside a.b.input cur 16 →
    let p : EntryInput := ⟨a.b.child .copy,a.b.fp .linuxRV + 248,cur,a.b.fp .linuxRV + 160,s⟩
    let map := mapping a s
    EntryReady p map ∧ LoopGrants map a.physical (p.start map a.physical) p.eight (a.b.entry + 656) ∧
      DestinationPlacement p map a.physical

structure Admitted (l : Load .linuxRV) (a : Invocation) : Prop where
  loaded : Loaded l a
  decoder : DecoderImage a
  comparison : Comparison a
  token : TokenImage a

end Quic.TPRead.RISCV64
