import Models.RISCV64Resident
import Expected.QuicRefAckedRISCV64Child
import Expected.QuicRefAckedChild
import Expected.QuicStreamAckedRISCV64Execution

noncomputable section
namespace Quic.RefAcked.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefAcked.Registered

variable {l : Load .linuxRV}

def stableStack (a : Invocation) (s : RAMMachine) := CallFrame a s ∧
  ∀ v, ¬ ((buffers a).stackWrite .linuxRV).Contains v →
    mappedBytesView a.physical s v.toNat = mappedBytesView a.physical a.initial v.toNat

structure wideFrame (a : Invocation) (s : RAMMachine) : Prop where
  regs : ∀ r, ¬ StreamLoss.RVBody.scratch r → r ∉ StreamLoss.RVBody.saved →
    a.initial.regs.get? r = s.regs.get? r
  ram : ∀ i, a.footprint i → a.initial.mem[i]? = s.mem[i]?
  retains : RetainsRAM a.initial s

variable {root : Load .linuxRV} {d : StreamAcked.Registered.Children root}

structure InsertImages (a : Invocation) (u : RAMMachine)
    (c : StreamAcked.Registered.Buffers) (off : Nat)
    (d : StreamAcked.Registered.Children root) : Prop where
  valid : ∀ b, (StreamAcked.RISCV64.insertCode (d.load (StreamAcked.Registered.addSite b))).Valid
  state : ∀ b, c.ram.Disjoint (StreamAcked.RISCV64.insertCode (d.load (StreamAcked.Registered.addSite b)))
  stack : ∀ b, (c.stackRead .linuxRV).Disjoint (StreamAcked.RISCV64.insertCode (d.load (StreamAcked.Registered.addSite b)))
  separate : ∀ b, (c.code .linuxRV).Disjoint (StreamAcked.RISCV64.insertCode (d.load (StreamAcked.Registered.addSite b)))
  listValid : (Region.mk (a.physical (c.listPtr off)) 104).Valid
  listLinear : ∀ i < 104, a.physical (c.listPtr off + BitVec.ofNat 64 i) =
    a.physical (c.listPtr off) + BitVec.ofNat 64 i
  listCount : ∀ s, CallFrame a s →
    OrdinaryByteWrite s (c.listPtr off) (a.physical (c.listPtr off))
  listWords : ∀ s, CallFrame a s → ∀ i, i+8 ≤ 104 → i % 8 = 0 →
    Quic.RISCV64.WordRAM.OrdinaryWordWrite s (c.listPtr off + BitVec.ofNat 64 i)
      (a.physical (c.listPtr off) + BitVec.ofNat 64 i)
  fetch : ∀ b s, CallFrame a s → ∀ off ∈ RangesAdd.RISCV64.offsets,
    InitialFetchGranules (mapping a s) s
      (RangesAdd.RISCV64.atOffset (d.load (StreamAcked.Registered.addSite b)).actualEntry off)
      (RangesAdd.RISCV64.halfword off) (RangesAdd.RISCV64.halfword (off+2))

structure MoveImages (a : Invocation) (u : RAMMachine)
    (c : StreamAcked.Registered.Buffers) (off : Nat)
    (eng : StreamAcked.Registered.Engines d c) : Prop where
  misa : u.regs.get? .misa = some 0x800000000014112d#64
  supervisor : u.regs.get? .senvcfg = some 0#64
  machine : u.regs.get? .menvcfg = some 0#64
  body : ∀ b, readsImage (mappedRead a.physical u) (d.load (StreamAcked.Registered.moveSite b)).actualEntry
    (StreamAdvance.Registered.fetchImage .linuxRV)
  heap : ∀ i < HeapFree.RISCV64.imageBytes.length,
    mappedRead a.physical u (eng.heap.actualEntry + BitVec.ofNat 64 i) =
      HeapFree.RISCV64.imageBytes[i]!
  remove : ∀ i < RangesRemove.RISCV64.imageBytes.length,
    mappedRead a.physical u (eng.remove.actualEntry + BitVec.ofNat 64 i) =
      RangesRemove.RISCV64.imageBytes[i]!
  protectedText : ∀ b v, let c := StreamAcked.Registered.moveLayout c .linuxRV b
    (c.code .linuxRV).Contains v ∨ (c.callee .linuxRV).Contains v ∨
    (c.removal .linuxRV).Contains v → a.footprint (a.physical v).toNat
  bodyAligned : ∀ b, (d.load (StreamAcked.Registered.moveSite b)).actualEntry.toNat % 4 = 0
  heapAligned : eng.heap.actualEntry.toNat % 4 = 0
  bodyFetch : ∀ b s, CallFrame a s → ∀ off ∈ StreamAdvance.Registered.rvSites,
    InitialFetchGranules (mapping a s) s ((d.load (StreamAcked.Registered.moveSite b)).actualEntry + BitVec.ofNat 64 off)
      (StreamAdvance.RISCV64.halfword off) (StreamAdvance.RISCV64.halfword (off+2))
  heapFetch : ∀ s, CallFrame a s → ∀ off ∈ HeapFree.RISCV64.sites,
    InitialFetchGranules (mapping a s) s (eng.heap.actualEntry + BitVec.ofNat 64 off)
      (HeapFree.RISCV64.halfword off) (HeapFree.RISCV64.halfword (off+2))
  removeFetch : ∀ s, CallFrame a s → ∀ off ∈ RangesRemove.RISCV64.sites,
    InitialFetchGranules (mapping a s) s (eng.remove.actualEntry + BitVec.ofNat 64 off)
      (RangesRemove.RISCV64.halfword off) (RangesRemove.RISCV64.halfword (off+2))

structure LossImages (a : Invocation) (u : RAMMachine)
    (c : StreamAcked.Registered.Buffers) (off : Nat)
    (d : StreamAcked.Registered.Children root) : Prop where
  image : StreamLoss.Registered.Holds (mappedBytesView a.physical u) ((StreamAcked.Registered.lossLayout c .linuxRV off).code .linuxRV)
    (StreamLost.Linked.text .linuxRV)
  protectedText : ∀ v, ((StreamAcked.Registered.lossLayout c .linuxRV off).code .linuxRV).Contains v ∨
    ((StreamAcked.Registered.lossLayout c .linuxRV off).callee .linuxRV).Contains v → a.footprint (a.physical v).toNat
  live : ∀ s, wideFrame a s →
    s.regs.get? .cur_privilege = some .User ∧
    (currentlyEnabled .Ext_Zca).run s = .ok true s ∧
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  translation : ∀ s, wideFrame a s →
    ∃ status mode, s.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
      (translationMode .User).run s = .ok mode s
  loads : ∀ s, wideFrame a s → ∀ v n, canRead (buffers a) v n →
    (translateAddr (.Virtaddr v) (.Load .Data)).run s =
      .ok (.Ok (.Physaddr (a.physical v), .PBMT_PMA, ())) s ∧
    (mem_read (.Load .Data) .PBMT_PMA (.Physaddr (a.physical v)) n false false false).run s =
      .ok (.Ok (mappedBytes (mapping a s) v n)) s ∧
    (transform_effective_address (.Virtaddr v) (.Load .Data)).run s = .ok (.Virtaddr v) s ∧
    (split_on_page_boundary v n).run s = .ok (n, 0) s
  stores : ∀ s, wideFrame a s → ∀ v n, canWrite (buffers a) v n →
    StoreGrant s v (a.physical v) n
  listValid : (Region.mk (a.physical (c.state + BitVec.ofNat 64 off + 128)) 72).Valid
  listLinear : ∀ i < 72, a.physical (c.state + BitVec.ofNat 64 off + 128 + BitVec.ofNat 64 i) =
    a.physical (c.state + BitVec.ofNat 64 off + 128) + BitVec.ofNat 64 i
  listCount : ∀ s, wideFrame a s →
    OrdinaryByteWrite s (c.state + BitVec.ofNat 64 off + 128) (a.physical (c.state + BitVec.ofNat 64 off + 128))
  listWords : ∀ s, wideFrame a s → ∀ i, i+8 ≤ 72 → i % 8 = 0 →
    Quic.RISCV64.WordRAM.OrdinaryWordWrite s (c.state + BitVec.ofNat 64 off + 128 + BitVec.ofNat 64 i)
      (a.physical (c.state + BitVec.ofNat 64 off + 128) + BitVec.ofNat 64 i)
  wrapperFetch : ∀ s, wideFrame a s → ∀ pcOff ∈ StreamLost.Linked.rvOffsets,
    InitialFetchGranules (mapping a s) s (StreamLoss.Registered.Offset (StreamAcked.Registered.lossLayout c .linuxRV off).entry pcOff)
      (StreamLoss.RVBody.halfword pcOff) (StreamLoss.RVBody.halfword (pcOff+2))
  childFetch : ∀ s, wideFrame a s → ∀ pcOff ∈ RangesAdd.RISCV64.offsets,
    InitialFetchGranules (mapping a s) s (StreamLoss.Registered.Offset (StreamAcked.Registered.lossLayout c .linuxRV off).target pcOff)
      (RangesAdd.RISCV64.halfword pcOff) (RangesAdd.RISCV64.halfword (pcOff+2))

structure StreamImages (a : Invocation) (u : RAMMachine)
    (c : StreamAcked.Registered.Buffers) (off : Nat)
    (eng : StreamAcked.Registered.Engines d c) : Prop where
  body : readsImage (mappedRead a.physical u) c.entry (StreamAcked.Registered.image .linuxRV)
  protectedText : ∀ v, (c.code .linuxRV).Contains v → a.footprint (a.physical v).toNat
  fetch : ∀ s, CallFrame a s → ∀ off ∈ StreamAcked.Registered.rvSites,
    InitialFetchGranules (mapping a s) s (c.entry + BitVec.ofNat 64 off)
      (StreamAcked.RISCV64.halfword off) (StreamAcked.RISCV64.halfword (off + 2))
  insert : InsertImages a u c off d
  move : MoveImages a u c off eng
  loss : LossImages a u c off d

/-- The loader supplies fixed text, permissions, and mapping properties for
    arbitrary contents of the caller stack. No data-dependent execution,
    register arguments, or return behaviour is part of this grant. -/
structure StreamEnv (a : Invocation) (calls : Children l)
    (links : StreamAcked.Registered.Children (calls.load .stream)) : Prop where
  code : StreamCode calls (buffers a)
  installed : ∀ u, stableStack a u → ∀ off, off+352 ≤ (buffers a).extent → off % 8 = 0 →
    let c := streamBuffers calls (buffers a)
    ∃ eng : StreamAcked.Registered.Engines links c,
      Nonempty (StreamAcked.Registered.Recovery links c off) ∧ StreamImages a u c off eng

end Quic.RefAcked.RISCV64
