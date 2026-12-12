import Proofs.QuicHeapFreeX86Probe
import Proofs.QuicHeapFreeLinks

namespace Quic.HeapFree.X86_64

open X86 Quic.Baseline Registered
open Quic.HeapAlloc (Bytes Heap Block link)

def linkReads (p : Buffers) (start buddy : Nat) : List Event :=
  [readEvent p 104 (start+buddy+8) 8, readEvent p 108 (start+buddy+16) 8]

structure LinkCPU {m : Bytes} {extent : Nat} (p : Buffers) (heap : Heap m extent)
    (s : Cpu) (site blockOffset blockOrder : Nat) : Prop extends
    ProbeCPU p heap s site blockOffset blockOrder where
  next : s.regs.rcx = BitVec.ofNat 64 (link (neighbors (heap.freeList blockOrder) (buddyOffset blockOffset blockOrder)).2)
  prev : s.regs.rdi = BitVec.ofNat 64 (link (neighbors (heap.freeList blockOrder) (buddyOffset blockOffset blockOrder)).1)

theorem buddy_links {p : Buffers} {m : Bytes} {heap : Heap m p.extent}
    {s : Cpu} {offset order : Nat} {anchor : Block} {history : List Merge}
    (cpu : ProbeCPU p heap s 104 offset order) (live : Live p s) (canon : Canonical p)
    (l : Leases p image.length 8) (h : History heap anchor offset order history)
    (view : stateBytes (bytes s.mem) p = applyWrites (prefixWrites heap anchor history) m)
    (member : ⟨buddyOffset offset order, order, true⟩ ∈ heap.blocks) :
    ∃ t, Steps p.entry (linkReads p heap.start (buddyOffset offset order)) s t ∧
      LinkCPU p heap t 112 offset order ∧ t.mem = s.mem ∧ Live p t ∧ Frame s t := by
  let buddy := buddyOffset offset order
  let pair := neighbors (heap.freeList order) buddy
  let u := retire p.entry s 104
  let t := retire p.entry u 108
  have fits := (block_bounds heap member).2
  change heap.start+buddy+24 ≤ p.extent at fits
  have addr8 : s.regs.r11+8 = ptr p (heap.start+buddy+8) := by
    rw [cpu.buddyAddr]
    exact ptr_add p (heap.start+buddy) 8
  have addr16 : (retire p.entry s 104).regs.r11+16 = ptr p (heap.start+buddy+16) := by
    change s.regs.r11+16 = _
    rw [cpu.buddyAddr]
    exact ptr_add p (heap.start+buddy) 16
  have pairs := link_neighbors heap member
  have reads (field : Nat) (lo : 8 ≤ field) (hi : field+8 ≤ 24) :
      (s.mem.readSize .q (ptr p (heap.start+buddy+field))).toNat =
        Quic.HeapAlloc.readLE m (heap.start+buddy+field) 8 := by
    rw [state64 l (by omega), view, history_links h member rfl field lo hi]
  have nextWord : t.regs.rcx = BitVec.ofNat 64 (link pair.2) := by
    change s.mem.readSize .q (s.regs.r11+8) = _
    rw [addr8]
    exact word_nat ((reads 8 (by decide) (by decide)).trans pairs.1)
  have prevWord : t.regs.rdi = BitVec.ofNat 64 (link pair.1) := by
    change s.mem.readSize .q ((retire p.entry s 104).regs.r11+16) = _
    rw [addr16]
    exact word_nat ((reads 16 (by decide) (by decide)).trans pairs.2)
  have a := advance_no_store (off := 104) (by decide) live cpu.pc canon (by decide) rfl
  have b := advance_no_store (off := 108) (by decide) a.2.1 rfl canon (by decide) rfl
  refine ⟨t, ?_, ⟨⟨⟨rfl, cpu.heapBase, cpu.headBase, cpu.offset, cpu.order, cpu.top⟩,
    cpu.buddyWord, cpu.buddyAddr⟩, nextWord, prevWord⟩, rfl, b.2.1, a.2.2.trans b.2.2⟩
  have steps := steps_append a.1 b.1
  simpa only [observe, linkReads, readEvent, addr8, addr16, List.cons_append, List.nil_append] using steps

theorem link_bound {m : Bytes} {extent : Nat} (heap : Heap m extent)
    {order : Nat} {n : Option Nat} (member : ∀ x, n = some x → x ∈ heap.freeList order) :
    link n < 2^64 := by
  cases n with
  | none => decide
  | some x =>
    have block := (heap.listed order).2.2 x (member x rfl)
    have bounds := (heap.headers _ block).2.2.2.1
    have size := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr heap.maximum
    change x < 2^64
    have pos := blockBytes_pos order
    simp only [Quic.HeapAlloc.blockBytes] at pos bounds
    omega

theorem link_sentinel {m : Bytes} {extent : Nat} (heap : Heap m extent)
    {order : Nat} {n : Option Nat} (member : ∀ x, n = some x → x ∈ heap.freeList order) :
    BitVec.ofNat 64 (link n) = (-1 : Val) ↔ n = none := by
  have bound := link_bound heap member
  cases n with
  | none => decide
  | some x =>
    have block := (heap.listed order).2.2 x (member x rfl)
    have bounds := (heap.headers _ block).2.2.2.1
    have size := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr heap.maximum
    change x < 2^64 at bound
    constructor
    · intro eq
      have eqNat := congrArg BitVec.toNat eq
      change (BitVec.ofNat 64 x).toNat = 0xffffffffffffffff at eqNat
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound] at eqNat
      simp only [Quic.HeapAlloc.blockBytes] at bounds
      have pos := blockBytes_pos order
      simp only [Quic.HeapAlloc.blockBytes] at pos
      omega
    · intro eq
      cases eq

end Quic.HeapFree.X86_64
