import Proofs.QuicHeapFreeX86Unlink

namespace Quic.HeapFree.X86_64

open X86 Quic.Baseline Registered
open Quic.HeapAlloc (Bytes Heap Block Write)

def backedgeTrace (p : Buffers) (start buddy : Nat) : List Event :=
  [writeEvent p 140 (start+buddy+4) 4, plain p 148, plain p 151, plain p 155, plain p 158]

theorem merge_backedge {p : Buffers} {m : Bytes} {heap : Heap m p.extent}
    {s : Cpu} {offset order : Nat}
    (cpu : ProbeCPU p heap s 140 offset order) (live : Live p s) (canon : Canonical p)
    (l : Leases p image.length 8)
    (fit : heap.start+buddyOffset offset order+4+4 ≤ p.extent)
    (offFit : offset < 2^64) (buddyFit : buddyOffset offset order < 2^64) :
    let buddy := buddyOffset offset order
    ∃ t, Steps p.entry (backedgeTrace p heap.start buddy) s t ∧
      LoopCPU p heap t 66 (min offset buddy) (order+1) ∧ Live p t ∧
      bytes t.mem = absoluteWrites p [⟨heap.start+buddy+4, 4, 0⟩] (bytes s.mem) ∧ Frame s t := by
  dsimp only
  let buddy := buddyOffset offset order
  let u := retire p.entry s 140
  let v := retire p.entry u 148
  let w := atPC p.entry 155 (write v .rdx (BitVec.ofNat 64 (min offset buddy)))
  let x := retire p.entry w 155
  let t := retire p.entry x 158
  have address : s.regs.r11+4 = ptr p (heap.start+buddy+4) := by
    rw [cpu.buddyAddr]
    exact ptr_add p (heap.start+buddy) 4
  have effect : u.mem = s.mem.writeSize .d (ptr p (heap.start+buddy+4)) 0 := by
    change s.mem.writeSize .d (s.regs.r11+4) 0 = _
    rw [address]
  have obs : observe p.entry 140 s = writeEvent p 140 (heap.start+buddy+4) 4 := by
    change (⟨addr p.entry 140, width 140, [(.write, s.regs.r11+4, 4)]⟩ : Event) = _
    rw [address]
    rfl
  have flag : v.flags.cf = decide (buddy < offset) := by
    change (cmp u .q s.regs.rax s.regs.rdx).flags.cf = _
    rw [comparison_carry, cpu.buddyWord, cpu.offset, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt buddyFit, Nat.mod_eq_of_lt offFit]
  have choose : retire p.entry v 151 = w := by
    change atPC p.entry 155 (if v.flags.cf then write v .rdx v.regs.rax else v) = _
    by_cases less : buddy < offset
    · have bv : v.regs.rax = BitVec.ofNat 64 buddy := cpu.buddyWord
      simp [flag, less, w, bv, Nat.min_eq_right (Nat.le_of_lt less)]
    · have same : v.regs.set .rdx v.regs.rdx = v.regs := by
        cases v.regs <;> rfl
      have off : v.regs.rdx = BitVec.ofNat 64 offset := cpu.offset
      have no : ¬ buddy < offset := less
      have le : offset ≤ buddy := by omega
      simp only [flag, decide_eq_false no, Bool.false_eq_true, if_false, w, Nat.min_eq_left le, ← off, write, same]
  have a := advance_write (off := 140) (sz := .d) (value := 0) (by decide) live cpu.pc canon
    (by decide) l fit (by decide) (by decide) (by decide) effect obs
  have b := advance_no_store (off := 148) (by decide) a.2.1 rfl canon (by decide) rfl
  have c := advance_no_store (off := 151) (by decide) b.2.1 rfl canon (by decide) (by
    change (atPC p.entry 155 (if v.flags.cf then write v .rdx v.regs.rax else v)).mem = v.mem
    split <;> rfl)
  rw [choose] at c
  have d := advance_no_store (off := 155) (by decide) c.2.1 rfl canon (by decide) rfl
  have e := advance_no_store (off := 158) (by decide) d.2.1 rfl canon (by decide) rfl
  refine ⟨t, steps_append a.1 (steps_append b.1 (steps_append c.1 (steps_append d.1 e.1))),
    ⟨rfl, cpu.heapBase, cpu.headBase, rfl, ?_, cpu.top⟩, e.2.1, a.2.2.2,
    a.2.2.1.trans <| b.2.2.trans <| c.2.2.trans <| d.2.2.trans e.2.2⟩
  change s.regs.r9+1 = BitVec.ofNat 64 (order+1)
  rw [cpu.order, BitVec.ofNat_add]
  rfl

def mergeTrace (p : Buffers) (start offset order : Nat) (pair : Option Nat × Option Nat) : List Event :=
  linkReads p start (buddyOffset offset order) ++ prevTrace p start order pair.1 ++
    nextTrace p start pair.2 ++ backedgeTrace p start (buddyOffset offset order)

theorem merge_round {p : Buffers} {m : Bytes} {heap : Heap m p.extent}
    {s : Cpu} {offset order : Nat} {anchor : Block} {history : List Merge}
    (cpu : ProbeCPU p heap s 104 offset order) (live : Live p s) (canon : Canonical p)
    (l : Leases p image.length 8) (h : History heap anchor offset order history)
    (view : stateBytes (bytes s.mem) p = applyWrites (prefixWrites heap anchor history) m)
    (member : ⟨buddyOffset offset order, order, true⟩ ∈ heap.blocks)
    (offFit : offset < 2^64) (buddyFit : buddyOffset offset order < 2^64) :
    let buddy := buddyOffset offset order
    let pair := neighbors (heap.freeList order) buddy
    ∃ t, Steps p.entry (mergeTrace p heap.start offset order pair) s t ∧
      LoopCPU p heap t 66 (min offset buddy) (order+1) ∧ Live p t ∧
      bytes t.mem = absoluteWrites p (unlink heap.start order (heap.freeList order) buddy) (bytes s.mem) ∧
      Frame s t := by
  dsimp only
  obtain ⟨a, sa, cpuA, memA, liveA, frameA⟩ := buddy_links cpu live canon l h view member
  obtain ⟨b, sb, cpuB, liveB, memB, frameB⟩ := unlink_previous cpuA liveA canon l member
  obtain ⟨c, sc, cpuC, liveC, memC, frameC⟩ := unlink_next cpuB liveB canon l
  have fit : heap.start+buddyOffset offset order+4+4 ≤ p.extent := by
    have bound := (block_bounds heap member).2
    change heap.start+buddyOffset offset order+24 ≤ p.extent at bound
    omega
  obtain ⟨t, st, cpuT, liveT, memT, frameT⟩ := merge_backedge cpuC liveC canon l fit offFit buddyFit
  refine ⟨t, steps_append (steps_append (steps_append sa sb) sc) st, cpuT, liveT, ?_,
    frameA.trans (frameB.trans (frameC.trans frameT))⟩
  rw [memT, memC, memB, memA, ← absolute_append, ← absolute_append]
  rfl

end Quic.HeapFree.X86_64
