import Proofs.QuicHeapFreeX86Links

namespace Quic.HeapFree.X86_64

open X86 Quic.Baseline Registered
open Quic.HeapAlloc (Bytes Heap Block Write headField link)

def prevTrace (p : Buffers) (start order : Nat) (prev : Option Nat) : List Event :=
  [plain p 112, plain p 116] ++
    match prev with
    | none => [writeEvent p 125 (headField order) 8]
    | some n => [writeEvent p 118 (start+n+8) 8, plain p 123]

def nextTrace (p : Buffers) (start : Nat) (next : Option Nat) : List Event :=
  [plain p 129, plain p 133] ++
    match next with
    | none => []
    | some n => [writeEvent p 135 (start+n+16) 8]

def firstUnlink (start order : Nat) (pair : Option Nat × Option Nat) : Write :=
  ⟨pair.1.elim (headField order) (fun prev => start+prev+8), 8, link pair.2⟩

def secondUnlink (start : Nat) (pair : Option Nat × Option Nat) : List Write :=
  pair.2.toList.map fun next => ⟨start+next+16, 8, link pair.1⟩

theorem after_link {p : Buffers} {m : Bytes} {extent : Nat} {heap : Heap m extent}
    {s t : Cpu} {site target offset order : Nat} (cpu : LinkCPU p heap s site offset order)
    (pc : t.rip = addr p.entry target) (regs : t.regs = s.regs) :
    LinkCPU p heap t target offset order := by
  refine ⟨⟨⟨pc, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;>
    rw [regs]
  all_goals first | exact cpu.heapBase | exact cpu.headBase | exact cpu.offset | exact cpu.order |
    exact cpu.top | exact cpu.buddyWord | exact cpu.buddyAddr | exact cpu.next | exact cpu.prev

theorem head_address (p : Buffers) (order : Nat) :
    ptr p 968 + BitVec.ofNat 64 order * 8 = ptr p (headField order) := by
  rw [show BitVec.ofNat 64 order * 8 = BitVec.ofNat 64 (order*8) from
    (BitVec.ofNat_mul (n := 64) order 8).symm, ptr_add]
  rfl

theorem advance_write {p : Buffers} {s : Cpu} {off d value : Nat} {sz : Size}
    (site : off ∈ sites) (live : Live p s) (pc : s.rip = addr p.entry off) (canon : Canonical p)
    (nonRet : off ≠ 207) (l : Leases p image.length 8)
    (fit : d+sz.bytes ≤ p.extent) (positive : 0 < sz.bytes) (small : sz.bytes ≤ 8)
    (valFit : value < 2^64)
    (effect : (retire p.entry s off).mem = s.mem.writeSize sz (ptr p d) (BitVec.ofNat 64 value))
    (event : observe p.entry off s = writeEvent p off d sz.bytes) :
    let t := retire p.entry s off
    Steps p.entry [writeEvent p off d sz.bytes] s t ∧ Live p t ∧ Frame s t ∧
      bytes t.mem = absoluteWrites p [⟨d, sz.bytes, value⟩] (bytes s.mem) := by
  simpa only [event] using advance_store site live pc canon nonRet l fit positive small valFit effect

set_option maxHeartbeats 4000000 in
theorem unlink_previous {p : Buffers} {m : Bytes} {heap : Heap m p.extent}
    {s : Cpu} {offset order : Nat}
    (cpu : LinkCPU p heap s 112 offset order) (live : Live p s) (canon : Canonical p)
    (l : Leases p image.length 8) (member : ⟨buddyOffset offset order, order, true⟩ ∈ heap.blocks) :
    let pair := neighbors (heap.freeList order) (buddyOffset offset order)
    ∃ t, Steps p.entry (prevTrace p heap.start order pair.1) s t ∧ LinkCPU p heap t 129 offset order ∧
      Live p t ∧ bytes t.mem = absoluteWrites p [firstUnlink heap.start order pair] (bytes s.mem) ∧ Frame s t := by
  dsimp only
  let pair := neighbors (heap.freeList order) (buddyOffset offset order)
  let u := retire p.entry s 112
  let v := retire p.entry u 116
  have prevMember (x : Nat) (eq : pair.1 = some x) : x ∈ heap.freeList order := neighbors_prev eq
  have nextMember (x : Nat) (eq : pair.2 = some x) : x ∈ heap.freeList order := neighbors_next eq
  have sentinel : s.regs.rdi = (-1 : Val) ↔ pair.1 = none :=
    cpu.prev ▸ link_sentinel heap prevMember
  have bound := link_bound heap nextMember
  have fits := unlink_fits heap member (firstUnlink heap.start order pair) (by
    unfold firstUnlink unlink
    exact List.mem_cons_self)
  have a := advance_no_store (off := 112) (by decide) live cpu.pc canon (by decide) rfl
  have b := advance_no_store (off := 116) (by decide) a.2.1 rfl canon (by decide) rfl
  have gate := steps_append a.1 b.1
  have frame := a.2.2.trans b.2.2
  have flag : u.flags.zf = decide (s.regs.rdi = (-1 : Val)) := comparison_zero _ _ _
  cases prev : pair.1 with
  | none =>
    let t := retire p.entry v 125
    have pc : v.rip = addr p.entry 125 := by
      change addr p.entry (if u.flags.zf then 125 else 118) = _
      simp [flag, sentinel.mpr prev]
    have fit : headField order+8 ≤ p.extent := by simpa [firstUnlink, prev] using fits
    have address : v.regs.rsi+v.regs.r9*8 = ptr p (headField order) := by
      change s.regs.rsi+s.regs.r9*8 = _
      rw [cpu.headBase, cpu.order, head_address]
    have obs : observe p.entry 125 v = writeEvent p 125 (headField order) 8 := by
      change (⟨addr p.entry 125, width 125, [(.write, v.regs.rsi+v.regs.r9*8, 8)]⟩ : Event) = _
      rw [address]
      rfl
    have effect : t.mem = v.mem.writeSize .q (ptr p (headField order)) (BitVec.ofNat 64 (link pair.2)) := by
      change v.mem.writeSize .q (v.regs.rsi+v.regs.r9*8) s.regs.rcx = _
      rw [address, cpu.next]
    have c := advance_write (off := 125) (sz := .q) (by decide) b.2.1 pc canon (by decide)
      l fit (by decide) (by decide) bound effect obs
    refine ⟨t, steps_append gate c.1, after_link cpu rfl rfl, c.2.1, ?_, frame.trans c.2.2.1⟩
    change bytes t.mem = absoluteWrites p [firstUnlink heap.start order pair] (bytes s.mem)
    simpa only [firstUnlink, prev, Option.elim_none] using c.2.2.2
  | some n =>
    let q := retire p.entry v 118
    let t := retire p.entry q 123
    have hn : s.regs.rdi ≠ (-1 : Val) := fun h => by simpa [prev] using sentinel.mp h
    have pc : v.rip = addr p.entry 118 := by
      change addr p.entry (if u.flags.zf then 125 else 118) = _
      simp only [flag, decide_eq_false hn, Bool.false_eq_true, if_false]
    have fit : heap.start+n+8+8 ≤ p.extent := by simpa [firstUnlink, prev] using fits
    have address : v.regs.r8+v.regs.rdi+8 = ptr p (heap.start+n+8) := by
      change s.regs.r8+s.regs.rdi+8 = _
      rw [cpu.heapBase, cpu.prev]
      change ptr p heap.start + BitVec.ofNat 64 (link pair.1) + 8 = _
      rw [prev, ptr_add]
      exact ptr_add p (heap.start+n) 8
    have obs : observe p.entry 118 v = writeEvent p 118 (heap.start+n+8) 8 := by
      change (⟨addr p.entry 118, width 118, [(.write, v.regs.r8+v.regs.rdi+8, 8)]⟩ : Event) = _
      rw [address]
      rfl
    have effect : q.mem = v.mem.writeSize .q (ptr p (heap.start+n+8)) (BitVec.ofNat 64 (link pair.2)) := by
      change v.mem.writeSize .q (v.regs.r8+v.regs.rdi+8) s.regs.rcx = _
      rw [address, cpu.next]
    have c := advance_write (off := 118) (sz := .q) (by decide) b.2.1 pc canon (by decide)
      l fit (by decide) (by decide) bound effect obs
    have j := advance_no_store (off := 123) (by decide) c.2.1 rfl canon (by decide) rfl
    refine ⟨t, steps_append gate (steps_append c.1 j.1), after_link cpu rfl rfl,
      j.2.1, ?_, frame.trans (c.2.2.1.trans j.2.2)⟩
    change bytes t.mem = absoluteWrites p [firstUnlink heap.start order pair] (bytes s.mem)
    simpa only [firstUnlink, prev, Option.elim_some] using c.2.2.2

set_option maxHeartbeats 4000000 in
theorem unlink_next {p : Buffers} {m : Bytes} {heap : Heap m p.extent}
    {s : Cpu} {offset order : Nat}
    (cpu : LinkCPU p heap s 129 offset order) (live : Live p s) (canon : Canonical p)
    (l : Leases p image.length 8) :
    let pair := neighbors (heap.freeList order) (buddyOffset offset order)
    ∃ t, Steps p.entry (nextTrace p heap.start pair.2) s t ∧ ProbeCPU p heap t 140 offset order ∧
      Live p t ∧ bytes t.mem = absoluteWrites p (secondUnlink heap.start pair) (bytes s.mem) ∧
      Frame s t := by
  dsimp only
  let pair := neighbors (heap.freeList order) (buddyOffset offset order)
  let u := retire p.entry s 129
  let v := retire p.entry u 133
  have prevMember (x : Nat) (eq : pair.1 = some x) : x ∈ heap.freeList order := neighbors_prev eq
  have nextMember (x : Nat) (eq : pair.2 = some x) : x ∈ heap.freeList order := neighbors_next eq
  have sentinel : s.regs.rcx = (-1 : Val) ↔ pair.2 = none :=
    cpu.next ▸ link_sentinel heap nextMember
  have flag : u.flags.zf = decide (s.regs.rcx = (-1 : Val)) := comparison_zero _ _ _
  have a := advance_no_store (off := 129) (by decide) live cpu.pc canon (by decide) rfl
  have b := advance_no_store (off := 133) (by decide) a.2.1 rfl canon (by decide) rfl
  have gate := steps_append a.1 b.1
  have frame := a.2.2.trans b.2.2
  cases next : pair.2 with
  | none =>
    have pc : v.rip = addr p.entry 140 := by
      change addr p.entry (if u.flags.zf then 140 else 135) = _
      simp [flag, sentinel.mpr next]
    refine ⟨v, gate, (after_link cpu pc rfl).toProbeCPU, b.2.1, ?_, frame⟩
    change bytes v.mem = absoluteWrites p (secondUnlink heap.start pair) (bytes s.mem)
    simp [secondUnlink, next, absoluteWrites, applyWrites]
    rfl
  | some n =>
    let t := retire p.entry v 135
    have hn : s.regs.rcx ≠ (-1 : Val) := fun h => by simpa [next] using sentinel.mp h
    have pc : v.rip = addr p.entry 135 := by
      change addr p.entry (if u.flags.zf then 140 else 135) = _
      simp only [flag, decide_eq_false hn, Bool.false_eq_true, if_false]
    have fit : heap.start+n+16+8 ≤ p.extent :=
      (block_bounds heap ((heap.listed order).2.2 _ (nextMember n next))).2
    have address : v.regs.r8+v.regs.rcx+16 = ptr p (heap.start+n+16) := by
      change s.regs.r8+s.regs.rcx+16 = _
      rw [cpu.heapBase, cpu.next]
      change ptr p heap.start + BitVec.ofNat 64 (link pair.2) + 16 = _
      rw [next, ptr_add]
      exact ptr_add p (heap.start+n) 16
    have obs : observe p.entry 135 v = writeEvent p 135 (heap.start+n+16) 8 := by
      change (⟨addr p.entry 135, width 135, [(.write, v.regs.r8+v.regs.rcx+16, 8)]⟩ : Event) = _
      rw [address]
      rfl
    have effect : t.mem = v.mem.writeSize .q (ptr p (heap.start+n+16)) (BitVec.ofNat 64 (link pair.1)) := by
      change v.mem.writeSize .q (v.regs.r8+v.regs.rcx+16) s.regs.rdi = _
      rw [address, cpu.prev]
    have c := advance_write (off := 135) (sz := .q) (by decide) b.2.1 pc canon (by decide)
      l fit (by decide) (by decide) (link_bound heap prevMember) effect obs
    refine ⟨t, steps_append gate c.1, (after_link (t := t) cpu (target := 140) rfl rfl).toProbeCPU,
      c.2.1, ?_, frame.trans c.2.2.1⟩
    change bytes t.mem = absoluteWrites p (secondUnlink heap.start pair) (bytes s.mem)
    simpa only [secondUnlink, next, Option.toList, List.map_cons, List.map_nil] using c.2.2.2

end Quic.HeapFree.X86_64
