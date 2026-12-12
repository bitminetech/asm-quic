import Proofs.QuicHeapFreeX86Merge

namespace Quic.HeapFree.X86_64

open X86 Quic.Baseline Registered
open Quic.HeapAlloc (Bytes Heap Block Write headField link noBlock)

def headerTrace (p : Buffers) (d : Nat) : List Event :=
  [plain p 160, writeEvent p 164 d 4, writeEvent p 167 (d+4) 4]

def linkTrace (p : Buffers) (d order : Nat) : List Event :=
  [readEvent p 174 (headField order) 8, writeEvent p 178 (d+8) 8, writeEvent p 182 (d+16) 8]

def tailTrace (p : Buffers) (start order : Nat) (head : Option Nat) : List Event :=
  [plain p 190, plain p 194] ++
    (head.toList.map fun n => writeEvent p 196 (start+n+16) 8) ++
    [writeEvent p 201 (headField order) 8]

def returnTrace (p : Buffers) : List Event :=
  [plain p 205, ⟨addr p.entry 207, 1, [(.read, p.stack, 8)]⟩]

def pushTrace (p : Buffers) (start offset order : Nat) (head : Option Nat) : List Event :=
  headerTrace p (start+offset) ++ linkTrace p (start+offset) order ++
    tailTrace p start order head ++ returnTrace p

structure PushCPU {m : Bytes} {extent : Nat} (p : Buffers) (heap : Heap m extent)
    (s : Cpu) (site blockOffset blockOrder : Nat) : Prop extends
    LoopCPU p heap s site blockOffset blockOrder where
  headerAddr : s.regs.rdi = ptr p (heap.start+blockOffset)

theorem push_headers {p : Buffers} {m : Bytes} {heap : Heap m p.extent}
    {s : Cpu} {offset order : Nat}
    (cpu : LoopCPU p heap s 160 offset order) (live : Live p s) (canon : Canonical p)
    (l : Leases p image.length 8)
    (fit : heap.start+offset+24 ≤ p.extent) (ord : order ≤ heap.top) :
    let d := heap.start+offset
    ∃ t, Steps p.entry (headerTrace p d) s t ∧ PushCPU p heap t 174 offset order ∧
      Live p t ∧ bytes t.mem = absoluteWrites p [⟨d, 4, order⟩, ⟨d+4, 4, 1⟩] (bytes s.mem) ∧
      Frame s t := by
  dsimp only
  let d := heap.start+offset
  let u := retire p.entry s 160
  let v := retire p.entry u 164
  let t := retire p.entry v 167
  have address : u.regs.rdi = ptr p d := by
    change s.regs.r8+s.regs.rdx = _
    rw [cpu.heapBase, cpu.offset, ptr_add]
  have address4 : v.regs.rdi+4 = ptr p (d+4) := by
    change u.regs.rdi+4 = _
    rw [address]
    exact ptr_add p d 4
  have f0 : d+4 ≤ p.extent := by dsimp [d]; omega
  have f4 : d+4+4 ≤ p.extent := by dsimp [d]; omega
  have max := heap.maximum
  have value : Value.trunc .d s.regs.r9 = BitVec.ofNat 64 order := by
    rw [cpu.order]
    have checked : ∀ n : Fin 64, Value.trunc .d (BitVec.ofNat 64 n.val) = BitVec.ofNat 64 n.val := by
      decide +kernel
    exact checked ⟨order, by omega⟩
  have effect0 : v.mem = u.mem.writeSize .d (ptr p d) (BitVec.ofNat 64 order) := by
    change u.mem.writeSize .d u.regs.rdi (Value.trunc .d s.regs.r9) = _
    rw [address, value]
  have effect4 : t.mem = v.mem.writeSize .d (ptr p (d+4)) 1 := by
    change v.mem.writeSize .d (v.regs.rdi+4) 1 = _
    rw [address4]
  have obs0 : observe p.entry 164 u = writeEvent p 164 d 4 := by
    change (⟨addr p.entry 164, width 164, [(.write, u.regs.rdi, 4)]⟩ : Event) = _
    rw [address]
    rfl
  have obs4 : observe p.entry 167 v = writeEvent p 167 (d+4) 4 := by
    change (⟨addr p.entry 167, width 167, [(.write, v.regs.rdi+4, 4)]⟩ : Event) = _
    rw [address4]
    rfl
  have a := advance_no_store (off := 160) (by decide) live cpu.pc canon (by decide) rfl
  have b := advance_write (off := 164) (sz := .d) (by decide) a.2.1 rfl canon (by decide)
    l f0 (by decide) (by decide) (by omega) effect0 obs0
  have c := advance_write (off := 167) (sz := .d) (value := 1) (by decide) b.2.1 rfl canon (by decide)
    l f4 (by decide) (by decide) (by decide) effect4 obs4
  refine ⟨t, steps_append a.1 (steps_append b.1 c.1),
    ⟨⟨rfl, cpu.heapBase, cpu.headBase, cpu.offset, cpu.order, cpu.top⟩, address⟩,
    c.2.1, ?_, a.2.2.trans (b.2.2.1.trans c.2.2.1)⟩
  change bytes t.mem = absoluteWrites p ([⟨d, 4, order⟩] ++ [⟨d+4, 4, 1⟩]) (bytes u.mem)
  rw [absolute_append]
  have middle := b.2.2.2
  change bytes v.mem = _ at middle
  have exactMiddle : bytes v.mem = _ := middle
  exact c.2.2.2.trans (congrArg (absoluteWrites p [_]) exactMiddle)

structure HeadCPU {m : Bytes} {extent : Nat} (p : Buffers) (heap : Heap m extent)
    (s : Cpu) (site blockOffset blockOrder : Nat) : Prop extends
    PushCPU p heap s site blockOffset blockOrder where
  head : s.regs.rcx = BitVec.ofNat 64 (link (heap.freeList blockOrder).head?)

theorem push_links {p : Buffers} {m : Bytes} {heap : Heap m p.extent}
    {s : Cpu} {offset order : Nat}
    (cpu : PushCPU p heap s 174 offset order) (live : Live p s) (canon : Canonical p)
    (l : Leases p image.length 8)
    (fit : heap.start+offset+24 ≤ p.extent) (headFit : headField order+8 ≤ p.extent)
    (headRead : Quic.HeapAlloc.readLE (stateBytes (bytes s.mem) p) (headField order) 8 =
      link (heap.freeList order).head?) :
    let d := heap.start+offset
    let hd := link (heap.freeList order).head?
    ∃ t, Steps p.entry (linkTrace p d order) s t ∧ HeadCPU p heap t 190 offset order ∧
      Live p t ∧ bytes t.mem = absoluteWrites p [⟨d+8, 8, hd⟩, ⟨d+16, 8, noBlock⟩] (bytes s.mem) ∧
      Frame s t := by
  dsimp only
  let d := heap.start+offset
  let hd := link (heap.freeList order).head?
  let u := retire p.entry s 174
  let v := retire p.entry u 178
  let t := retire p.entry v 182
  have headAddr : s.regs.rsi+s.regs.r9*8 = ptr p (headField order) := by
    rw [cpu.headBase, cpu.order, head_address]
  have headWord : u.regs.rcx = BitVec.ofNat 64 hd := by
    change s.mem.readSize .q (s.regs.rsi+s.regs.r9*8) = _
    rw [headAddr]
    exact word_nat ((state64 l headFit).trans headRead)
  have address8 : u.regs.rdi+8 = ptr p (d+8) := by
    change s.regs.rdi+8 = _
    rw [cpu.headerAddr]
    exact ptr_add p d 8
  have address16 : v.regs.rdi+16 = ptr p (d+16) := by
    change s.regs.rdi+16 = _
    rw [cpu.headerAddr]
    exact ptr_add p d 16
  have f8 : d+8+8 ≤ p.extent := by dsimp [d]; omega
  have f16 : d+16+8 ≤ p.extent := fit
  have bound : hd < 2^64 := link_bound heap (fun _ => List.mem_of_head?)
  have effect8 : v.mem = u.mem.writeSize .q (ptr p (d+8)) (BitVec.ofNat 64 hd) := by
    change u.mem.writeSize .q (u.regs.rdi+8) u.regs.rcx = _
    rw [address8, headWord]
  have effect16 : t.mem = v.mem.writeSize .q (ptr p (d+16)) (BitVec.ofNat 64 noBlock) := by
    change v.mem.writeSize .q (v.regs.rdi+16) (-1) = _
    rw [address16]
    rfl
  have obs0 : observe p.entry 174 s = readEvent p 174 (headField order) 8 := by
    change (⟨addr p.entry 174, width 174, [(.read, s.regs.rsi+s.regs.r9*8, 8)]⟩ : Event) = _
    rw [headAddr]
    rfl
  have obs8 : observe p.entry 178 u = writeEvent p 178 (d+8) 8 := by
    change (⟨addr p.entry 178, width 178, [(.write, u.regs.rdi+8, 8)]⟩ : Event) = _
    rw [address8]
    rfl
  have obs16 : observe p.entry 182 v = writeEvent p 182 (d+16) 8 := by
    change (⟨addr p.entry 182, width 182, [(.write, v.regs.rdi+16, 8)]⟩ : Event) = _
    rw [address16]
    rfl
  have a := advance_no_store (off := 174) (by decide) live cpu.pc canon (by decide) rfl
  have b := advance_write (off := 178) (sz := .q) (by decide) a.2.1 rfl canon (by decide)
    l f8 (by decide) (by decide) bound effect8 obs8
  have c := advance_write (off := 182) (sz := .q) (by decide) b.2.1 rfl canon (by decide)
    l f16 (by decide) (by decide) (by decide) effect16 obs16
  have first : Steps p.entry [readEvent p 174 (headField order) 8] s u := obs0 ▸ a.1
  refine ⟨t, steps_append first (steps_append b.1 c.1),
    ⟨⟨⟨rfl, cpu.heapBase, cpu.headBase, cpu.offset, cpu.order, cpu.top⟩, cpu.headerAddr⟩, headWord⟩,
    c.2.1, ?_, a.2.2.trans (b.2.2.1.trans c.2.2.1)⟩
  change bytes t.mem = absoluteWrites p ([⟨d+8, 8, hd⟩] ++ [⟨d+16, 8, noBlock⟩]) (bytes u.mem)
  rw [absolute_append]
  have middle := b.2.2.2
  change bytes v.mem = _ at middle
  have exactMiddle : bytes v.mem = _ := middle
  exact c.2.2.2.trans (congrArg (absoluteWrites p [_]) exactMiddle)


theorem publish_head {p : Buffers} {s : Cpu} {order offset : Nat}
    (pc : s.rip = addr p.entry 201) (lists : s.regs.rsi = ptr p 968)
    (k : s.regs.r9 = BitVec.ofNat 64 order) (ofs : s.regs.rdx = BitVec.ofNat 64 offset)
    (live : Live p s) (canon : Canonical p) (l : Leases p image.length 8)
    (headFit : headField order+8 ≤ p.extent) (offFit : offset < 2^64) :
    let t := retire p.entry s 201
    Steps p.entry [writeEvent p 201 (headField order) 8] s t ∧ Live p t ∧
      Frame s t ∧ bytes t.mem = absoluteWrites p [⟨headField order, 8, offset⟩] (bytes s.mem) := by
  have addr' : s.regs.rsi+s.regs.r9*8 = ptr p (headField order) := by
    rw [lists, k, head_address]
  have effect : (retire p.entry s 201).mem =
      s.mem.writeSize .q (ptr p (headField order)) (BitVec.ofNat 64 offset) := by
    change s.mem.writeSize .q (s.regs.rsi+s.regs.r9*8) s.regs.rdx = _
    rw [addr', ofs]
  have obs : observe p.entry 201 s = writeEvent p 201 (headField order) 8 := by
    change (⟨addr p.entry 201, width 201, [(.write, s.regs.rsi+s.regs.r9*8, 8)]⟩ : Event) = _
    rw [addr']
    rfl
  exact advance_write (off := 201) (sz := .q) (by decide) live pc canon (by decide)
    l headFit (by decide) (by decide) offFit effect obs

def tailWrites (start offset order : Nat) (head : Option Nat) : List Write :=
  (head.toList.map fun n => ⟨start+n+16, 8, offset⟩) ++ [⟨headField order, 8, offset⟩]

theorem push_tail {p : Buffers} {m : Bytes} {heap : Heap m p.extent}
    {s : Cpu} {offset order : Nat}
    (cpu : HeadCPU p heap s 190 offset order) (live : Live p s) (canon : Canonical p)
    (l : Leases p image.length 8) (headFit : headField order+8 ≤ p.extent) (offFit : offset < 2^64) :
    ∃ t, Steps p.entry (tailTrace p heap.start order (heap.freeList order).head?) s t ∧
      t.rip = addr p.entry 205 ∧ Live p t ∧
      bytes t.mem = absoluteWrites p (tailWrites heap.start offset order (heap.freeList order).head?) (bytes s.mem) ∧
      Frame s t := by
  let hd := (heap.freeList order).head?
  let u := retire p.entry s 190
  let v := retire p.entry u 194
  have flag : u.flags.zf = decide (s.regs.rcx = (-1 : Val)) := comparison_zero _ _ _
  have sentinel : s.regs.rcx = (-1 : Val) ↔ hd = none :=
    cpu.head ▸ link_sentinel heap (fun _ => List.mem_of_head?)
  have a := advance_no_store (off := 190) (by decide) live cpu.pc canon (by decide) rfl
  have b := advance_no_store (off := 194) (by decide) a.2.1 rfl canon (by decide) rfl
  have gate := steps_append a.1 b.1
  have frame := a.2.2.trans b.2.2
  change ∃ t, Steps p.entry (tailTrace p heap.start order hd) s t ∧ _
  cases hh : hd with
  | none =>
    let t := retire p.entry v 201
    have pc : v.rip = addr p.entry 201 := by
      change addr p.entry (if u.flags.zf then 201 else 196) = _
      simp [flag, sentinel.mpr hh]
    have last := publish_head pc cpu.headBase cpu.order cpu.offset b.2.1 canon l headFit offFit
    refine ⟨t, steps_append gate last.1, rfl, last.2.1, ?_, frame.trans last.2.2.1⟩
    rw [show (heap.freeList order).head? = none from hh]
    simpa only [tailWrites, Option.toList, List.map_nil, List.nil_append] using last.2.2.2
  | some n =>
    let w := retire p.entry v 196
    let t := retire p.entry w 201
    have neq : s.regs.rcx ≠ (-1 : Val) := fun h => by simpa [hh] using sentinel.mp h
    have pc : v.rip = addr p.entry 196 := by
      change addr p.entry (if u.flags.zf then 201 else 196) = _
      simp only [flag, decide_eq_false neq, Bool.false_eq_true, if_false]
    have hdValue : s.regs.rcx = BitVec.ofNat 64 n := by
      change s.regs.rcx = BitVec.ofNat 64 n
      have h : s.regs.rcx = BitVec.ofNat 64 (link hd) := cpu.head
      simpa only [hh, link] using h
    have fit : heap.start+n+16+8 ≤ p.extent :=
      (block_bounds heap ((heap.listed order).2.2 _ (List.mem_of_head? hh))).2
    have addr' : v.regs.r8+v.regs.rcx+16 = ptr p (heap.start+n+16) := by
      change s.regs.r8+s.regs.rcx+16 = _
      rw [cpu.heapBase, hdValue, ptr_add]
      exact ptr_add p (heap.start+n) 16
    have effect : w.mem = v.mem.writeSize .q (ptr p (heap.start+n+16)) (BitVec.ofNat 64 offset) := by
      change v.mem.writeSize .q (v.regs.r8+v.regs.rcx+16) s.regs.rdx = _
      rw [addr', cpu.offset]
    have obs : observe p.entry 196 v = writeEvent p 196 (heap.start+n+16) 8 := by
      change (⟨addr p.entry 196, width 196, [(.write, v.regs.r8+v.regs.rcx+16, 8)]⟩ : Event) = _
      rw [addr']
      rfl
    have old := advance_write (off := 196) (sz := .q) (by decide) b.2.1 pc canon (by decide)
      l fit (by decide) (by decide) offFit effect obs
    have last := publish_head (s := w) rfl cpu.headBase cpu.order cpu.offset old.2.1 canon l headFit offFit
    have trace := steps_append gate (steps_append old.1 last.1)
    refine ⟨t, trace, rfl, last.2.1, ?_,
      frame.trans (old.2.2.1.trans last.2.2.1)⟩
    rw [show (heap.freeList order).head? = some n from hh]
    change bytes t.mem = absoluteWrites p
      ([⟨heap.start+n+16, 8, offset⟩] ++ [⟨headField order, 8, offset⟩]) (bytes s.mem)
    rw [absolute_append, last.2.2.2]
    exact congrArg (absoluteWrites p _) old.2.2.2

set_option maxRecDepth 4000 in
theorem return_zero {p : Buffers} {s : Cpu} (pc : s.rip = addr p.entry 205)
    (live : Live p s) (canon : Canonical p) :
    ∃ t, Steps p.entry (returnTrace p) s t ∧ t.rip = p.continuation ∧
      t.regs.rax = 0 ∧ t.mem = s.mem ∧ t.regs.rsp = p.stack+8 ∧ Frame s t := by
  let u := retire p.entry s 205
  let t := retire p.entry u 207
  have a := advance_no_store (off := 205) (by decide) live pc canon (by decide) rfl
  have b := one_retire (off := 207) (by decide) a.2.1 rfl canon.1 canon.2
  have rsp := a.2.1.rsp
  have ret : t.rip = p.continuation := by
    change u.mem.readSize .q u.regs.rsp = _
    rw [rsp]
    exact a.2.1.returnWord
  have stack : t.regs.rsp = p.stack+8 := congrArg (·+8) rsp
  have trace := steps_append a.1 b
  refine ⟨t, ?_, ret, rfl, rfl, stack, a.2.2.trans (retire_frame p.entry u (off := 207) (by decide)).1⟩
  change (retire p.entry s 205).regs.rsp = p.stack at rsp
  simpa only [returnTrace, observe, plain, rsp, List.cons_append, List.nil_append] using trace

theorem push_round {p : Buffers} {m : Bytes} {heap : Heap m p.extent}
    {s : Cpu} {offset order : Nat} {anchor : Block} {history : List Merge}
    (cpu : LoopCPU p heap s 160 offset order) (live : Live p s) (canon : Canonical p)
    (l : Leases p image.length 8) (h : History heap anchor offset order history)
    (view : stateBytes (bytes s.mem) p = applyWrites (prefixWrites heap anchor history) m)
    (fit : heap.start+offset+24 ≤ p.extent) (offFit : offset < 2^64) :
    ∃ t, Steps p.entry (pushTrace p heap.start offset order (heap.freeList order).head?) s t ∧
      t.rip = p.continuation ∧ t.regs.rax = 0 ∧ t.regs.rsp = p.stack+8 ∧
      bytes t.mem = absoluteWrites p (push heap.start (heap.freeList order) offset order) (bytes s.mem) ∧
      Frame s t := by
  have k := Nat.lt_of_le_of_lt h.aligned.orderBound heap.maximum
  have small := Quic.HeapAlloc.head_fits k
  have startLo := heap.containsHeap.1
  have headFit : headField order+8 ≤ p.extent := by omega
  obtain ⟨a, sa, cpuA, liveA, memA, frameA⟩ := push_headers cpu live canon l fit h.aligned.orderBound
  have headRead : Quic.HeapAlloc.readLE (stateBytes (bytes a.mem) p) (headField order) 8 =
      link (heap.freeList order).head? := by
    rw [memA, restrict_absolute, read_unchanged, view]
    · exact history_head h
    · intro w hit
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl <;> exact Or.inr (by dsimp; omega)
  obtain ⟨b, sb, cpuB, liveB, memB, frameB⟩ := push_links cpuA liveA canon l fit headFit headRead
  obtain ⟨c, sc, pcC, liveC, memC, frameC⟩ := push_tail cpuB liveB canon l headFit offFit
  obtain ⟨t, st, ret, status, memT, rsp, frameT⟩ := return_zero pcC liveC canon
  refine ⟨t, steps_append (steps_append (steps_append sa sb) sc) st, ret, status, rsp, ?_,
    frameA.trans (frameB.trans (frameC.trans frameT))⟩
  rw [memT, memC, memB, memA, ← absolute_append, ← absolute_append]
  rfl

end Quic.HeapFree.X86_64
