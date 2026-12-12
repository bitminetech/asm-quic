import Proofs.QuicHeapFreeX86Entry

namespace Quic.HeapFree.X86_64

open X86 Quic.Baseline Registered
open Quic.HeapAlloc (Bytes Heap Block blockBytes)

def stopProbe (p : Buffers) : List Event := [plain p 66, plain p 69]

def basicProbe (p : Buffers) (start buddy : Nat) : List Event :=
  [plain p 71, plain p 74, plain p 79, plain p 82, plain p 85,
    readEvent p 89 (start+buddy+4) 4, plain p 94]

def orderProbe (p : Buffers) (start buddy : Nat) : List Event :=
  [readEvent p 96 (start+buddy) 4, plain p 99, plain p 102]

structure ProbeCPU {m : Bytes} {extent : Nat} (p : Buffers) (heap : Heap m extent)
    (s : Cpu) (site blockOffset blockOrder : Nat) : Prop extends LoopCPU p heap s site blockOffset blockOrder where
  buddyWord : s.regs.rax = BitVec.ofNat 64 (buddyOffset blockOffset blockOrder)
  buddyAddr : s.regs.r11 = ptr p (heap.start+buddyOffset blockOffset blockOrder)

theorem loop_gate {p : Buffers} {m : Bytes} {heap : Heap m p.extent}
    {s : Cpu} {offset order : Nat} (cpu : LoopCPU p heap s 66 offset order)
    (live : Live p s) (canon : Canonical p) (ord : order ≤ heap.top) :
    let site := if order = heap.top then 160 else 71
    ∃ t, Steps p.entry (stopProbe p) s t ∧ LoopCPU p heap t site offset order ∧
      t.mem = s.mem ∧ Live p t ∧ Frame s t := by
  dsimp only
  let u := retire p.entry s 66
  let site := if order = heap.top then 160 else 71
  let t := atPC p.entry site u
  have c : u.flags.cf = decide (order < heap.top) := by
    change (cmp s .q s.regs.r9 s.regs.r10).flags.cf = _
    have max := heap.maximum
    rw [comparison_carry, cpu.order, cpu.top, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : order < 2^64), Nat.mod_eq_of_lt (by omega : heap.top < 2^64)]
  have branch : retire p.entry u 69 = t := by
    by_cases eq : order = heap.top
    · simp [retire, t, site, c, eq]
    · have lt : order < heap.top := by omega
      simp [retire, t, site, c, eq, lt]
  have a := advance_no_store (off := 66) (by decide) live cpu.pc canon (by decide) rfl
  have b := advance_no_store (off := 69) (by decide) a.2.1 rfl canon (by decide) rfl
  rw [branch] at b
  refine ⟨t, ?_, ⟨rfl, cpu.heapBase, cpu.headBase, cpu.offset, cpu.order, cpu.top⟩,
    rfl, b.2.1, a.2.2.trans b.2.2⟩
  exact steps_append a.1 b.1

set_option maxHeartbeats 5000000 in
theorem buddy_flag {p : Buffers} {m : Bytes} {heap : Heap m p.extent}
    {s : Cpu} {offset order : Nat} {anchor buddy : Block} {history : List Merge}
    (cpu : LoopCPU p heap s 71 offset order) (live : Live p s) (canon : Canonical p)
    (l : Leases p image.length 8) (h : History heap anchor offset order history)
    (view : stateBytes (bytes s.mem) p = applyWrites (prefixWrites heap anchor history) m)
    (member : buddy ∈ heap.blocks) (atBuddy : buddy.offset = buddyOffset offset order) :
    let site := if buddy.free then 96 else 160
    ∃ t, Steps p.entry (basicProbe p heap.start buddy.offset) s t ∧
      ProbeCPU p heap t site offset order ∧ t.mem = s.mem ∧ Live p t ∧ Frame s t := by
  dsimp only
  let u := retire p.entry s 71
  let v := retire p.entry u 74
  let w := retire p.entry v 79
  let x := retire p.entry w 82
  let y := retire p.entry x 85
  let z := retire p.entry y 89
  let site := if buddy.free then 96 else 160
  let t := atPC p.entry site z
  have shiftResult : w.regs = v.regs.set .rax (BitVec.ofNat 64 (blockBytes order)) ∧ w.mem = v.mem :=
    shift_word v order (Nat.lt_of_le_of_lt h.aligned.orderBound heap.maximum) cpu.order rfl
  have word : x.regs.rax = BitVec.ofNat 64 (buddyOffset offset order) := by
    change w.regs.rax ^^^ w.regs.rdx = _
    rw [shiftResult.1]
    change BitVec.ofNat 64 (blockBytes order) ^^^ s.regs.rdx = _
    rw [cpu.offset, BitVec.xor_comm, xor_word, buddy_eq_xor h.aligned.aligned]
  have address : y.regs.r11 = ptr p (heap.start+buddyOffset offset order) := by
    change x.regs.r8+x.regs.rax = _
    rw [word]
    change w.regs.r8 + BitVec.ofNat 64 (buddyOffset offset order) = _
    rw [shiftResult.1]
    change s.regs.r8 + BitVec.ofNat 64 (buddyOffset offset order) = _
    rw [cpu.heapBase, ptr_add]
  have flagAddr : y.regs.r11+4 = ptr p (heap.start+buddy.offset+4) := by
    rw [address, ← atBuddy]
    exact ptr_add p (heap.start+buddy.offset) 4
  have fit : heap.start+buddy.offset+4+4 ≤ p.extent := by
    have bound := (block_bounds heap member).2
    omega
  have value : Value.trunc .d (y.mem.readSize .d (y.regs.r11+4)) =
      BitVec.ofNat 64 (if buddy.free then 1 else 0) := by
    rw [flagAddr, show y.mem = s.mem from shiftResult.2]
    have bound := (state_fits l fit (by decide)).2
    have valid := l.valid p.stateRegion (by simp)
    rw [read_dword _ _ (Nat.le_trans bound valid)]
    apply word_nat
    rw [state32 l fit, view, history_header h member atBuddy 4 (by decide),
      (heap.headers buddy member).2.2.2.2.2]
  have branch : retire p.entry z 94 = t := by
    have flag : z.flags.zf = !buddy.free := by
      change (cmp y .d (y.mem.readSize .d (y.regs.r11+4)) 0).flags.zf = _
      rw [comparison_zero32, value]
      cases buddy.free <;> decide
    cases bf : buddy.free <;> simp [retire, t, site, flag, bf]
  have a := advance_no_store (off := 71) (by decide) live cpu.pc canon (by decide) rfl
  have b := advance_no_store (off := 74) (by decide) a.2.1 rfl canon (by decide) rfl
  have c := advance_no_store (off := 79) (by decide) b.2.1 rfl canon (by decide) shiftResult.2
  have d := advance_no_store (off := 82) (by decide) c.2.1 rfl canon (by decide) rfl
  have e := advance_no_store (off := 85) (by decide) d.2.1 rfl canon (by decide) rfl
  have f := advance_no_store (off := 89) (by decide) e.2.1 rfl canon (by decide) rfl
  have g := advance_no_store (off := 94) (by decide) f.2.1 rfl canon (by decide) rfl
  rw [branch] at g
  refine ⟨t, ?_, ⟨⟨rfl, ?_, ?_, ?_, ?_, ?_⟩, word, address⟩, shiftResult.2,
    g.2.1, a.2.2.trans <| b.2.2.trans <| c.2.2.trans <| d.2.2.trans <|
      e.2.2.trans <| f.2.2.trans g.2.2⟩
  · have steps := steps_append a.1 <| steps_append b.1 <| steps_append c.1 <|
      steps_append d.1 <| steps_append e.1 <| steps_append f.1 g.1
    dsimp only [y, x, w, v, u] at flagAddr
    simpa only [observe, basicProbe, plain, readEvent, flagAddr, List.cons_append, List.nil_append] using steps
  · change w.regs.r8 = _
    rw [shiftResult.1]
    exact cpu.heapBase
  · change w.regs.rsi = _
    rw [shiftResult.1]
    exact cpu.headBase
  · change w.regs.rdx = _
    rw [shiftResult.1]
    exact cpu.offset
  · change w.regs.r9 = _
    rw [shiftResult.1]
    exact cpu.order
  · change w.regs.r10 = _
    rw [shiftResult.1]
    exact cpu.top

theorem buddy_order {p : Buffers} {m : Bytes} {heap : Heap m p.extent}
    {s : Cpu} {offset order : Nat} {anchor buddy : Block} {history : List Merge}
    (cpu : ProbeCPU p heap s 96 offset order) (live : Live p s) (canon : Canonical p)
    (l : Leases p image.length 8) (h : History heap anchor offset order history)
    (view : stateBytes (bytes s.mem) p = applyWrites (prefixWrites heap anchor history) m)
    (member : buddy ∈ heap.blocks) (atBuddy : buddy.offset = buddyOffset offset order) :
    let site := if buddy.order = order then 104 else 160
    ∃ t, Steps p.entry (orderProbe p heap.start buddy.offset) s t ∧
      ProbeCPU p heap t site offset order ∧ t.mem = s.mem ∧ Live p t ∧ Frame s t := by
  dsimp only
  let u := retire p.entry s 96
  let v := retire p.entry u 99
  let site := if buddy.order = order then 104 else 160
  let t := atPC p.entry site v
  have address : s.regs.r11 = ptr p (heap.start+buddy.offset) := by
    rw [cpu.buddyAddr, atBuddy]
  have fit : heap.start+buddy.offset+4 ≤ p.extent := by
    have bound := (block_bounds heap member).2
    omega
  have value : u.regs.rcx = BitVec.ofNat 64 buddy.order := by
    change Value.trunc .d (s.mem.readSize .d s.regs.r11) = _
    rw [address]
    have bound := (state_fits l fit (by decide)).2
    have valid := l.valid p.stateRegion (by simp)
    rw [read_dword _ _ (Nat.le_trans bound valid)]
    apply word_nat
    rw [state32 l fit, view]
    simpa only [Nat.add_zero] using (history_header h member atBuddy 0 (by decide)).trans
      (heap.headers buddy member).2.2.2.2.1
  have flag : v.flags.zf = decide (buddy.order = order) := by
    change (cmp u .q u.regs.rcx s.regs.r9).flags.zf = _
    rw [comparison_zero, value, cpu.order]
    have max := heap.maximum
    have bound := (heap.headers buddy member).2.1
    have ord := h.aligned.orderBound
    have eq : (BitVec.ofNat 64 buddy.order = BitVec.ofNat 64 order) ↔ buddy.order = order := by
      constructor
      · intro words
        have eq := congrArg BitVec.toNat words
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : buddy.order < 2^64), Nat.mod_eq_of_lt (by omega : order < 2^64)] at eq
        exact eq
      · intro same
        rw [same]
    simp only [eq]
  have branch : retire p.entry v 102 = t := by
    by_cases eq : buddy.order = order <;> simp [retire, t, site, flag, eq]
  have a := advance_no_store (off := 96) (by decide) live cpu.pc canon (by decide) rfl
  have b := advance_no_store (off := 99) (by decide) a.2.1 rfl canon (by decide) rfl
  have c := advance_no_store (off := 102) (by decide) b.2.1 rfl canon (by decide) rfl
  rw [branch] at c
  refine ⟨t, ?_, ⟨⟨rfl, cpu.heapBase, cpu.headBase, cpu.offset, cpu.order, cpu.top⟩,
    cpu.buddyWord, cpu.buddyAddr⟩, rfl, c.2.1, a.2.2.trans (b.2.2.trans c.2.2)⟩
  have steps := steps_append a.1 (steps_append b.1 c.1)
  simpa only [observe, orderProbe, readEvent, plain, address, List.cons_append, List.nil_append] using steps

end Quic.HeapFree.X86_64
