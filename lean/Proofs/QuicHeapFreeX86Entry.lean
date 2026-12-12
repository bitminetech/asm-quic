import Proofs.QuicHeapFreeX86Bytes

namespace Quic.HeapFree.X86_64

open X86 Quic.Baseline Registered
open Quic.HeapAlloc (Bytes Heap Block blockBytes)
open Quic.Put24.Contract (Load)

structure LoopCPU {m : Bytes} {extent : Nat} (p : Buffers) (heap : Heap m extent)
    (s : Cpu) (site offset order : Nat) : Prop where
  pc : s.rip = addr p.entry site
  heapBase : s.regs.r8 = ptr p heap.start
  headBase : s.regs.rsi = ptr p 968
  offset : s.regs.rdx = BitVec.ofNat 64 offset
  order : s.regs.r9 = BitVec.ofNat 64 order
  top : s.regs.r10 = BitVec.ofNat 64 heap.top

def readEvent (p : Buffers) (off d w : Nat) : Event :=
  ⟨addr p.entry off, width off, [(.read, ptr p d, w)]⟩

def writeEvent (p : Buffers) (off d w : Nat) : Event :=
  ⟨addr p.entry off, width off, [(.write, ptr p d, w)]⟩

def entryTrace (p : Buffers) (start offset : Nat) : List Event :=
  [⟨addr p.entry 0, 3, [(.read, p.offset, 8)]⟩, plain p 3, plain p 6, readEvent p 12 944 8,
   plain p 19, plain p 22, plain p 26, readEvent p 29 952 8, plain p 37, readEvent p 44 (start+offset) 4,
   plain p 48, plain p 51, plain p 56, ⟨addr p.entry 59, 7, [(.read, ptr p 960, 8), (.write, ptr p 960, 8)]⟩]

def Canonical (p : Buffers) : Prop :=
  (∀ off ∈ sites, canonical (addr p.entry off) = true) ∧ canonical p.continuation = true

theorem loaded_canonical {os : OS} {load : Load os.profile} {a : Invocation}
    (e : LoadedEntry load a) : Canonical (buffers load.actualEntry a) := by
  obtain ⟨_, _, _, _, link, _, _, _⟩ := e.linked
  exact ⟨e.canonicalCode, link.symm ▸ e.canonicalReturn⟩

theorem advance_no_store {p : Buffers} {s : Cpu} {off : Nat} (site : off ∈ sites)
    (live : Live p s) (pc : s.rip = addr p.entry off) (canon : Canonical p) (nonRet : off ≠ 207)
    (same : (retire p.entry s off).mem = s.mem) :
    let t := retire p.entry s off
    Steps p.entry [observe p.entry off s] s t ∧ Live p t ∧ Frame s t := by
  have f := retire_frame p.entry s site
  exact ⟨one_retire site live pc canon.1 canon.2, live_same live f.1 (f.2 nonRet) same, f.1⟩

theorem advance_store {p : Buffers} {s : Cpu} {off d value : Nat} {sz : Size}
    (site : off ∈ sites) (live : Live p s) (pc : s.rip = addr p.entry off)
    (canon : Canonical p) (nonRet : off ≠ 207) (l : Leases p image.length 8)
    (fit : d+sz.bytes ≤ p.extent) (positive : 0 < sz.bytes) (small : sz.bytes ≤ 8)
    (valFit : value < 2^64)
    (effect : (retire p.entry s off).mem = s.mem.writeSize sz (ptr p d) (BitVec.ofNat 64 value)) :
    let t := retire p.entry s off
    Steps p.entry [observe p.entry off s] s t ∧ Live p t ∧ Frame s t ∧
      bytes t.mem = absoluteWrites p [⟨d, sz.bytes, value⟩] (bytes s.mem) := by
  have f := retire_frame p.entry s site
  refine ⟨one_retire site live pc canon.1 canon.2,
    live_write live l f.1 (f.2 nonRet) effect (state_fits l fit positive), f.1, ?_⟩
  dsimp only
  rw [effect]
  exact store_bytes l fit positive small valFit

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
private theorem load_geometry {os : OS} {load : Load os.profile} {a : Invocation}
    (e : LoadedEntry load a) (b : Block)
    (pick : allocatedBlock a.heap (offsetWord (bytes a.initial.mem) (buffers load.actualEntry a)) = some b) :
    let p := buffers load.actualEntry a
    ∃ t, Steps p.entry ((entryTrace p a.heap.start b.offset).take 8) a.initial t ∧
      t.rip = addr p.entry 37 ∧ t.regs.rdi = p.state ∧ t.regs.rdx = BitVec.ofNat 64 b.offset ∧
      t.regs.r8 = ptr p a.heap.start ∧ t.regs.r10 = BitVec.ofNat 64 a.heap.top ∧
      t.mem = a.initial.mem ∧ Live p t ∧ Frame a.initial t := by
  dsimp only
  let p := buffers load.actualEntry a
  let s0 := a.initial
  let s1 := retire p.entry s0 0
  let s2 := retire p.entry s1 3
  let s3 := atPC p.entry 12 s2
  let s4 := retire p.entry s3 12
  let s5 := retire p.entry s4 19
  let s6 := retire p.entry s5 22
  let s7 := retire p.entry s6 26
  let s8 := retire p.entry s7 29
  have l : Leases p image.length 8 := e.leases
  have canon := loaded_canonical (os := os) e
  have live0 := entry_live (os := os) e
  have pc0 : s0.rip = addr p.entry 0 := by simpa [s0,p,addr] using e.pc
  obtain ⟨member, allocated, payload⟩ := allocatedBlock_spec pick
  have fits : a.heap.start+b.offset+24 ≤ p.extent := (block_bounds a.heap member).2
  have ord := (a.heap.headers b member).2.1
  have top := a.heap.maximum
  have lo := a.heap.containsHeap.1
  have hi := a.heap.containsHeap.2
  unfold Quic.HeapAlloc.fixedBytes at lo
  have fixed : 968 ≤ p.extent := by omega
  have addrValid := l.valid p.offsetRegion (by simp)
  have target : s1.regs.rdx = BitVec.ofNat 64 (a.heap.start+b.offset+16) := by
    apply word_nat
    exact (le64 s0.mem p.offset addrValid).symm.trans payload
  have rdNonzero : s1.regs.rdx ≠ 0 := by
    have pos := (allocatedBlock_pos pick).1
    have word := (le64 s0.mem p.offset addrValid).symm
    change s1.regs.rdx.toNat = offsetWord (bytes s0.mem) p at word
    intro eq
    rw [eq] at word
    exact Nat.ne_of_gt pos word.symm
  have branch : retire p.entry s2 6 = s3 := by
    have flag : s2.flags.zf = false := by
      change (logic s1 .q s1.regs.rdx).flags.zf = false
      rw [flag_zero]
      exact decide_eq_false rdNonzero
    simp [retire, flag, s3]
  have startWord : s4.regs.r8 = BitVec.ofNat 64 a.heap.start := by
    apply word_nat
    exact (state64 l (show 944+8 ≤ p.extent by omega)).trans a.heap.startWord
  have offsetWord : s6.regs.rdx = BitVec.ofNat 64 b.offset := by
    change (s1.regs.rdx - s4.regs.r8) - (16 : Val) = _
    rw [target, startWord, subtract_word (b := a.heap.start) (by omega),
      show a.heap.start + b.offset + 16 - a.heap.start = b.offset+16 by omega,
      show (16 : Val) = BitVec.ofNat 64 16 from rfl,
      subtract_word (b := 16) (by omega), Nat.add_sub_cancel]
  have heapWord : s7.regs.r8 = ptr p a.heap.start := by
    change s4.regs.r8 + p.state = _
    rw [startWord, BitVec.add_comm]
    rfl
  have geom : s7.mem.readSize .q (s7.regs.rdi+952) = BitVec.ofNat 64 (blockBytes a.heap.top) := by
    apply word_nat
    exact (state64 l (show 952+8 ≤ p.extent by omega)).trans a.heap.size
  have scan : s8.regs = s7.regs.set .r10 (BitVec.ofNat 64 a.heap.top) ∧ s8.mem = s7.mem ∧
      s8.rip = addr p.entry 37 := by
    change _ ∧ _ ∧ _ 
    have ev : s8 = bitScanStep false .q .r10 (BitVec.ofNat 64 (blockBytes a.heap.top)) (addr p.entry 37) s7 := by
      unfold s8 retire
      rw [geom]
    rw [ev]
    exact scan_word _ _ _ top
  have a0 := advance_no_store (off := 0) (by decide) live0 pc0 canon (by decide) rfl
  have live1 := a0.2.1
  have trace1 := a0.1
  have frame1 := a0.2.2
  have a1 := advance_no_store (off := 3) (by decide) live1 rfl canon (by decide) rfl
  have live2 := a1.2.1
  have trace2 := steps_append trace1 a1.1
  have frame2 := frame1.trans a1.2.2
  have a2 := advance_no_store (off := 6) (by decide) live2 rfl canon (by decide) rfl
  rw [branch] at a2
  have live3 := a2.2.1
  have trace3 := steps_append trace2 a2.1
  have frame3 := frame2.trans a2.2.2
  have a3 := advance_no_store (off := 12) (by decide) live3 rfl canon (by decide) rfl
  have live4 := a3.2.1
  have trace4 := steps_append trace3 a3.1
  have frame4 := frame3.trans a3.2.2
  have a4 := advance_no_store (off := 19) (by decide) live4 rfl canon (by decide) rfl
  have live5 := a4.2.1
  have trace5 := steps_append trace4 a4.1
  have frame5 := frame4.trans a4.2.2
  have a5 := advance_no_store (off := 22) (by decide) live5 rfl canon (by decide) rfl
  have live6 := a5.2.1
  have trace6 := steps_append trace5 a5.1
  have frame6 := frame5.trans a5.2.2
  have a6 := advance_no_store (off := 26) (by decide) live6 rfl canon (by decide) rfl
  have live7 := a6.2.1
  have trace7 := steps_append trace6 a6.1
  have frame7 := frame6.trans a6.2.2
  have a7 := advance_no_store (off := 29) (by decide) live7 rfl canon (by decide) scan.2.1
  have live8 := a7.2.1
  have trace8 := steps_append trace7 a7.1
  have frame8 := frame7.trans a7.2.2
  refine ⟨s8, ?_, scan.2.2, ?_, ?_, ?_, ?_, scan.2.1, live8, frame8⟩
  · simpa only [observe, entryTrace, plain, readEvent, List.cons_append, List.nil_append,
      List.take_succ_cons, List.take_zero] using trace8
  · rw [scan.1]
    rfl
  · rw [scan.1]
    exact offsetWord
  · rw [scan.1]
    exact heapWord
  · rw [scan.1]
    rfl

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
theorem prefix_execution {os : OS} {load : Load os.profile} {a : Invocation}
    (e : LoadedEntry load a) (b : Block)
    (pick : allocatedBlock a.heap (offsetWord (bytes a.initial.mem) (buffers load.actualEntry a)) = some b) :
    let p := buffers load.actualEntry a
    let used := usedWrite (stateBytes (bytes a.initial.mem) p) b
    ∃ t, Steps p.entry (entryTrace p a.heap.start b.offset) a.initial t ∧
      LoopCPU p a.heap t 66 b.offset b.order ∧ Live p t ∧ Frame a.initial t ∧
      bytes t.mem = absoluteWrites p [used] (bytes a.initial.mem) := by
  dsimp only
  let p := buffers load.actualEntry a
  let s0 := a.initial
  obtain ⟨s8, trace8, pc8, stateBase, offsetWord, heapWord, topWord, mem8, live8, frame8⟩ :=
    load_geometry (os := os) e b pick
  let s9 := retire p.entry s8 37
  let s10 := retire p.entry s9 44
  let s11 := retire p.entry s10 48
  let s12 := retire p.entry s11 51
  let s13 := retire p.entry s12 56
  let t := retire p.entry s13 59
  have l : Leases p image.length 8 := e.leases
  have canon := loaded_canonical (os := os) e
  obtain ⟨member, allocated, _⟩ := allocatedBlock_spec pick
  have fits : a.heap.start+b.offset+24 ≤ p.extent := (block_bounds a.heap member).2
  have ord := (a.heap.headers b member).2.1
  have top := a.heap.maximum
  have lo := a.heap.containsHeap.1
  unfold Quic.HeapAlloc.fixedBytes at lo
  have fixed : 968 ≤ p.extent := by omega
  have source : s9.regs.r8 + s9.regs.rdx = ptr p (a.heap.start+b.offset) := by
    change s8.regs.r8 + s8.regs.rdx = _
    rw [heapWord, offsetWord, ptr_add]
  have orderWord : s10.regs.r9 = BitVec.ofNat 64 b.order := by
    change Value.trunc .d (s9.mem.readSize .d (s9.regs.r8+s9.regs.rdx)) = _
    rw [source]
    have wordFit : a.heap.start+b.offset+4 ≤ p.extent := by omega
    have exactAddress := (state_fits l wordFit (by decide)).2
    have validAddress := l.valid p.stateRegion (by simp)
    rw [read_dword _ _ (Nat.le_trans exactAddress validAddress)]
    apply word_nat
    rw [show s9.mem = s0.mem from mem8, state32 l wordFit]
    exact (a.heap.headers b member).2.2.2.2.1
  have shiftState : s13.regs = s12.regs.set .rax (BitVec.ofNat 64 (blockBytes b.order)) ∧ s13.mem = s12.mem :=
    shift_word s12 b.order (Nat.lt_of_le_of_lt ord top) orderWord rfl
  have usedAddress : s13.regs.rdi+960 = ptr p 960 := by
    rw [shiftState.1]
    change s8.regs.rdi+960 = _
    rw [stateBase]
    rfl
  have usedValue : s13.mem.readSize .q (ptr p 960) = BitVec.ofNat 64
      (Quic.HeapAlloc.readLE (stateBytes (bytes s0.mem) p) 960 8) := by
    apply word_nat
    rw [shiftState.2, show s12.mem = s0.mem from mem8]
    exact state64 l fixed
  have memT : t.mem = s13.mem.writeSize .q (ptr p 960)
      (BitVec.ofNat 64 (usedWrite (stateBytes (bytes s0.mem) p) b).value) := by
    change s13.mem.writeSize .q (s13.regs.rdi+960)
      (s13.mem.readSize .q (s13.regs.rdi+960)-s13.regs.rax) = _
    rw [usedAddress, usedValue, shiftState.1]
    change s13.mem.writeSize .q (ptr p 960)
      (BitVec.ofNat 64 _ - BitVec.ofNat 64 (blockBytes b.order)) = _
    apply congrArg (s13.mem.writeSize .q (ptr p 960))
    exact subtract_word (release_used_fits a.heap member allocated)
  have a8 := advance_no_store (off := 37) (by decide) live8 pc8 canon (by decide) rfl
  have live9 := a8.2.1
  have trace9 := steps_append trace8 a8.1
  have frame9 := frame8.trans a8.2.2
  have a9 := advance_no_store (off := 44) (by decide) live9 rfl canon (by decide) rfl
  have live10 := a9.2.1
  have trace10 := steps_append trace9 a9.1
  have frame10 := frame9.trans a9.2.2
  have a10 := advance_no_store (off := 48) (by decide) live10 rfl canon (by decide) rfl
  have live11 := a10.2.1
  have trace11 := steps_append trace10 a10.1
  have frame11 := frame10.trans a10.2.2
  have a11 := advance_no_store (off := 51) (by decide) live11 rfl canon (by decide) rfl
  have live12 := a11.2.1
  have trace12 := steps_append trace11 a11.1
  have frame12 := frame11.trans a11.2.2
  have a12 := advance_no_store (off := 56) (by decide) live12 rfl canon (by decide) shiftState.2
  have live13 := a12.2.1
  have trace13 := steps_append trace12 a12.1
  have frame13 := frame12.trans a12.2.2
  have last := one_retire (off := 59) (by decide) live13 rfl canon.1 canon.2
  have ft := retire_frame p.entry s13 (off := 59) (by decide)
  have liveT : Live p t := live_write live13 l ft.1 (ft.2 (by decide)) memT (state_fits l fixed (by decide))
  have usedFit : (usedWrite (stateBytes (bytes s0.mem) p) b).value < 2^64 := by
    have width := (s0.mem.readSize .q (ptr p 960)).isLt
    rw [state64 l fixed] at width
    change Quic.HeapAlloc.readLE (stateBytes (bytes s0.mem) p) 960 8 - blockBytes b.order < 2^64
    omega
  have frame := frame13.trans ft.1
  have mem : bytes t.mem = absoluteWrites p [usedWrite (stateBytes (bytes s0.mem) p) b] (bytes s0.mem) := by
    rw [memT, shiftState.2, show s12.mem = s0.mem from mem8]
    exact store_bytes l fixed (by decide) (by decide) usedFit
  refine ⟨t, ?_, ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩, liveT, frame, mem⟩
  · have tr := steps_append trace13 last
    dsimp only [s9, s10, s11, s12, s13, p] at source usedAddress
    simpa only [observe, entryTrace, plain, readEvent, source, usedAddress, List.take_succ_cons,
      List.take_zero, List.cons_append, List.nil_append] using tr
  · change s13.regs.r8 = _
    rw [shiftState.1]
    change s8.regs.r8 = _
    exact heapWord
  · change s13.regs.rsi = _
    rw [shiftState.1]
    change s8.regs.rdi+968 = _
    rw [stateBase]
    rfl
  · change s13.regs.rdx = _
    rw [shiftState.1]
    change s8.regs.rdx = _
    exact offsetWord
  · change s13.regs.r9 = _
    rw [shiftState.1]
    exact orderWord
  · change s13.regs.r10 = _
    rw [shiftState.1]
    change s8.regs.r10 = _
    exact topWord

end Quic.HeapFree.X86_64
