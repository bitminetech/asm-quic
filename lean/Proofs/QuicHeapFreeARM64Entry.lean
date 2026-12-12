import Proofs.QuicHeapFreeARM64Control

namespace Quic.HeapFree.ARM64

open Arm64 Quic.Baseline Registered
open Quic.HeapAlloc (Heap Block Write readLE blockBytes fixedBytes)
open Quic.HeapAlloc.ARM64 (putReg putReg_same putReg_other le64)
open Quic.Put24.Contract (Profile Load)

def entryTrace (p : Buffers) (start offset : Nat) : List Event :=
  [⟨pcAt p.entry 0, 4, [(.read, p.offset, 8)]⟩,
   ⟨pcAt p.entry 1, 4, []⟩,
   ⟨pcAt p.entry 2, 4, [(.read, ptr p 944, 8)]⟩,
   ⟨pcAt p.entry 3, 4, []⟩, ⟨pcAt p.entry 4, 4, []⟩, ⟨pcAt p.entry 5, 4, []⟩,
   ⟨pcAt p.entry 6, 4, [(.read, ptr p 952, 8)]⟩,
   ⟨pcAt p.entry 7, 4, []⟩, ⟨pcAt p.entry 8, 4, []⟩, ⟨pcAt p.entry 9, 4, []⟩,
   ⟨pcAt p.entry 10, 4, []⟩, ⟨pcAt p.entry 11, 4, [(.read, ptr p (start + offset), 4)]⟩,
   ⟨pcAt p.entry 12, 4, []⟩, ⟨pcAt p.entry 13, 4, []⟩,
   ⟨pcAt p.entry 14, 4, [(.read, ptr p 960, 8)]⟩,
   ⟨pcAt p.entry 15, 4, []⟩, ⟨pcAt p.entry 16, 4, [(.write, ptr p 960, 8)]⟩]

structure BlockCPU {mem : Quic.HeapAlloc.Bytes} {extent : Nat} (p : Buffers)
    (heap : Heap mem extent) (s : State) (site offset order : Nat) : Prop where
  pc : s.pc = pcAt p.entry site
  heapBase : reg s 8 = ptr p heap.start
  lists : reg s 13 = ptr p 968
  offsetWord : reg s 12 = BitVec.ofNat 64 offset
  orderWord : reg s 9 = BitVec.ofNat 64 order
  topWord : reg s 10 = BitVec.ofNat 64 heap.top

abbrev LoopCPU {mem : Quic.HeapAlloc.Bytes} {extent : Nat} (p : Buffers)
    (heap : Heap mem extent) (s : State) (offset order : Nat) : Prop :=
  BlockCPU p heap s 17 offset order

theorem bv_lsl_order (n : Nat) (small : n < 64) :
    (1#64 <<< ((BitVec.ofNat 64 n).toNat % 64)) = BitVec.ofNat 64 (blockBytes n) := by
  have fits : n < 2 ^ 64 := by omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits, Nat.mod_eq_of_lt small]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, blockBytes, Nat.shiftLeft_eq]

theorem exact_word {w n : Nat} {v : BitVec w} (eq : v.toNat = n) :
    v = BitVec.ofNat w n := by
  apply BitVec.eq_of_toNat_eq
  rw [← eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt v.isLt]

theorem sub_word {a b : Nat} (small : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  have eq : a = a - b + b := by omega
  conv => lhs; rw [eq, BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

theorem add_word (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  (BitVec.ofNat_add a b).symm

private theorem reg_put_same (s : State) (r : BitVec 5) (v : Word) (valid : r ≠ 31#5) :
    reg (putReg s r v) r = v := putReg_same s r v valid

private theorem reg_put_other (s : State) (r q : BitVec 5) (v : Word) (different : q ≠ r) :
    reg (putReg s r v) q = reg s q := putReg_other s r q v different

private theorem mem_advance (s : State) : s.advancePC.mem = s.mem := rfl

private theorem mem_put (s : State) (r : BitVec 5) (v : Word) :
    (putReg s r v).mem = s.mem := rfl

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
theorem prefix_steps {profile : Profile} {load : Load profile} {a : Invocation}
    (e : LoadedEntry load a) (b : Block)
    (pick : allocatedBlock a.heap (offsetWord (bytes a.initial.mem) (buffers load.actualEntry a)) = some b) :
    let p := buffers load.actualEntry a
    let used := usedWrite (stateBytes (bytes a.initial.mem) p) b
    ∃ t,
      Steps p.entry (entryTrace p a.heap.start b.offset) a.initial t ∧
      LoopCPU p a.heap t b.offset b.order ∧ Preserved a.initial t ∧
      t.mem = a.initial.mem.write64 (ptr p 960) (BitVec.ofNat 64 used.value) ∧
      RAM p t.mem := by
  dsimp only
  let p := buffers load.actualEntry a
  let s0 := a.initial
  let start := a.heap.start
  let target := BitVec.ofNat 64 (payloadOffset start b.offset)
  let geom := BitVec.ofNat 64 (blockBytes a.heap.top)
  let used := readLE (stateBytes (bytes s0.mem) p) 960 8
  let release := used - blockBytes b.order
  obtain ⟨member, allocated, off⟩ := allocatedBlock_spec pick
  have orig : RAM p s0.mem := ram_entry e
  have ⟨startLo, extentFits⟩ := a.heap.containsHeap
  have headerFit : start + b.offset + 24 ≤ p.extent := (block_bounds a.heap member).2
  have wordFit : (start + b.offset) + 4 ≤ p.extent := by omega
  have fixedFit : 968 ≤ p.extent := by
    have lo : 1480 ≤ start := startLo
    change start + blockBytes a.heap.top ≤ p.extent at extentFits
    omega
  have usedFit : blockBytes b.order ≤ used := release_used_fits a.heap member allocated
  have topBound := a.heap.maximum
  have orderBound := Nat.lt_of_le_of_lt (a.heap.headers b member).2.1 topBound
  have offsetFits : p.offsetRegion.Valid := orig.leases.valid _ (by simp)
  have readOffset : s0.mem.read64 p.offset = target := by
    apply exact_word
    exact (le64 s0.mem p.offset offsetFits).symm.trans off
  have targetNonzero : target ≠ 0 := by
    have positive := (allocatedBlock_pos pick).1
    rw [off] at positive
    change 0 < payloadOffset start b.offset at positive
    intro eq
    have small : payloadOffset start b.offset < 2^64 := by
      have v : p.stateRegion.Valid := orig.leases.valid _ (by simp)
      change p.state.toNat + p.extent ≤ 2^64 at v
      have fit := (block_bounds a.heap member).2
      change start + b.offset + 24 ≤ p.extent at fit
      unfold payloadOffset Quic.HeapAlloc.headerBytes
      omega
    have z := congrArg BitVec.toNat eq
    change payloadOffset start b.offset % 2^64 = 0 at z
    rw [Nat.mod_eq_of_lt small] at z
    exact Nat.ne_of_gt positive z
  have readStart : s0.mem.read64 (ptr p 944) = BitVec.ofNat 64 start :=
    exact_word ((read_state64 orig (by omega)).trans a.heap.startWord)
  have readGeom : s0.mem.read64 (ptr p 952) = geom :=
    exact_word ((read_state64 orig (by omega)).trans a.heap.size)
  have readUsed : s0.mem.read64 (ptr p 960) = BitVec.ofNat 64 used :=
    exact_word (read_state64 orig (by omega))
  have readOrder : (s0.mem.read32 (ptr p (start + b.offset))).zeroExtend 64 =
      BitVec.ofNat 64 b.order := by
    apply exact_word
    rw [show (s0.mem.read32 (ptr p (start + b.offset))).zeroExtend 64 =
          (s0.mem.read32 (ptr p (start + b.offset))).setWidth 64 from rfl,
      BitVec.toNat_setWidth]
    have small := (s0.mem.read32 (ptr p (start + b.offset))).isLt
    rw [Nat.mod_eq_of_lt (Nat.lt_trans small (by decide : 2^32 < 2^64))]
    exact (read_state32 orig wordFit).trans (a.heap.headers b member).2.2.2.2.1
  have diff1 : target - BitVec.ofNat 64 start = BitVec.ofNat 64 (b.offset + 16) := by
    change BitVec.ofNat 64 (start + b.offset + 16) - BitVec.ofNat 64 start = _
    have small : start ≤ start + b.offset + 16 := by omega
    rw [sub_word small]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have diff2 : BitVec.ofNat 64 (b.offset + 16) - 16 = BitVec.ofNat 64 b.offset := by
    change BitVec.ofNat 64 (b.offset + 16) - BitVec.ofNat 64 16 = _
    rw [sub_word (a := b.offset + 16) (b := 16) (by omega), Nat.add_sub_cancel]
  let s1 := (putReg s0 1 (target)).advancePC
  let s2 := s1.advancePC
  let s3 := (putReg s2 8 (BitVec.ofNat 64 start)).advancePC
  let s4 := (putReg s3 12 (BitVec.ofNat 64 (b.offset + 16))).advancePC
  let s5 := (putReg s4 12 (BitVec.ofNat 64 b.offset)).advancePC
  let s6 := (putReg s5 8 (ptr p start)).advancePC
  let s7 := (putReg s6 10 (geom)).advancePC
  let s8 := (putReg s7 10 (reverseBits geom)).advancePC
  let s9 := (putReg s8 10 (BitVec.ofNat 64 a.heap.top)).advancePC
  let s10 := (putReg s9 13 (ptr p 968)).advancePC
  let s11 := (putReg s10 14 (ptr p (start + b.offset))).advancePC
  let s12 := (putReg s11 9 (BitVec.ofNat 64 b.order)).advancePC
  let s13 := (putReg s12 15 (1)).advancePC
  let s14 := (putReg s13 15 (BitVec.ofNat 64 (blockBytes b.order))).advancePC
  let s15 := (putReg s14 16 (BitVec.ofNat 64 used)).advancePC
  let s16 := (putReg s15 16 (BitVec.ofNat 64 release)).advancePC
  let s17 := (s16.setMem (s0.mem.write64 (ptr p 960) (BitVec.ofNat 64 release))).advancePC
  have p0 : s0.pc = pcAt p.entry 0 := by simpa [p, s0, pcAt] using e.pc
  have p1 : s1.pc = pcAt p.entry 1 := pc_put p0 1 (target)
  have p2 : s2.pc = pcAt p.entry 2 := pc_next p1
  have p3 : s3.pc = pcAt p.entry 3 := pc_put p2 8 (BitVec.ofNat 64 start)
  have p4 : s4.pc = pcAt p.entry 4 := pc_put p3 12 (BitVec.ofNat 64 (b.offset + 16))
  have p5 : s5.pc = pcAt p.entry 5 := pc_put p4 12 (BitVec.ofNat 64 b.offset)
  have p6 : s6.pc = pcAt p.entry 6 := pc_put p5 8 (ptr p start)
  have p7 : s7.pc = pcAt p.entry 7 := pc_put p6 10 (geom)
  have p8 : s8.pc = pcAt p.entry 8 := pc_put p7 10 (reverseBits geom)
  have p9 : s9.pc = pcAt p.entry 9 := pc_put p8 10 (BitVec.ofNat 64 a.heap.top)
  have p10 : s10.pc = pcAt p.entry 10 := pc_put p9 13 (ptr p 968)
  have p11 : s11.pc = pcAt p.entry 11 := pc_put p10 14 (ptr p (start + b.offset))
  have p12 : s12.pc = pcAt p.entry 12 := pc_put p11 9 (BitVec.ofNat 64 b.order)
  have p13 : s13.pc = pcAt p.entry 13 := pc_put p12 15 (1)
  have p14 : s14.pc = pcAt p.entry 14 := pc_put p13 15 (BitVec.ofNat 64 (blockBytes b.order))
  have p15 : s15.pc = pcAt p.entry 15 := pc_put p14 16 (BitVec.ofNat 64 used)
  have p16 : s16.pc = pcAt p.entry 16 := pc_put p15 16 (BitVec.ofNat 64 release)
  have pState : reg s0 0 = p.state := rfl
  have pOff : reg s0 1 = p.offset := rfl
  have eval0 : run p.entry 0 s0 = s1 := by
    rw [effect0 p.entry s0 (orig.read _ _ (Or.inr ⟨Nat.le_refl _, Nat.le_refl _⟩))]
    simp (disch := decide) only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, reg_advance, reg_setMem, reg_put_same, reg_put_other, mem_advance, mem_put, pOff, readOffset]
  have eval1 : run p.entry 1 s1 = s2 := by
    rw [effect1]
    simp (disch := decide) only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, reg_advance, reg_setMem, reg_put_same, reg_put_other, mem_advance, mem_put, targetNonzero, beq_iff_eq, if_false]
  have read2 : s2.mem.canRead (reg s2 0 + 944) 8 = true := by
    have allow := orig.read_state (d := 944) (width := 8)
      (by omega) (by decide)
    simp (disch := decide) only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, reg_advance, reg_setMem, reg_put_same, reg_put_other, mem_advance, mem_put, pState, ptr]
    exact allow
  have eval2 : run p.entry 2 s2 = s3 := by
    rw [effect2 p.entry s2 read2]
    change (putReg s2 8 (s2.mem.read64 (reg s2 0 + 944))).advancePC = (putReg s2 8 (BitVec.ofNat 64 start)).advancePC
    apply congrArg (fun w => (putReg s2 8 w).advancePC)
    simp (disch := decide) only [s2, s1, reg_advance, reg_setMem, reg_put_same, reg_put_other, mem_advance, mem_put, pState] <;>
      exact readStart
  have eval3 : run p.entry 3 s3 = s4 := by
    rw [effect3]
    simp (disch := decide) only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, reg_advance, reg_setMem, reg_put_same, reg_put_other, mem_advance, mem_put, diff1]
  have eval4 : run p.entry 4 s4 = s5 := by
    rw [effect4]
    simp (disch := decide) only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, reg_advance, reg_setMem, reg_put_same, reg_put_other, mem_advance, mem_put, diff2]
  have eval5 : run p.entry 5 s5 = s6 := by
    rw [effect5]
    simp (disch := decide) only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, reg_advance, reg_setMem, reg_put_same, reg_put_other, mem_advance, mem_put, pState, ptr]
  have read6 : s6.mem.canRead (reg s6 0 + 952) 8 = true := by
    have allow := orig.read_state (d := 952) (width := 8)
      (by omega) (by decide)
    simp (disch := decide) only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, reg_advance, reg_setMem, reg_put_same, reg_put_other, mem_advance, mem_put, pState, ptr]
    exact allow
  have eval6 : run p.entry 6 s6 = s7 := by
    rw [effect6 p.entry s6 read6]
    change (putReg s6 10 (s6.mem.read64 (reg s6 0 + 952))).advancePC = (putReg s6 10 (geom)).advancePC
    apply congrArg (fun w => (putReg s6 10 w).advancePC)
    simp (disch := decide) only [s6, s5, s4, s3, s2, s1, reg_advance, reg_setMem, reg_put_same, reg_put_other, mem_advance, mem_put, pState] <;>
      exact readGeom
  have eval7 : run p.entry 7 s7 = s8 := by
    rw [effect7]
    simp (disch := decide) only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, reg_advance, reg_setMem, reg_put_same, reg_put_other, mem_advance, mem_put]
  have eval8 : run p.entry 8 s8 = s9 := by
    rw [effect8]
    simp (disch := decide) only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, reg_advance, reg_setMem, reg_put_same, reg_put_other, mem_advance, mem_put, geom, heap_order_word ⟨a.heap.top, topBound⟩]
  have eval9 : run p.entry 9 s9 = s10 := by
    rw [effect9]
    change (putReg s9 13 (reg s9 0 + 968)).advancePC = (putReg s9 13 (ptr p 968)).advancePC
    apply congrArg (fun w => (putReg s9 13 w).advancePC)
    simp (disch := decide) only [s9, s8, s7, s6, s5, s4, s3, s2, s1, reg_advance, reg_setMem, reg_put_same, reg_put_other, mem_advance, mem_put, pState] <;>
      rfl
  have eval10 : run p.entry 10 s10 = s11 := by
    rw [effect10]
    simp (disch := decide) only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, reg_advance, reg_setMem, reg_put_same, reg_put_other, mem_advance, mem_put, ptr_add]
  have read11 : s11.mem.canRead (reg s11 14) 4 = true := by
    have allow := orig.read_state (d := (start + b.offset)) (width := 4)
      (by omega) (by decide)
    simp (disch := decide) only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, reg_advance, reg_setMem, reg_put_same, reg_put_other, mem_advance, mem_put, pState, ptr]
    exact allow
  have eval11 : run p.entry 11 s11 = s12 := by
    rw [effect11 p.entry s11 read11]
    simp (disch := decide) only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, reg_advance, reg_setMem, reg_put_same, reg_put_other, mem_advance, mem_put, readOrder]
  have eval12 : run p.entry 12 s12 = s13 := by
    rw [effect12]
  have eval13 : run p.entry 13 s13 = s14 := by
    rw [effect13]
    change (putReg s13 15 (reg s13 15 <<< ((reg s13 9).toNat % 64))).advancePC = (putReg s13 15 (BitVec.ofNat 64 (blockBytes b.order))).advancePC
    apply congrArg (fun w => (putReg s13 15 w).advancePC)
    simp (disch := decide) only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, reg_advance, reg_setMem, reg_put_same, reg_put_other, mem_advance, mem_put] <;>
      exact bv_lsl_order b.order orderBound
  have read14 : s14.mem.canRead (reg s14 0 + 960) 8 = true := by
    have allow := orig.read_state (d := 960) (width := 8)
      (by omega) (by decide)
    simp (disch := decide) only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, reg_advance, reg_setMem, reg_put_same, reg_put_other, mem_advance, mem_put, pState, ptr]
    exact allow
  have eval14 : run p.entry 14 s14 = s15 := by
    rw [effect14 p.entry s14 read14]
    change (putReg s14 16 (s14.mem.read64 (reg s14 0 + 960))).advancePC = (putReg s14 16 (BitVec.ofNat 64 used)).advancePC
    apply congrArg (fun w => (putReg s14 16 w).advancePC)
    simp (disch := decide) only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, reg_advance, reg_setMem, reg_put_same, reg_put_other, mem_advance, mem_put, pState] <;>
      exact readUsed
  have eval15 : run p.entry 15 s15 = s16 := by
    rw [effect15]
    simp (disch := decide) only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, reg_advance, reg_setMem, reg_put_same, reg_put_other, mem_advance, mem_put, sub_word usedFit, release]
  have write16 : s16.mem.canWrite (reg s16 0 + 960) 8 = true := by
    have allow := orig.write_state (d := 960) (width := 8)
      (by omega) (by decide)
    simp (disch := decide) only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, reg_advance, reg_setMem, reg_put_same, reg_put_other, mem_advance, mem_put, pState, ptr]
    exact allow
  have eval16 : run p.entry 16 s16 = s17 := by
    rw [effect16 p.entry s16 write16]
    change (s16.setMem (s16.mem.write64 (reg s16 0 + 960) (reg s16 16))).advancePC =
      (s16.setMem (s0.mem.write64 (ptr p 960) (BitVec.ofNat 64 release))).advancePC
    apply congrArg (fun m => (s16.setMem m).advancePC)
    simp (disch := decide) only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5,
      s4, s3, s2, s1, reg_advance, reg_put_same, reg_put_other, mem_advance, mem_put, pState]
    rfl
  have trail : Steps p.entry (entryTrace p start b.offset) s0 s17 := by
    have assembled := steps_append (one (s := s0) ⟨0, by decide⟩ orig.image e.live p0 eval0) <|
      steps_append (one (s := s1) ⟨1, by decide⟩ orig.image e.live p1 eval1) <|
      steps_append (one (s := s2) ⟨2, by decide⟩ orig.image e.live p2 eval2) <|
      steps_append (one (s := s3) ⟨3, by decide⟩ orig.image e.live p3 eval3) <|
      steps_append (one (s := s4) ⟨4, by decide⟩ orig.image e.live p4 eval4) <|
      steps_append (one (s := s5) ⟨5, by decide⟩ orig.image e.live p5 eval5) <|
      steps_append (one (s := s6) ⟨6, by decide⟩ orig.image e.live p6 eval6) <|
      steps_append (one (s := s7) ⟨7, by decide⟩ orig.image e.live p7 eval7) <|
      steps_append (one (s := s8) ⟨8, by decide⟩ orig.image e.live p8 eval8) <|
      steps_append (one (s := s9) ⟨9, by decide⟩ orig.image e.live p9 eval9) <|
      steps_append (one (s := s10) ⟨10, by decide⟩ orig.image e.live p10 eval10) <|
      steps_append (one (s := s11) ⟨11, by decide⟩ orig.image e.live p11 eval11) <|
      steps_append (one (s := s12) ⟨12, by decide⟩ orig.image e.live p12 eval12) <|
      steps_append (one (s := s13) ⟨13, by decide⟩ orig.image e.live p13 eval13) <|
      steps_append (one (s := s14) ⟨14, by decide⟩ orig.image e.live p14 eval14) <|
      steps_append (one (s := s15) ⟨15, by decide⟩ orig.image e.live p15 eval15) <|
      (one (s := s16) ⟨16, by decide⟩ orig.image e.live p16 eval16)
    simpa (disch := decide) only [entryTrace, observe, pcAt, List.singleton_append,
      s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, reg_advance, reg_setMem, reg_put_same, reg_put_other, mem_advance, mem_put, pOff, pState, ptr] using assembled
  refine ⟨s17, trail, ⟨pc_next p16, ?_, ?_, ?_, ?_, ?_⟩, ?_, rfl,
    orig.after64 (state_fits orig.leases (d := 960) (by omega) (by decide)) _⟩
  · simp (disch := decide) only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, reg_advance, reg_setMem, reg_put_same, reg_put_other, mem_advance, mem_put] <;> rfl
  · simp (disch := decide) only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, reg_advance, reg_setMem, reg_put_same, reg_put_other, mem_advance, mem_put] <;> rfl
  · simp (disch := decide) only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, reg_advance, reg_setMem, reg_put_same, reg_put_other, mem_advance, mem_put] <;> rfl
  · simp (disch := decide) only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, reg_advance, reg_setMem, reg_put_same, reg_put_other, mem_advance, mem_put] <;> rfl
  · simp (disch := decide) only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, reg_advance, reg_setMem, reg_put_same, reg_put_other, mem_advance, mem_put] <;> rfl
  · exact (Preserved.put s0 1 (target) (by decide)).trans <|
      (Preserved.advance _).trans <|
      (Preserved.advance _).trans <|
      (Preserved.put s2 8 (BitVec.ofNat 64 start) (by decide)).trans <|
      (Preserved.advance _).trans <|
      (Preserved.put s3 12 (BitVec.ofNat 64 (b.offset + 16)) (by decide)).trans <|
      (Preserved.advance _).trans <|
      (Preserved.put s4 12 (BitVec.ofNat 64 b.offset) (by decide)).trans <|
      (Preserved.advance _).trans <|
      (Preserved.put s5 8 (ptr p start) (by decide)).trans <|
      (Preserved.advance _).trans <|
      (Preserved.put s6 10 (geom) (by decide)).trans <|
      (Preserved.advance _).trans <|
      (Preserved.put s7 10 (reverseBits geom) (by decide)).trans <|
      (Preserved.advance _).trans <|
      (Preserved.put s8 10 (BitVec.ofNat 64 a.heap.top) (by decide)).trans <|
      (Preserved.advance _).trans <|
      (Preserved.put s9 13 (ptr p 968) (by decide)).trans <|
      (Preserved.advance _).trans <|
      (Preserved.put s10 14 (ptr p (start + b.offset)) (by decide)).trans <|
      (Preserved.advance _).trans <|
      (Preserved.put s11 9 (BitVec.ofNat 64 b.order) (by decide)).trans <|
      (Preserved.advance _).trans <|
      (Preserved.put s12 15 (1) (by decide)).trans <|
      (Preserved.advance _).trans <|
      (Preserved.put s13 15 (BitVec.ofNat 64 (blockBytes b.order)) (by decide)).trans <|
      (Preserved.advance _).trans <|
      (Preserved.put s14 16 (BitVec.ofNat 64 used) (by decide)).trans <|
      (Preserved.advance _).trans <|
      (Preserved.put s15 16 (BitVec.ofNat 64 release) (by decide)).trans <|
      (Preserved.advance _).trans <|
      (Preserved.memory s16 (s0.mem.write64 (ptr p 960) (BitVec.ofNat 64 release))).trans <|
      Preserved.advance _

end Quic.HeapFree.ARM64
