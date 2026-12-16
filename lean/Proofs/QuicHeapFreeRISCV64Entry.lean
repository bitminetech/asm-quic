import Proofs.QuicHeapFreeRISCV64Scan
import Proofs.QuicHeapFreeRISCV64Access

noncomputable section
namespace Quic.HeapFree.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.HeapAlloc (Block blockBytes readLE)
open Quic.Put24.Contract (Load)

def geometryTrace (p : Buffers) : List Event :=
  [plain p 4, readEvent p 6 (ptr p 944) 8, plain p 10, plain p 14, plain p 16,
    readEvent p 18 (ptr p 952) 8, plain p 22]

def usedTrace (p : Buffers) (d : Nat) : List Event :=
  [plain p 38, plain p 42, readEvent p 46 (ptr p d) 4, plain p 50, plain p 52,
    readEvent p 56 (ptr p 960) 8, plain p 60, writeEvent p 64 (ptr p 960) 8]

def entryTrace (p : Buffers) (start offset top : Nat) : List Event :=
  offsetTrace p ++ geometryTrace p ++ scanTrace p top ++ usedTrace p (start+offset)

structure LoopCPU {a : Invocation} (load : Load .linuxRV) (s : RAMMachine)
    (off offset order : Nat) : Prop where
  atSite : At (a := a) load s off
  heapBase : HasWord s 17 (ptr (buffers load.actualEntry a) a.heap.start)
  headBase : HasWord s 7 (ptr (buffers load.actualEntry a) 968)
  blockOffset : HasWord s 10 (BitVec.ofNat 64 offset)
  blockOrder : HasWord s 5 (BitVec.ofNat 64 order)
  top : HasWord s 6 (BitVec.ofNat 64 a.heap.top)

theorem add_immediate (p : Buffers) (d k : Nat) (imm : BitVec 12)
    (eq : sign_extend (m := 64) imm = BitVec.ofNat 64 k) :
    ptr p d + sign_extend (m := 64) imm = ptr p (d+k) := by
  rw [eq, ptr_add]

theorem extent_fixed (a : Invocation) : 968 ≤ a.extent := by
  have lo := a.heap.containsHeap.1
  have hi := a.heap.containsHeap.2
  unfold Quic.HeapAlloc.fixedBytes at lo
  omega

set_option maxRecDepth 4000 in
private theorem remove_payload (start offset : Nat) :
    BitVec.ofNat 64 (start+offset+16) - BitVec.ofNat 64 start + sign_extend (m := 64) (-16#12) =
      BitVec.ofNat 64 offset := by
  rw [subtract_word (by omega : start ≤ start+offset+16),
    show start+offset+16-start = offset+16 by omega]
  rw [show sign_extend (m := 64) (-16#12) = -(BitVec.ofNat 64 16) by decide, ← BitVec.sub_eq_add_neg]
  rw [subtract_word (by omega : 16 ≤ offset+16), Nat.add_sub_cancel]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 6000 in
theorem load_geometry {a : Invocation} {load : Load .linuxRV} (entry : LoadedEntry load a)
    {s : RAMMachine} (atSite : At (a := a) load s 4) {offset : Nat}
    (state : HasWord s 10 (buffers load.actualEntry a).state)
    (payload : HasWord s 11 (BitVec.ofNat 64 (a.heap.start+offset+16)))
    (same : s.mem = a.initial.mem) :
    let p := buffers load.actualEntry a
    ∃ t, Tracked p.entry (geometryTrace p) s t ∧ At (a := a) load t 24 ∧
      HasWord t 10 (BitVec.ofNat 64 offset) ∧ HasWord t 12 p.state ∧
      HasWord t 17 (ptr p a.heap.start) ∧ HasWord t 15 (BitVec.ofNat 64 (blockBytes a.heap.top)) ∧
      HasWord t 6 0 ∧ t.mem = a.initial.mem := by
  dsimp only
  let p := buffers load.actualEntry a
  let b := p.entry
  let u := regStep b 4 s 12 p.state
  let v := regStep b 6 u 17 (BitVec.ofNat 64 a.heap.start)
  let w := regStep b 10 v 10 (BitVec.ofNat 64 (a.heap.start+offset+16)-BitVec.ofNat 64 a.heap.start)
  let x := regStep b 14 w 10 (BitVec.ofNat 64 offset)
  let y := regStep b 16 x 17 (ptr p a.heap.start)
  let z := regStep b 18 y 15 (BitVec.ofNat 64 (blockBytes a.heap.top))
  let t := regStep b 22 z 6 0
  have init := one_add entry (lhs := 0) (rhs := 10) (dst := 12) atSite (by decide)
    (by decide) (by decide) (by decide) 0 p.state (by rfl) state rfl
  have initWord : (0 : Address)+p.state = p.state := BitVec.zero_add _
  have a1 : Tracked b [plain p 4] s u ∧ At (a := a) load u 6 := by simpa only [initWord] using init
  have stateU : HasWord u 12 p.state := word_set (by decide) _
  have startRead : readLE (stateBytes (bytes a u) p) 944 8 = a.heap.start := by
    have sameBytes : bytes a u = bytes a a.initial := bytes_mem_congr same
    rw [sameBytes]
    exact a.heap.startWord
  have stateBase (d : Nat) (imm : BitVec 12) (eq : sign_extend (m := 64) imm = BitVec.ofNat 64 d) :
      p.state + sign_extend (m := 64) imm = ptr p d := congrArg (p.state + ·) eq
  have obs6 : observe (address b 6) 6 u = readEvent p 6 (ptr p 944) 8 := by
    have r12 : reg u .x12 = p.state := reg_value stateU (by decide)
    change (⟨address b 6, fetchWidth (address b 6) 6, [(.read, reg u .x12+944, 8)]⟩ : Event) = _
    rw [r12]
    rfl
  have a2 := load_state8 entry (off := 6) (src := 12) (dst := 17) (d := 944) a1.2 (by decide)
    (by decide) (by decide) stateU 944 rfl (stateBase 944 944 rfl)
    (by have h := extent_fixed a; omega) (by decide) startRead obs6
  have payloadV : HasWord v 11 (BitVec.ofNat 64 (a.heap.start+offset+16)) :=
    word_set_keep (word_set_keep payload (by decide)) (by decide)
  have startV : HasWord v 17 (BitVec.ofNat 64 a.heap.start) := word_set (by decide) _
  have a3 := one_sub entry (off := 10) (lhs := 11) (rhs := 17) (dst := 10) a2.2 (by decide)
    (by decide) (by decide) (by decide) _ _ payloadV startV rfl
  have a4' := one_addi entry (off := 14) (src := 10) (dst := 10) a3.2 (by decide) (by decide)
    (by decide) _ (word_set (by decide) _) (-16) rfl
  have offsetWord : (BitVec.ofNat 64 (a.heap.start+offset+16)-BitVec.ofNat 64 a.heap.start) +
      sign_extend (m := 64) (-16 : BitVec 12) = BitVec.ofNat 64 offset := remove_payload _ _
  have a4 : Tracked b [plain p 14] w x ∧ At (a := a) load x 16 := by simpa only [offsetWord] using a4'
  have stateX : HasWord x 12 p.state :=
    word_set_keep (word_set_keep (word_set_keep stateU (by decide)) (by decide)) (by decide)
  have startX : HasWord x 17 (BitVec.ofNat 64 a.heap.start) :=
    word_set_keep (word_set_keep startV (by decide)) (by decide)
  have baseAdd : BitVec.ofNat 64 a.heap.start + p.state = ptr p a.heap.start := BitVec.add_comm _ _
  have a5' := one_add entry (off := 16) (lhs := 17) (rhs := 12) (dst := 17) a4.2 (by decide)
    (by decide) (by decide) (by decide) _ _ startX stateX rfl
  have a5 : Tracked b [plain p 16] x y ∧ At (a := a) load y 18 := by simpa only [baseAdd] using a5'
  have stateY : HasWord y 12 p.state := word_set_keep stateX (by decide)
  have sizeRead : readLE (stateBytes (bytes a y) p) 952 8 = blockBytes a.heap.top := by
    have sameBytes : bytes a y = bytes a a.initial := bytes_mem_congr same
    rw [sameBytes]
    exact a.heap.size
  have obs18 : observe (address b 18) 18 y = readEvent p 18 (ptr p 952) 8 := by
    have r12 : reg y .x12 = p.state := reg_value stateY (by decide)
    change (⟨address b 18, fetchWidth (address b 18) 18, [(.read, reg y .x12+952, 8)]⟩ : Event) = _
    rw [r12]
    rfl
  have a6 := load_state8 entry (off := 18) (src := 12) (dst := 15) (d := 952) a5.2 (by decide)
    (by decide) (by decide) stateY 952 rfl (stateBase 952 952 rfl)
    (by have h := extent_fixed a; omega) (by decide) sizeRead obs18
  have a7 := one_addi entry (off := 22) (src := 0) (dst := 6) a6.2 (by decide)
    (by decide) (by decide) 0 (by rfl) 0 rfl
  have startY : HasWord y 17 (ptr p a.heap.start) := word_set (by decide) _
  have offsetX : HasWord x 10 (BitVec.ofNat 64 offset) := word_set (by decide) _
  refine ⟨t, tracked_append a1.1 <| tracked_append a2.1 <| tracked_append a3.1 <| tracked_append a4.1 <|
    tracked_append a5.1 <| tracked_append a6.1 a7.1, a7.2, ?_, ?_, ?_, ?_, ?_, same⟩
  · exact word_set_keep (word_set_keep (word_set_keep offsetX (by decide)) (by decide)) (by decide)
  · exact word_set_keep (word_set_keep stateY (by decide)) (by decide)
  · exact word_set_keep (word_set_keep startY (by decide)) (by decide)
  · exact word_set_keep (word_set (by decide) _) (by decide)
  · exact word_set (by decide) 0


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 6000 in
theorem debit_used {a : Invocation} {load : Load .linuxRV} (entry : LoadedEntry load a)
    {s : RAMMachine} (atSite : At (a := a) load s 38) {anchor : Block}
    (member : anchor ∈ a.heap.blocks) (allocated : anchor.free = false)
    (whereState : HasWord s 12 (buffers load.actualEntry a).state)
    (whereHeap : HasWord s 17 (ptr (buffers load.actualEntry a) a.heap.start))
    (ofs : HasWord s 10 (BitVec.ofNat 64 anchor.offset))
    (top : HasWord s 6 (BitVec.ofNat 64 a.heap.top))
    (same : s.mem = a.initial.mem) :
    let p := buffers load.actualEntry a
    ∃ t, Tracked p.entry (usedTrace p (a.heap.start+anchor.offset)) s t ∧
      LoopCPU (a := a) load t 68 anchor.offset anchor.order ∧
      bytes a t = absoluteWrites p [usedWrite (stateBytes (bytes a a.initial) p) anchor] (bytes a a.initial) := by
  dsimp only
  let p := buffers load.actualEntry a
  let b := p.entry
  let d := a.heap.start+anchor.offset
  let used := readLE (stateBytes (bytes a a.initial) p) 960 8
  let debit := used-blockBytes anchor.order
  let u := regStep b 38 s 7 (ptr p 968)
  let v := regStep b 42 u 14 (ptr p d)
  let w := regStep b 46 v 5 (BitVec.ofNat 64 anchor.order)
  let x := regStep b 50 w 15 1
  let y := regStep b 52 x 15 (BitVec.ofNat 64 (blockBytes anchor.order))
  let z := regStep b 56 y 16 (BitVec.ofNat 64 used)
  let q := regStep b 60 z 16 (BitVec.ofNat 64 debit)
  let t := storeStep b 64 q (a.physical (ptr p 960)) 8 (BitVec.ofNat 64 debit)
  have a1 := one_addi entry (src := 12) (dst := 7) atSite (by decide) (by decide) (by decide)
    p.state whereState 968 rfl
  have step1 : Tracked b [plain p 38] s u ∧ At (a := a) load u 42 := a1
  have heapU : HasWord u 17 (ptr p a.heap.start) := word_set_keep whereHeap (by decide)
  have ofsU : HasWord u 10 (BitVec.ofNat 64 anchor.offset) := word_set_keep ofs (by decide)
  have a2 := one_add entry (off := 42) (lhs := 17) (rhs := 10) (dst := 14) step1.2 (by decide)
    (by decide) (by decide) (by decide) _ _ heapU ofsU rfl
  have step2 : Tracked b [plain p 42] u v ∧ At (a := a) load v 46 := by simpa only [ptr_add] using a2
  have headerV : HasWord v 14 (ptr p d) := word_set (by decide) _
  have bFit := (block_bounds a.heap member).2
  have bAlign := (block_bounds a.heap member).1
  have startAlign := a.heap.startAligned
  have wordFit : d+4 ≤ a.extent := by dsimp [d]; omega
  have wordAlign : d % 4 = 0 := by dsimp [d]; omega
  have headerRead : readLE (stateBytes (bytes a v) p) d 4 = anchor.order := by
    rw [bytes_mem_congr (s := v) (t := a.initial) same]
    exact (a.heap.headers anchor member).2.2.2.2.1
  have obs46 : observe (address b 46) 46 v = readEvent p 46 (ptr p d) 4 := by
    have rv : reg v .x14 = ptr p d := reg_value headerV (by decide)
    change (⟨address b 46, fetchWidth (address b 46) 46, [(.read, reg v .x14, 4)]⟩ : Event) = _
    rw [rv]
    rfl
  have a3 := load_state4 entry (off := 46) (src := 14) (dst := 5) (d := d) step2.2 (by decide)
    (by decide) (by decide) headerV 0 rfl (add_immediate p d 0 0 rfl)
    wordFit wordAlign headerRead obs46
  have a4 := one_addi entry (off := 50) (src := 0) (dst := 15) a3.2 (by decide)
    (by decide) (by decide) 0 (by rfl) 1 rfl
  have orderW : HasWord w 5 (BitVec.ofNat 64 anchor.order) := word_set (by decide) _
  have orderX : HasWord x 5 (BitVec.ofNat 64 anchor.order) := word_set_keep orderW (by decide)
  have a5 := one_sll entry (off := 52) (lhs := 15) (rhs := 5) (dst := 15) a4.2 (by decide)
    (by decide) (by decide) (by decide) 1 _ (word_set (by decide) 1) orderX rfl
  have size : anchor.order < 64 := Nat.lt_of_le_of_lt (a.heap.headers anchor member).2.1 a.heap.maximum
  have step5 : Tracked b [plain p 52] x y ∧ At (a := a) load y 56 := by
    simpa only [shift_one_pow _ size] using a5
  have stateY : HasWord y 12 p.state :=
    word_set_keep (word_set_keep (word_set_keep (word_set_keep (word_set_keep whereState
      (by decide)) (by decide)) (by decide)) (by decide)) (by decide)
  have obs56 : observe (address b 56) 56 y = readEvent p 56 (ptr p 960) 8 := by
    have rv : reg y .x12 = p.state := reg_value stateY (by decide)
    change (⟨address b 56, fetchWidth (address b 56) 56, [(.read, reg y .x12+960, 8)]⟩ : Event) = _
    rw [rv]
    rfl
  have usedRead : readLE (stateBytes (bytes a y) p) 960 8 = used :=
    congrArg (fun m => readLE (stateBytes m p) 960 8) (bytes_mem_congr same)
  have a6 := load_state8 entry (off := 56) (src := 12) (dst := 16) (d := 960) step5.2 (by decide)
    (by decide) (by decide) stateY 960 rfl rfl (extent_fixed a) (by decide) usedRead obs56
  have sizeZ : HasWord z 15 (BitVec.ofNat 64 (blockBytes anchor.order)) :=
    word_set_keep (word_set (by decide) _) (by decide)
  have a7 := one_sub entry (off := 60) (lhs := 16) (rhs := 15) (dst := 16) a6.2 (by decide)
    (by decide) (by decide) (by decide) _ _ (word_set (by decide) _) sizeZ rfl
  have debitWord : BitVec.ofNat 64 used - BitVec.ofNat 64 (blockBytes anchor.order) = BitVec.ofNat 64 debit :=
    subtract_word (release_used_fits a.heap member allocated)
  have step7 : Tracked b [plain p 60] z q ∧ At (a := a) load q 64 := by simpa only [debitWord] using a7
  have stateQ : HasWord q 12 p.state := word_set_keep (word_set_keep stateY (by decide)) (by decide)
  have usedFit : used < 2^64 := by
    have eq : (mappedBytes (mapping a a.initial) (ptr p 960) 8).toNat = used :=
      state_word entry.leases (extent_fixed a) (by decide)
    rw [← eq]
    exact (mappedBytes _ _ _).isLt
  have obs64 : observe (address b 64) 64 q = writeEvent p 64 (ptr p 960) 8 := by
    have rv : reg q .x12 = p.state := reg_value stateQ (by decide)
    change (⟨address b 64, fetchWidth (address b 64) 64, [(.write, reg q .x12+960, 8)]⟩ : Event) = _
    rw [rv]
    rfl
  have a8 := store_state8 entry (off := 64) (bas := 12) (src := 16) (d := 960) (value := debit)
    step7.2 (by decide) (by decide) (by decide) stateQ (word_set (by decide) _) 960 rfl rfl
    (extent_fixed a) (by decide) (by dsimp [debit]; omega) obs64
  have trace := tracked_append step1.1 <| tracked_append step2.1 <| tracked_append a3.1 <|
    tracked_append a4.1 <| tracked_append step5.1 <| tracked_append a6.1 (tracked_append step7.1 a8.1)
  refine ⟨t, trace, ⟨a8.2.1, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact word_store_keep (word_set_keep (word_set_keep (word_set_keep (word_set_keep
      (word_set_keep (word_set_keep heapU (by decide)) (by decide)) (by decide)) (by decide))
      (by decide)) (by decide))
  · have h : HasWord u 7 (ptr p 968) := word_set (by decide) _
    exact word_store_keep (word_set_keep (word_set_keep (word_set_keep (word_set_keep
      (word_set_keep (word_set_keep h (by decide)) (by decide)) (by decide)) (by decide))
      (by decide)) (by decide))
  · exact word_store_keep (word_set_keep (word_set_keep (word_set_keep (word_set_keep
      (word_set_keep (word_set_keep ofsU (by decide)) (by decide)) (by decide)) (by decide))
      (by decide)) (by decide))
  · exact word_store_keep (word_set_keep (word_set_keep (word_set_keep orderX (by decide))
      (by decide)) (by decide))
  · exact word_store_keep (word_set_keep (word_set_keep (word_set_keep (word_set_keep
      (word_set_keep (word_set_keep (word_set_keep top (by decide)) (by decide)) (by decide))
      (by decide)) (by decide)) (by decide)) (by decide))
  · have sameBytes := bytes_mem_congr (a := a) (s := q) (t := a.initial) same
    exact a8.2.2.trans (congrArg (absoluteWrites p _) sameBytes)

theorem prefix_execution {a : Invocation} {load : Load .linuxRV} (entry : LoadedEntry load a)
    (anchor : Block)
    (pick : allocatedBlock a.heap (offsetWord (bytes a a.initial) (buffers load.actualEntry a)) = some anchor) :
    let p := buffers load.actualEntry a
    ∃ t, Tracked p.entry (entryTrace p a.heap.start anchor.offset a.heap.top) a.initial t ∧
      LoopCPU (a := a) load t 68 anchor.offset anchor.order ∧
      bytes a t = absoluteWrites p [usedWrite (stateBytes (bytes a a.initial) p) anchor] (bytes a a.initial) := by
  dsimp only
  let p := buffers load.actualEntry a
  obtain ⟨s, sa, point, stateS, wordS, memS⟩ := entry_offset entry
  obtain ⟨member, used, off⟩ := allocatedBlock_spec pick
  have nz := Nat.ne_of_gt (allocatedBlock_pos pick).1
  have at4 : At (a := a) load s 4 := by simpa only [if_neg nz] using point
  have payload : HasWord s 11 (BitVec.ofNat 64 (a.heap.start+anchor.offset+16)) :=
    (congrArg (BitVec.ofNat 64) off) ▸ wordS
  obtain ⟨u, su, at24, offsetU, stateU, heapU, powU, countU, memU⟩ := load_geometry entry at4 stateS payload memS
  obtain ⟨v, sv, at38, topV, memV, keep⟩ := scan_round entry a.heap.top 0 (by simpa using a.heap.maximum)
    at24 powU countU
  obtain ⟨t, st, cpu, memT⟩ := debit_used entry at38 member used
    (keep 12 _ (by decide) (by decide) (by decide) stateU)
    (keep 17 _ (by decide) (by decide) (by decide) heapU)
    (keep 10 _ (by decide) (by decide) (by decide) offsetU)
    (by simpa only [Nat.zero_add] using topV) (memV.trans memU)
  exact ⟨t, tracked_append (tracked_append (tracked_append sa su) sv) st, cpu, memT⟩

end Quic.HeapFree.RISCV64
