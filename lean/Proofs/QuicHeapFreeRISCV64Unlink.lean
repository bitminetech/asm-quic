import Proofs.QuicHeapFreeRISCV64Probe

noncomputable section
namespace Quic.HeapFree.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.HeapAlloc (Bytes Heap Block Write blockBytes readLE headField link)
open Quic.Put24.Contract (Load)

def firstUnlink (start order : Nat) (pair : Option Nat × Option Nat) : Write :=
  ⟨pair.1.elim (headField order) (fun prev => start+prev+8), 8, link pair.2⟩

def secondUnlink (start : Nat) (pair : Option Nat × Option Nat) : List Write :=
  pair.2.toList.map fun next => ⟨start+next+16, 8, link pair.1⟩

def linkTrace (p : Buffers) (d : Nat) : List Event :=
  [readEvent p 98 (ptr p (d+8)) 8, readEvent p 102 (ptr p (d+16)) 8, plain p 106]

def prevTrace (p : Buffers) (start order : Nat) (prev : Option Nat) : List Event :=
  [plain p 108] ++ match prev with
  | none => [plain p 120, plain p 124, writeEvent p 126 (ptr p (headField order)) 8]
  | some n => [plain p 112, writeEvent p 116 (ptr p (start+n+8)) 8, plain p 118]

def nextTrace (p : Buffers) (start : Nat) (next : Option Nat) : List Event :=
  [plain p 128] ++ match next with
  | none => []
  | some n => [plain p 132, writeEvent p 136 (ptr p (start+n+16)) 8]

def linkPair {a : Invocation} (offset order : Nat) : Option Nat × Option Nat :=
  neighbors (a.heap.freeList order) (buddyOffset offset order)

structure LinkCPU {a : Invocation} (load : Load .linuxRV) (s : RAMMachine)
    (off offset order : Nat) : Prop extends ProbeCPU (a := a) load s off offset order where
  next : HasWord s 11 (BitVec.ofNat 64 (link (linkPair (a := a) offset order).2))
  prev : HasWord s 12 (BitVec.ofNat 64 (link (linkPair (a := a) offset order).1))
  sentinel : HasWord s 14 0xffffffffffffffff#64

theorem LinkCPU.keep {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}
    {off dest offset order : Nat} (cpu : LinkCPU (a := a) load s off offset order)
    (atSite : At (a := a) load t dest)
    (keep : ∀ n v, n ≠ 13 → HasWord s n v → HasWord t n v) :
    LinkCPU (a := a) load t dest offset order :=
  ⟨⟨⟨atSite, keep _ _ (by decide) cpu.heapBase, keep _ _ (by decide) cpu.headBase,
    keep _ _ (by decide) cpu.blockOffset, keep _ _ (by decide) cpu.blockOrder,
    keep _ _ (by decide) cpu.top⟩, keep _ _ (by decide) cpu.buddyWord,
    keep _ _ (by decide) cpu.buddyAddr⟩, keep _ _ (by decide) cpu.next,
    keep _ _ (by decide) cpu.prev, keep _ _ (by decide) cpu.sentinel⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem buddy_links {a : Invocation} {load : Load .linuxRV} (entry : LoadedEntry load a)
    {s : RAMMachine} {offset order : Nat} {anchor : Block} {history : List Merge}
    (cpu : ProbeCPU (a := a) load s 98 offset order)
    (h : History a.heap anchor offset order history)
    (view : stateBytes (bytes a s) (buffers load.actualEntry a) =
      applyWrites (prefixWrites a.heap anchor history) (stateBytes (bytes a a.initial) (buffers load.actualEntry a)))
    (member : ⟨buddyOffset offset order, order, true⟩ ∈ a.heap.blocks) :
    let p := buffers load.actualEntry a
    ∃ t, Tracked p.entry (linkTrace p (a.heap.start+buddyOffset offset order)) s t ∧
      LinkCPU (a := a) load t 108 offset order ∧ t.mem = s.mem := by
  dsimp only
  let p := buffers load.actualEntry a
  let d := a.heap.start+buddyOffset offset order
  let pair := linkPair (a := a) offset order
  let u := regStep p.entry 98 s 11 (BitVec.ofNat 64 (link pair.2))
  let v := regStep p.entry 102 u 12 (BitVec.ofNat 64 (link pair.1))
  have bounds : buddyOffset offset order % 8 = 0 ∧ d + 24 ≤ a.extent := block_bounds a.heap member
  have align := a.heap.startAligned
  have links := link_neighbors a.heap member
  have obs98 : observe (address p.entry 98) 98 s = readEvent p 98 (ptr p (d+8)) 8 := by
    change readEvent p 98 (reg s .x16+8) 8 = _
    have rv : reg s .x16 = ptr p d := reg_value cpu.buddyAddr (by decide)
    rw [rv]
    exact congrArg (fun addr => readEvent p 98 addr 8) (ptr_add p d 8)
  have read98 : readLE (stateBytes (bytes a s) p) (d+8) 8 = link pair.2 := by
    rw [view]
    exact (history_links h member rfl 8 (by decide) (by decide)).trans links.1
  have first := load_state8 entry (src := 16) (dst := 11) cpu.atSite (by decide)
    (by decide) (by decide) cpu.buddyAddr 8 rfl (add_immediate p d 8 8 rfl)
    (by dsimp [d] at bounds ⊢; omega) (by dsimp [d] at bounds ⊢; omega) read98 obs98
  have buddyU : HasWord u 16 (ptr p d) := word_set_keep cpu.buddyAddr (by decide)
  have obs102 : observe (address p.entry 102) 102 u = readEvent p 102 (ptr p (d+16)) 8 := by
    change readEvent p 102 (reg u .x16+16) 8 = _
    have rv : reg u .x16 = ptr p d := reg_value buddyU (by decide)
    rw [rv]
    exact congrArg (fun addr => readEvent p 102 addr 8) (ptr_add p d 16)
  have read102 : readLE (stateBytes (bytes a u) p) (d+16) 8 = link pair.1 := by
    have mem : bytes a u = bytes a s := bytes_mem_congr rfl
    rw [mem, view]
    exact (history_links h member rfl 16 (by decide) (by decide)).trans links.2
  have second := load_state8 entry (src := 16) (dst := 12) first.2 (by decide)
    (by decide) (by decide) buddyU 16 rfl (add_immediate p d 16 16 rfl)
    (by dsimp [d] at bounds ⊢; omega) (by dsimp [d] at bounds ⊢; omega) read102 obs102
  have third := one_addi entry (src := 0) (dst := 14) second.2 (by decide)
    (by decide) (by decide) 0 (by rfl) 0xfff#12 rfl
  have keep {n : Nat} {val : Address} (h : HasWord s n val)
      (n11 : xreg n ≠ .x11) (n12 : xreg n ≠ .x12) (n14 : xreg n ≠ .x14) :
      HasWord (regStep p.entry 106 v 14 0xffffffffffffffff#64) n val :=
    word_set_keep (word_set_keep (word_set_keep h n11) n12) n14
  exact ⟨_, tracked_append first.1 (tracked_append second.1 third.1), ⟨⟨⟨third.2,
    keep cpu.heapBase (by decide) (by decide) (by decide),
    keep cpu.headBase (by decide) (by decide) (by decide),
    keep cpu.blockOffset (by decide) (by decide) (by decide),
    keep cpu.blockOrder (by decide) (by decide) (by decide),
    keep cpu.top (by decide) (by decide) (by decide)⟩,
    keep cpu.buddyWord (by decide) (by decide) (by decide),
    keep cpu.buddyAddr (by decide) (by decide) (by decide)⟩,
    word_set_keep (word_set_keep (word_set (by decide) _) (by decide)) (by decide),
    word_set_keep (word_set (by decide) _) (by decide), word_set (by decide) _⟩, rfl⟩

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
    BitVec.ofNat 64 (link n) = 0xffffffffffffffff#64 ↔ n = none := by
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

theorem other13 {n : Nat} (h : n ≠ 13) : xreg n ≠ .x13 := by
  unfold xreg
  split <;> simp_all

theorem link_gate {a : Invocation} {load : Load .linuxRV} (entry : LoadedEntry load a)
    {s : RAMMachine} {off offset order : Nat}
    (cpu : LinkCPU (a := a) load s off offset order)
    (choice : off = 108 ∨ off = 128) :
    let p := buffers load.actualEntry a
    let pair := linkPair (a := a) offset order
    let dest := if off = 108 then (if pair.1 = none then 120 else 112)
                else (if pair.2 = none then 138 else 132)
    ∃ t, Tracked p.entry [plain p off] s t ∧ LinkCPU (a := a) load t dest offset order ∧
      t.mem = s.mem := by
  dsimp only
  let pair := linkPair (a := a) offset order
  have prev (x : Nat) (eq : pair.1 = some x) : x ∈ a.heap.freeList order := neighbors_prev eq
  have next (x : Nat) (eq : pair.2 = some x) : x ∈ a.heap.freeList order := neighbors_next eq
  rcases choice with rfl | rfl
  · rw [if_pos rfl]
    have run := one_branch entry (off := 108) (target := 120) (lhs := 12) (rhs := 14) cpu.atSite
      (by decide) .eq 12 _ _ (by decide) (by decide) cpu.prev cpu.sentinel rfl
      (pc_relative _ _ (by decide)) (by decide)
    have cond : Condition.holds .eq (BitVec.ofNat 64 (link pair.1)) 0xffffffffffffffff#64 =
        decide (pair.1 = none) := by
      change decide (BitVec.ofNat 64 (link pair.1) = 0xffffffffffffffff#64) = _
      by_cases h : pair.1 = none
      · rw [decide_eq_true ((link_sentinel a.heap prev).mpr h), decide_eq_true h]
      · rw [decide_eq_false (fun e => h ((link_sentinel a.heap prev).mp e)), decide_eq_false h]
    change Condition.holds .eq (BitVec.ofNat 64 (link (linkPair (a := a) offset order).1)) 0xffffffffffffffff#64 = decide ((linkPair (a := a) offset order).1 = none) at cond
    by_cases e : (linkPair (a := a) offset order).1 = none
    · simp only [e] at run
      rw [if_pos e]
      exact ⟨_, run.1, cpu.keep run.2 (fun _ _ _ h => word_jump_keep h), rfl⟩
    · simp only [cond, e, decide_false, Bool.false_eq_true, if_false] at run ⊢
      exact ⟨_, run.1, cpu.keep run.2 (fun _ _ _ h => word_skip_keep h), rfl⟩
  · rw [if_neg (by decide : (128 : Nat) ≠ 108)]
    have run := one_branch entry (off := 128) (target := 138) (lhs := 11) (rhs := 14) cpu.atSite
      (by decide) .eq 10 _ _ (by decide) (by decide) cpu.next cpu.sentinel rfl
      (pc_relative _ _ (by decide)) (by decide)
    have cond : Condition.holds .eq (BitVec.ofNat 64 (link pair.2)) 0xffffffffffffffff#64 =
        decide (pair.2 = none) := by
      change decide (BitVec.ofNat 64 (link pair.2) = 0xffffffffffffffff#64) = _
      by_cases h : pair.2 = none
      · rw [decide_eq_true ((link_sentinel a.heap next).mpr h), decide_eq_true h]
      · rw [decide_eq_false (fun e => h ((link_sentinel a.heap next).mp e)), decide_eq_false h]
    change Condition.holds .eq (BitVec.ofNat 64 (link (linkPair (a := a) offset order).2)) 0xffffffffffffffff#64 = decide ((linkPair (a := a) offset order).2 = none) at cond
    by_cases e : (linkPair (a := a) offset order).2 = none
    · simp only [e] at run
      rw [if_pos e]
      exact ⟨_, run.1, cpu.keep run.2 (fun _ _ _ h => word_jump_keep h), rfl⟩
    · simp only [cond, e, decide_false, Bool.false_eq_true, if_false] at run ⊢
      exact ⟨_, run.1, cpu.keep run.2 (fun _ _ _ h => word_skip_keep h), rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem unlink_previous {a : Invocation} {load : Load .linuxRV} (entry : LoadedEntry load a)
    {s : RAMMachine} {offset order : Nat}
    (cpu : LinkCPU (a := a) load s 108 offset order)
    (member : ⟨buddyOffset offset order, order, true⟩ ∈ a.heap.blocks) :
    let p := buffers load.actualEntry a
    let pair := linkPair (a := a) offset order
    ∃ t, Tracked p.entry (prevTrace p a.heap.start order pair.1) s t ∧
      LinkCPU (a := a) load t 128 offset order ∧
      bytes a t = absoluteWrites p [firstUnlink a.heap.start order pair] (bytes a s) := by
  dsimp only
  let p := buffers load.actualEntry a
  let pair := linkPair (a := a) offset order
  have next (x : Nat) (eq : pair.2 = some x) : x ∈ a.heap.freeList order := neighbors_next eq
  have val := link_bound a.heap next
  have bounds := unlink_fits a.heap member (firstUnlink a.heap.start order pair) (by
    unfold firstUnlink unlink
    exact List.mem_cons_self)
  obtain ⟨u, gate, atU, mem⟩ := link_gate entry cpu (.inl rfl)
  change LinkCPU (a := a) load u (if pair.1 = none then 120 else 112) offset order at atU
  have memU : bytes a u = bytes a s := bytes_mem_congr mem
  cases prev : pair.1 with
  | none =>
    have actual : (linkPair (a := a) offset order).1 = none := prev
    rw [if_pos prev] at atU
    let v := regStep p.entry 120 u 13 (BitVec.ofNat 64 (order*8))
    let w := regStep p.entry 124 v 13 (ptr p (headField order))
    have bound := (a.heap.headers _ member).2.1
    change order ≤ a.heap.top at bound
    have max := a.heap.maximum
    have shift := one_slli entry (src := 5) (dst := 13) atU.atSite (by decide)
      (by decide) (by decide) _ atU.blockOrder 3 rfl
    have first : Tracked p.entry [plain p 120] u v ∧ At (a := a) load v 124 := by
      simpa only [show (3 : BitVec 6).toNat = 3 by decide, shift_head_order order (by omega)] using shift
    have heads : HasWord v 7 (ptr p 968) := word_set_keep atU.headBase (by decide)
    have add := one_add entry (off := 124) (lhs := 13) (rhs := 7) (dst := 13) first.2
      (by decide) (by decide) (by decide) (by decide) _ _ (word_set (by decide) _) heads rfl
    have addr : BitVec.ofNat 64 (order*8) + ptr p 968 = ptr p (headField order) := by
      rw [BitVec.add_comm, ptr_add]
      rfl
    have second : Tracked p.entry [plain p 124] v w ∧ At (a := a) load w 126 := by
      simpa only [addr] using add
    have head : HasWord w 13 (ptr p (headField order)) := word_set (by decide) _
    have obs : observe (address p.entry 126) 126 w = writeEvent p 126 (ptr p (headField order)) 8 := by
      have rv : reg w .x13 = ptr p (headField order) := reg_value head (by decide)
      change writeEvent p 126 (reg w .x13) 8 = _
      rw [rv]
    have fit : headField order + 8 ≤ a.extent := by simpa [firstUnlink, prev] using bounds
    have last := store_state8 entry (off := 126) (bas := 13) (src := 11) second.2 (by decide)
      (by decide) (by decide) head
      (word_set_keep (word_set_keep atU.next (by decide)) (by decide))
      0 rfl (add_immediate p _ 0 0 rfl) fit (by unfold headField; omega) val obs
    refine ⟨_, ?_, atU.keep last.2.1 (fun n _ hn h => word_store_keep
      (word_set_keep (word_set_keep h (other13 hn)) (other13 hn))), ?_⟩
    · simpa only [prevTrace, prev] using
        tracked_append gate (tracked_append first.1 (tracked_append second.1 last.1))
    · have m : bytes a w = bytes a u := bytes_mem_congr rfl
      simpa only [firstUnlink, prev, actual, Option.elim_none, Nat.add_zero, m, memU] using last.2.2
  | some n =>
    have actual : (linkPair (a := a) offset order).1 = some n := prev
    have notNone : pair.1 ≠ none := by simp [prev]
    rw [if_neg notNone] at atU
    let v := regStep p.entry 112 u 13 (ptr p (a.heap.start+n))
    have add := one_add entry (off := 112) (lhs := 17) (rhs := 12) (dst := 13) atU.atSite
      (by decide) (by decide) (by decide) (by decide) _ _ atU.heapBase atU.prev rfl
    change Tracked p.entry [plain p 112] u (regStep p.entry 112 u 13
      (ptr p a.heap.start + BitVec.ofNat 64 (link pair.1))) ∧ At (a := a) load
      (regStep p.entry 112 u 13 (ptr p a.heap.start + BitVec.ofNat 64 (link pair.1))) 116 at add
    have first : Tracked p.entry [plain p 112] u v ∧ At (a := a) load v 116 := by
      simpa only [prev, link, ptr_add] using add
    have base : HasWord v 13 (ptr p (a.heap.start+n)) := word_set (by decide) _
    have neighbor : ⟨n, order, true⟩ ∈ a.heap.blocks :=
      (a.heap.listed order).2.2 n (neighbors_prev prev)
    have al : n % 8 = 0 := (block_bounds a.heap neighbor).1
    have align := a.heap.startAligned
    have obs : observe (address p.entry 116) 116 v = writeEvent p 116 (ptr p (a.heap.start+n+8)) 8 := by
      have rv : reg v .x13 = ptr p (a.heap.start+n) := reg_value base (by decide)
      change writeEvent p 116 (reg v .x13+8) 8 = _
      rw [rv]
      exact congrArg (fun addr => writeEvent p 116 addr 8) (ptr_add p (a.heap.start+n) 8)
    have fit : a.heap.start+n+8+8 ≤ a.extent := by simpa [firstUnlink, prev] using bounds
    have second := store_state8 entry (off := 116) (bas := 13) (src := 11) first.2 (by decide)
      (by decide) (by decide) base (word_set_keep atU.next (by decide))
      8 rfl (add_immediate p _ 8 8 rfl) fit (by omega) val obs
    have last := one_jal entry (off := 118) (dest := 128) second.2.1 (by decide) 10 rfl
      (pc_relative _ _ (by decide)) (by decide)
    refine ⟨_, ?_, atU.keep last.2 (fun n _ hn h => word_jump_keep
      (word_store_keep (word_set_keep h (other13 hn)))), ?_⟩
    · simpa only [prevTrace, prev] using
        tracked_append gate (tracked_append first.1 (tracked_append second.1 last.1))
    · change bytes a (storeStep p.entry 116 v (a.physical (ptr p (a.heap.start+n+8))) 8
        (BitVec.ofNat 64 (link pair.2))) = _
      have m : bytes a v = bytes a u := bytes_mem_congr rfl
      simpa only [firstUnlink, prev, actual, Option.elim_some, m, memU] using second.2.2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem unlink_next {a : Invocation} {load : Load .linuxRV} (entry : LoadedEntry load a)
    {s : RAMMachine} {offset order : Nat}
    (cpu : LinkCPU (a := a) load s 128 offset order) :
    let p := buffers load.actualEntry a
    let pair := linkPair (a := a) offset order
    ∃ t, Tracked p.entry (nextTrace p a.heap.start pair.2) s t ∧
      ProbeCPU (a := a) load t 138 offset order ∧
      bytes a t = absoluteWrites p (secondUnlink a.heap.start pair) (bytes a s) := by
  dsimp only
  let p := buffers load.actualEntry a
  let pair := linkPair (a := a) offset order
  have previous (x : Nat) (eq : pair.1 = some x) : x ∈ a.heap.freeList order := neighbors_prev eq
  obtain ⟨u, gate, atU, mem⟩ := link_gate entry cpu (.inr rfl)
  change LinkCPU (a := a) load u (if pair.2 = none then 138 else 132) offset order at atU
  have memU : bytes a u = bytes a s := bytes_mem_congr mem
  cases next : pair.2 with
  | none =>
    rw [if_pos next] at atU
    have actual : (linkPair (a := a) offset order).2 = none := next
    refine ⟨u, ?_, atU.toProbeCPU, ?_⟩
    · simpa only [nextTrace, List.append_nil] using gate
    · simpa only [secondUnlink, actual, Option.toList, List.map_nil, absoluteWrites, applyWrites, List.foldl_nil] using memU
  | some n =>
    have actual : (linkPair (a := a) offset order).2 = some n := next
    rw [if_neg (by simp [next] : pair.2 ≠ none)] at atU
    let v := regStep p.entry 132 u 13 (ptr p (a.heap.start+n))
    have add := one_add entry (off := 132) (lhs := 17) (rhs := 11) (dst := 13) atU.atSite
      (by decide) (by decide) (by decide) (by decide) _ _ atU.heapBase atU.next rfl
    change Tracked p.entry [plain p 132] u (regStep p.entry 132 u 13
      (ptr p a.heap.start + BitVec.ofNat 64 (link pair.2))) ∧ At (a := a) load
      (regStep p.entry 132 u 13 (ptr p a.heap.start + BitVec.ofNat 64 (link pair.2))) 136 at add
    have first : Tracked p.entry [plain p 132] u v ∧ At (a := a) load v 136 := by
      simpa only [next, link, ptr_add] using add
    have base : HasWord v 13 (ptr p (a.heap.start+n)) := word_set (by decide) _
    have neighbor : ⟨n, order, true⟩ ∈ a.heap.blocks :=
      (a.heap.listed order).2.2 n (neighbors_next next)
    have bounds : n % 8 = 0 ∧ a.heap.start+n+24 ≤ a.extent := block_bounds a.heap neighbor
    have align := a.heap.startAligned
    have obs : observe (address p.entry 136) 136 v = writeEvent p 136 (ptr p (a.heap.start+n+16)) 8 := by
      have rv : reg v .x13 = ptr p (a.heap.start+n) := reg_value base (by decide)
      change writeEvent p 136 (reg v .x13+16) 8 = _
      rw [rv]
      exact congrArg (fun addr => writeEvent p 136 addr 8) (ptr_add p (a.heap.start+n) 16)
    have last := store_state8 entry (off := 136) (bas := 13) (src := 12) first.2 (by decide)
      (by decide) (by decide) base (word_set_keep atU.prev (by decide))
      16 rfl (add_immediate p _ 16 16 rfl) (by omega) (by omega) (link_bound a.heap previous) obs
    refine ⟨_, ?_, (atU.keep last.2.1 (fun n _ hn h => word_store_keep (word_set_keep h (other13 hn)))).toProbeCPU, ?_⟩
    · simpa only [nextTrace, actual] using tracked_append gate (tracked_append first.1 last.1)
    · have m : bytes a v = bytes a u := bytes_mem_congr rfl
      simpa only [secondUnlink, actual, Option.toList, List.map_cons, List.map_nil, m, memU] using last.2.2

end Quic.HeapFree.RISCV64
