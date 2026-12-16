import Proofs.QuicHeapFreeRISCV64Loop

noncomputable section
namespace Quic.HeapFree.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.HeapAlloc (Bytes Heap Block Write blockBytes readLE headField link noBlock)
open Quic.Put24.Contract (Load)

def pushHeaders (p : Buffers) (d : Nat) : List Event :=
  [plain p 152, writeEvent p 156 (ptr p d) 4, plain p 160,
   writeEvent p 162 (ptr p (d+4)) 4, plain p 164, plain p 168]

def pushLinks (p : Buffers) (d order : Nat) : List Event :=
  [readEvent p 170 (ptr p (headField order)) 8, writeEvent p 172 (ptr p (d+8)) 8,
   plain p 174, writeEvent p 176 (ptr p (d+16)) 8]

def pushTail (p : Buffers) (start order : Nat) (head : Option Nat) : List Event :=
  [plain p 178] ++ (head.toList.flatMap fun n => [plain p 182, writeEvent p 186 (ptr p (start+n+16)) 8]) ++
  [writeEvent p 188 (ptr p (headField order)) 8] ++ returnTrace p

def pushTrace (p : Buffers) (start offset order : Nat) (head : Option Nat) : List Event :=
  pushHeaders p (start+offset) ++ pushLinks p (start+offset) order ++ pushTail p start order head

def headerWrites (d order : Nat) : List Write := [⟨d,4,order⟩, ⟨d+4,4,1⟩]

def linkWrites (d : Nat) (head : Option Nat) : List Write :=
  [⟨d+8,8,link head⟩, ⟨d+16,8,noBlock⟩]

def tailWrites (start offset order : Nat) (head : Option Nat) : List Write :=
  head.toList.map (fun n => ⟨start+n+16,8,offset⟩) ++ [⟨headField order,8,offset⟩]

structure PushCPU {a : Invocation} (load : Load .linuxRV) (s : RAMMachine)
    (off offset order : Nat) : Prop where
  atSite : At (a := a) load s off
  heapBase : HasWord s 17 (ptr (buffers load.actualEntry a) a.heap.start)
  blockOffset : HasWord s 10 (BitVec.ofNat 64 offset)
  blockAddr : HasWord s 14 (ptr (buffers load.actualEntry a) (a.heap.start+offset))
  headAddr : HasWord s 13 (ptr (buffers load.actualEntry a) (headField order))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 6000 in
theorem push_headers {a : Invocation} {load : Load .linuxRV} (entry : LoadedEntry load a)
    {s : RAMMachine} {offset order : Nat} (cpu : LoopCPU (a := a) load s 152 offset order)
    (fits : a.heap.start+offset+24 ≤ a.extent) (align : offset % 8 = 0) (bound : order < 64) :
    let p := buffers load.actualEntry a
    let d := a.heap.start+offset
    ∃ t, Tracked p.entry (pushHeaders p d) s t ∧ PushCPU (a := a) load t 170 offset order ∧
      bytes a t = absoluteWrites p (headerWrites d order) (bytes a s) := by
  dsimp only
  let p := buffers load.actualEntry a
  let d := a.heap.start+offset
  let u := regStep p.entry 152 s 14 (ptr p d)
  have baseAlign := a.heap.startAligned
  have add := one_add entry (off := 152) (lhs := 17) (rhs := 10) (dst := 14) cpu.atSite
    (by decide) (by decide) (by decide) (by decide) _ _ cpu.heapBase cpu.blockOffset rfl
  have a1 : Tracked p.entry [plain p 152] s u ∧ At (a := a) load u 156 := by
    simpa only [ptr_add] using add
  have base : HasWord u 14 (ptr p d) := word_set (by decide) _
  have obs156 : observe (address p.entry 156) 156 u = writeEvent p 156 (ptr p d) 4 := by
    have rv : reg u .x14 = ptr p d := reg_value base (by decide)
    change writeEvent p 156 (reg u .x14) 4 = _
    rw [rv]
  have a2 := store_state4 entry (off := 156) (bas := 14) (src := 5) a1.2 (by decide)
    (by decide) (by decide) base (word_set_keep cpu.blockOrder (by decide))
    0 rfl (add_immediate p d 0 0 rfl) (by dsimp [d]; omega) (by dsimp [d]; omega) (by omega) obs156
  let v := storeStep p.entry 156 u (a.physical (ptr p d)) 4 (BitVec.ofNat 32 order)
  let w := regStep p.entry 160 v 15 1
  have a3 : Tracked p.entry [plain p 160] v w ∧ At (a := a) load w 162 :=
    one_addi entry (off := 160) (src := 0) (dst := 15) a2.2.1
      (by decide) (by decide) (by decide) 0 (by rfl) 1 rfl
  have baseW : HasWord w 14 (ptr p d) := word_set_keep (word_store_keep base) (by decide)
  have obs162 : observe (address p.entry 162) 162 w = writeEvent p 162 (ptr p (d+4)) 4 := by
    have rv : reg w .x14 = ptr p d := reg_value baseW (by decide)
    change writeEvent p 162 (reg w .x14+4) 4 = _
    rw [rv]
    exact congrArg (fun addr => writeEvent p 162 addr 4) (ptr_add p d 4)
  have a4 := store_state4 entry (off := 162) (bas := 14) (src := 15) a3.2
    (by decide) (by decide) (by decide) baseW (word_set (by decide) 1)
    4 rfl (add_immediate p d 4 4 rfl) (by dsimp [d]; omega) (by dsimp [d]; omega) (by decide) obs162
  let x := storeStep p.entry 162 w (a.physical (ptr p (d+4))) 4 1
  let y := regStep p.entry 164 x 13 (BitVec.ofNat 64 (order*8))
  have keep {n : Nat} {v : Address} (h : HasWord s n v) (n14 : xreg n ≠ .x14)
      (n15 : xreg n ≠ .x15) : HasWord x n v :=
    word_store_keep (word_set_keep (word_store_keep (word_set_keep h n14)) n15)
  have shift := one_slli entry (off := 164) (src := 5) (dst := 13) a4.2.1 (by decide)
    (by decide) (by decide) _ (keep cpu.blockOrder (by decide) (by decide)) 3 rfl
  have a5 : Tracked p.entry [plain p 164] x y ∧ At (a := a) load y 168 := by
    simpa only [show (3 : BitVec 6).toNat = 3 by decide, shift_head_order order bound] using shift
  have addHead := one_add entry (off := 168) (lhs := 13) (rhs := 7) (dst := 13) a5.2
    (by decide) (by decide) (by decide) (by decide) _ _ (word_set (by decide) _)
    (word_set_keep (keep cpu.headBase (by decide) (by decide)) (by decide)) rfl
  have sum : BitVec.ofNat 64 (order*8) + ptr p 968 = ptr p (headField order) := by
    rw [BitVec.add_comm, ptr_add]
    rfl
  rw [sum] at addHead
  refine ⟨_, tracked_append a1.1 (tracked_append a2.1 (tracked_append a3.1 (tracked_append a4.1
    (tracked_append a5.1 addHead.1)))), ⟨addHead.2,
    word_set_keep (word_set_keep (keep cpu.heapBase (by decide) (by decide)) (by decide)) (by decide),
    word_set_keep (word_set_keep (keep cpu.blockOffset (by decide) (by decide)) (by decide)) (by decide),
    word_set_keep (word_set_keep (word_store_keep baseW) (by decide)) (by decide),
    word_set (by decide) _⟩, ?_⟩
  have mU : bytes a u = bytes a s := bytes_mem_congr rfl
  have mW : bytes a w = bytes a v := bytes_mem_congr rfl
  change bytes a x = _
  have mV : bytes a v = absoluteWrites p [⟨d,4,order⟩] (bytes a u) := a2.2.2
  have mX : bytes a x = absoluteWrites p [⟨d+4,4,1⟩] (bytes a w) := a4.2.2
  rw [mX, mW, mV, mU, ← absolute_append]
  rfl

structure PushLinkCPU {a : Invocation} (load : Load .linuxRV) (s : RAMMachine)
    (off offset order : Nat) : Prop extends PushCPU (a := a) load s off offset order where
  old : HasWord s 15 (BitVec.ofNat 64 (link (a.heap.freeList order).head?))
  sentinel : HasWord s 11 0xffffffffffffffff#64

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 6000 in
theorem push_links {a : Invocation} {load : Load .linuxRV} (entry : LoadedEntry load a)
    {s : RAMMachine} {offset order : Nat} (cpu : PushCPU (a := a) load s 170 offset order)
    (fits : a.heap.start+offset+24 ≤ a.extent) (align : offset % 8 = 0)
    (headFit : headField order+8 ≤ a.extent)
    (headRead : readLE (stateBytes (bytes a s) (buffers load.actualEntry a)) (headField order) 8 =
      link (a.heap.freeList order).head?) :
    let p := buffers load.actualEntry a
    let d := a.heap.start+offset
    ∃ t, Tracked p.entry (pushLinks p d order) s t ∧ PushLinkCPU (a := a) load t 178 offset order ∧
      bytes a t = absoluteWrites p (linkWrites d (a.heap.freeList order).head?) (bytes a s) := by
  dsimp only
  let p := buffers load.actualEntry a
  let d := a.heap.start+offset
  let head := (a.heap.freeList order).head?
  let u := regStep p.entry 170 s 15 (BitVec.ofNat 64 (link head))
  have baseAlign := a.heap.startAligned
  have obs170 : observe (address p.entry 170) 170 s = readEvent p 170 (ptr p (headField order)) 8 := by
    have rv : reg s .x13 = ptr p (headField order) := reg_value cpu.headAddr (by decide)
    change readEvent p 170 (reg s .x13) 8 = _
    rw [rv]
  have first := load_state8 entry (off := 170) (src := 13) (dst := 15) cpu.atSite (by decide)
    (by decide) (by decide) cpu.headAddr 0 rfl (add_immediate p _ 0 0 rfl) headFit
    (by unfold headField; omega) headRead obs170
  have blockU : HasWord u 14 (ptr p d) := word_set_keep cpu.blockAddr (by decide)
  have oldU : HasWord u 15 (BitVec.ofNat 64 (link head)) := word_set (by decide) _
  have obs172 : observe (address p.entry 172) 172 u = writeEvent p 172 (ptr p (d+8)) 8 := by
    have rv : reg u .x14 = ptr p d := reg_value blockU (by decide)
    change writeEvent p 172 (reg u .x14+8) 8 = _
    rw [rv]
    exact congrArg (fun addr => writeEvent p 172 addr 8) (ptr_add p d 8)
  have second := store_state8 entry (off := 172) (bas := 14) (src := 15) first.2 (by decide)
    (by decide) (by decide) blockU oldU 8 rfl (add_immediate p d 8 8 rfl)
    (by dsimp [d]; omega) (by dsimp [d]; omega) (link_bound a.heap (fun _ => List.mem_of_head?)) obs172
  let v := storeStep p.entry 172 u (a.physical (ptr p (d+8))) 8 (BitVec.ofNat 64 (link head))
  let w := regStep p.entry 174 v 11 0xffffffffffffffff#64
  have third : Tracked p.entry [plain p 174] v w ∧ At (a := a) load w 176 :=
    one_addi entry (off := 174) (src := 0) (dst := 11) second.2.1 (by decide)
      (by decide) (by decide) 0 (by rfl) 0xfff#12 rfl
  have blockW : HasWord w 14 (ptr p d) := word_set_keep (word_store_keep blockU) (by decide)
  have obs176 : observe (address p.entry 176) 176 w = writeEvent p 176 (ptr p (d+16)) 8 := by
    have rv : reg w .x14 = ptr p d := reg_value blockW (by decide)
    change writeEvent p 176 (reg w .x14+16) 8 = _
    rw [rv]
    exact congrArg (fun addr => writeEvent p 176 addr 8) (ptr_add p d 16)
  have last := store_state8 entry (off := 176) (bas := 14) (src := 11) (value := noBlock)
    third.2 (by decide) (by decide) (by decide) blockW (word_set (by decide) _)
    16 rfl (add_immediate p d 16 16 rfl) (by dsimp [d]; omega) (by dsimp [d]; omega) (by decide) obs176
  refine ⟨_, tracked_append first.1 (tracked_append second.1 (tracked_append third.1 last.1)),
    ⟨⟨last.2.1,
      word_store_keep (word_set_keep (word_store_keep (word_set_keep cpu.heapBase (by decide))) (by decide)),
      word_store_keep (word_set_keep (word_store_keep (word_set_keep cpu.blockOffset (by decide))) (by decide)),
      word_store_keep blockW,
      word_store_keep (word_set_keep (word_store_keep (word_set_keep cpu.headAddr (by decide))) (by decide))⟩,
      word_store_keep (word_set_keep (word_store_keep oldU) (by decide)),
      word_store_keep (word_set (by decide) _)⟩, ?_⟩
  have mU : bytes a u = bytes a s := bytes_mem_congr rfl
  have mW : bytes a w = bytes a v := bytes_mem_congr rfl
  have mV : bytes a v = absoluteWrites p [⟨d+8,8,link head⟩] (bytes a u) := second.2.2
  rw [last.2.2, mW, mV, mU, ← absolute_append]
  rfl

theorem publish_head {a : Invocation} {load : Load .linuxRV} (entry : LoadedEntry load a)
    {s : RAMMachine} {offset order : Nat} (atSite : At (a := a) load s 188)
    (head : HasWord s 13 (ptr (buffers load.actualEntry a) (headField order)))
    (offsetWord : HasWord s 10 (BitVec.ofNat 64 offset))
    (fit : headField order+8 ≤ a.extent) (offFit : offset < 2^64) :
    let p := buffers load.actualEntry a
    ∃ t, Tracked p.entry [writeEvent p 188 (ptr p (headField order)) 8] s t ∧
      At (a := a) load t 190 ∧
      bytes a t = absoluteWrites p [⟨headField order,8,offset⟩] (bytes a s) := by
  let p := buffers load.actualEntry a
  have obs : observe (address p.entry 188) 188 s = writeEvent p 188 (ptr p (headField order)) 8 := by
    have rv : reg s .x13 = ptr p (headField order) := reg_value head (by decide)
    change writeEvent p 188 (reg s .x13) 8 = _
    rw [rv]
  have pub := store_state8 entry atSite (by decide) (by decide) (by decide) head offsetWord 0
    rfl (add_immediate p _ 0 0 rfl) fit (by unfold headField; omega) offFit obs
  exact ⟨_, pub.1, pub.2.1, pub.2.2⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 6000 in
theorem push_tail {a : Invocation} {load : Load .linuxRV} (entry : LoadedEntry load a)
    {s : RAMMachine} {offset order : Nat} (cpu : PushLinkCPU (a := a) load s 178 offset order)
    (headFit : headField order+8 ≤ a.extent) (offFit : offset < 2^64) :
    let p := buffers load.actualEntry a
    let head := (a.heap.freeList order).head?
    ∃ t, Tracked p.entry (pushTail p a.heap.start order head) s t ∧
      t.regs.get? .PC = some (returnPC load) ∧ t.regs.get? .x1 = some (returnPC load) ∧
      ResidentFrame a.footprint a.initial t ∧ reg t .x10 = 0 ∧
      bytes a t = absoluteWrites p (tailWrites a.heap.start offset order head) (bytes a s) := by
  dsimp only
  let p := buffers load.actualEntry a
  let head := (a.heap.freeList order).head?
  have gate := one_branch entry (off := 178) (target := 188) (lhs := 15) (rhs := 11) cpu.atSite
    (by decide) .eq 10 _ _ (by decide) (by decide) cpu.old cpu.sentinel rfl
    (pc_relative _ _ (by decide)) (by decide)
  have sentinel : BitVec.ofNat 64 (link head) = 0xffffffffffffffff#64 ↔ head = none :=
    link_sentinel a.heap (fun _ => List.mem_of_head?)
  cases hh : head with
  | none =>
    have eq := sentinel.mpr hh
    have test : Condition.holds .eq (BitVec.ofNat 64 (link (a.heap.freeList order).head?)) 0xffffffffffffffff#64 = true :=
      decide_eq_true eq
    simp only [test, if_true] at gate
    obtain ⟨v, pub, atV, memV⟩ := publish_head entry gate.2 (word_jump_keep cpu.headAddr)
      (word_jump_keep cpu.blockOffset) headFit offFit
    obtain ⟨t, ret, pc, ra, frame, status, memT⟩ := zero_return entry atV
    have actual : (a.heap.freeList order).head? = none := hh
    refine ⟨t, ?_, pc, ra, frame, status, ?_⟩
    · simpa only [pushTail, actual, Option.toList, List.flatMap_nil, List.append_nil, List.append_assoc] using
        tracked_append gate.1 (tracked_append pub ret)
    · rw [bytes_mem_congr memT, memV]
      simp only [tailWrites, actual, Option.toList, List.map_nil, List.nil_append]
      rfl
  | some n =>
    have ne : BitVec.ofNat 64 (link head) ≠ 0xffffffffffffffff#64 := fun eq => by
      have bad := sentinel.mp eq
      rw [hh] at bad
      cases bad
    have test : Condition.holds .eq (BitVec.ofNat 64 (link (a.heap.freeList order).head?)) 0xffffffffffffffff#64 = false :=
      decide_eq_false ne
    simp only [test, Bool.false_eq_true, if_false] at gate
    let u := skipStep p.entry 178 s
    let v := regStep p.entry 182 u 11 (ptr p (a.heap.start+n))
    have add := one_add entry (off := 182) (lhs := 17) (rhs := 15) (dst := 11) gate.2
      (by decide) (by decide) (by decide) (by decide) _ _
      (word_skip_keep cpu.heapBase) (word_skip_keep cpu.old) rfl
    change Tracked p.entry [plain p 182] u (regStep p.entry 182 u 11
      (ptr p a.heap.start + BitVec.ofNat 64 (link head))) ∧ At (a := a) load
      (regStep p.entry 182 u 11 (ptr p a.heap.start + BitVec.ofNat 64 (link head))) 186 at add
    have step : Tracked p.entry [plain p 182] u v ∧ At (a := a) load v 186 := by
      simpa only [hh, link, ptr_add] using add
    have neighbor : ⟨n, order, true⟩ ∈ a.heap.blocks :=
      (a.heap.listed order).2.2 n (List.mem_of_head? hh)
    have bounds : n % 8 = 0 ∧ a.heap.start+n+24 ≤ a.extent := block_bounds a.heap neighbor
    have align := a.heap.startAligned
    have base : HasWord v 11 (ptr p (a.heap.start+n)) := word_set (by decide) _
    have obs : observe (address p.entry 186) 186 v = writeEvent p 186 (ptr p (a.heap.start+n+16)) 8 := by
      have rv : reg v .x11 = ptr p (a.heap.start+n) := reg_value base (by decide)
      change writeEvent p 186 (reg v .x11+16) 8 = _
      rw [rv]
      exact congrArg (fun addr => writeEvent p 186 addr 8) (ptr_add p (a.heap.start+n) 16)
    have old := store_state8 entry (off := 186) (bas := 11) (src := 10) step.2 (by decide)
      (by decide) (by decide) base (word_set_keep (word_skip_keep cpu.blockOffset) (by decide))
      16 rfl (add_immediate p _ 16 16 rfl) (by omega) (by omega) offFit obs
    obtain ⟨w, pub, atW, memW⟩ := publish_head entry old.2.1
      (word_store_keep (word_set_keep (word_skip_keep cpu.headAddr) (by decide)))
      (word_store_keep (word_set_keep (word_skip_keep cpu.blockOffset) (by decide))) headFit offFit
    obtain ⟨t, ret, pc, ra, frame, status, memT⟩ := zero_return entry atW
    have actual : (a.heap.freeList order).head? = some n := hh
    refine ⟨t, ?_, pc, ra, frame, status, ?_⟩
    · simpa only [pushTail, actual, Option.toList, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.append_assoc] using
        tracked_append gate.1 (tracked_append step.1 (tracked_append old.1 (tracked_append pub ret)))
    · rw [bytes_mem_congr memT, memW, old.2.2, bytes_mem_congr (show v.mem = s.mem from rfl), ← absolute_append]
      simp only [tailWrites, actual, Option.toList, List.map_cons, List.map_nil]

theorem push_round {a : Invocation} {load : Load .linuxRV} (entry : LoadedEntry load a)
    {s : RAMMachine} {offset order : Nat} {anchor : Block} {history : List Merge}
    (cpu : LoopCPU (a := a) load s 152 offset order)
    (h : History a.heap anchor offset order history)
    (view : stateBytes (bytes a s) (buffers load.actualEntry a) =
      applyWrites (prefixWrites a.heap anchor history) (stateBytes (bytes a a.initial) (buffers load.actualEntry a)))
    (fit : a.heap.start+offset+24 ≤ a.extent) (offFit : offset < 2^64) :
    let p := buffers load.actualEntry a
    ∃ t, Tracked p.entry (pushTrace p a.heap.start offset order (a.heap.freeList order).head?) s t ∧
      t.regs.get? .PC = some (returnPC load) ∧ t.regs.get? .x1 = some (returnPC load) ∧
      ResidentFrame a.footprint a.initial t ∧ reg t .x10 = 0 ∧
      bytes a t = absoluteWrites p (push a.heap.start (a.heap.freeList order) offset order) (bytes a s) := by
  dsimp only
  let p := buffers load.actualEntry a
  have k := Nat.lt_of_le_of_lt h.aligned.orderBound a.heap.maximum
  have small := Quic.HeapAlloc.head_fits k
  have startLo := a.heap.containsHeap.1
  have endHi := a.heap.containsHeap.2
  have headFit : headField order+8 ≤ a.extent := by omega
  have minOrder := (a.heap.headers anchor h.anchorMember).1
  have mult : 8 ∣ blockBytes order := by
    change 2^3 ∣ 2^order
    apply Nat.pow_dvd_pow
    have lower := h.orderLower
    have lo : 3 ≤ Quic.HeapAlloc.minimumOrder := by decide
    omega
  have offAligned : offset % 8 = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.dvd_trans mult h.aligned.aligned)
  obtain ⟨u, su, cpuU, memU⟩ := push_headers entry cpu fit offAligned k
  have headRead : readLE (stateBytes (bytes a u) p) (headField order) 8 =
      link (a.heap.freeList order).head? := by
    rw [memU, restrict_absolute, read_unchanged, view]
    · exact history_head h
    · intro w hit
      simp only [headerWrites, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl <;> exact Or.inr (by dsimp; omega)
  obtain ⟨v, sv, cpuV, memV⟩ := push_links entry cpuU fit offAligned headFit headRead
  obtain ⟨t, st, pc, ra, frame, status, memT⟩ := push_tail entry cpuV headFit offFit
  refine ⟨t, ?_, pc, ra, frame, status, ?_⟩
  · simpa only [pushTrace, List.append_assoc] using tracked_append su (tracked_append sv st)
  · rw [memT, memV, memU, ← absolute_append, ← absolute_append]
    rfl

end Quic.HeapFree.RISCV64
