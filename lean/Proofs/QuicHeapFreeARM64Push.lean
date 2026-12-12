import Proofs.QuicHeapFreeARM64ListWrite

namespace Quic.HeapFree.ARM64

open Arm64 Quic.Baseline Registered
open Quic.HeapAlloc (Bytes Heap Write headField link)
open Quic.HeapAlloc.ARM64 (putReg putReg_same putReg_other)

def headerTrace (p : Buffers) (d : Nat) : List Event :=
  [plain p 45, writeEvent p 46 d 4, plain p 47, writeEvent p 48 (d+4) 4]

structure PushCPU {m : Bytes} {extent : Nat} (p : Buffers)
    (heap : Heap m extent) (s : State) (site offset order : Nat) : Prop extends
    BlockCPU p heap s site offset order where
  headerAddr : reg s 14 = ptr p (heap.start + offset)

set_option maxHeartbeats 1200000 in
theorem push_headers {p : Buffers} {m : Bytes} {heap : Heap m p.extent}
    {s : State} {offset order : Nat}
    (cpu : BlockCPU p heap s 45 offset order) (scope : RAM p s.mem) (live : s.status = .Running)
    (fit : heap.start + offset + 24 ≤ p.extent) (ord : order ≤ heap.top) :
    let d := heap.start + offset
    ∃ t, Steps p.entry (headerTrace p d) s t ∧ PushCPU p heap t 49 offset order ∧
      RAM p t.mem ∧ bytes t.mem = absoluteWrites p [⟨d, 4, order⟩, ⟨d+4, 4, 1⟩] (bytes s.mem) ∧
      Preserved s t := by
  dsimp only
  let d := heap.start + offset
  let a := (putReg s 14 (ptr p d)).advancePC
  let b := (a.setMem (a.mem.write32 (ptr p d) (BitVec.ofNat 32 order))).advancePC
  let c := (putReg b 17 1).advancePC
  let t := (c.setMem (c.mem.write32 (ptr p (d+4)) 1)).advancePC
  have ea : run p.entry 45 s = a := by
    rw [effect45, cpu.heapBase, cpu.offsetWord, ptr_add]
  have pcA : a.pc = pcAt p.entry 46 := pc_put cpu.pc 14 _
  have ra : reg a 14 = ptr p d := putReg_same s 14 _ (by decide)
  have eqA (r : BitVec 5) (ne : r ≠ 14#5) : reg a r = reg s r := putReg_other s 14 r _ ne
  have fit0 : d + 4 ≤ p.extent := by dsimp [d]; omega
  have fit4 : d + 4 + 4 ≤ p.extent := by dsimp [d]; omega
  have value : order < 2^32 := by have max := heap.maximum; omega
  have allow0 : a.mem.canWrite (reg a 14) 4 = true := by
    rw [ra]
    exact scope.write_state fit0 (by decide)
  have eb : run p.entry 46 a = b := by
    rw [effect46 _ _ allow0, ra, eqA _ (by decide), cpu.orderWord]
    simp [b, BitVec.toNat_ofNat, BitVec.setWidth, Nat.mod_eq_of_lt (show order < 2^64 by omega)]
  have ob : observe p.entry 46 a = writeEvent p 46 d 4 := by
    change (⟨pcAt p.entry 46, 4, [(.write, reg a 14, 4)]⟩ : Event) = _
    rw [ra]
    rfl
  have w0 := advance_store32 (s := a) (i := ⟨46, by decide⟩) scope live pcA fit0 value eb ob
  have rb : RAM p b.mem := w0.2.2.1
  have pcB : b.pc = pcAt p.entry 47 := w0.2.1
  have ec : run p.entry 47 b = c := effect47 _ _
  have pcC : c.pc = pcAt p.entry 48 := pc_put pcB 17 _
  have eqC (r : BitVec 5) (ne : r ≠ 17#5) : reg c r = reg a r := putReg_other b 17 r _ ne
  have rc : reg c 14 + 4 = ptr p (d+4) := by
    rw [eqC _ (by decide), ra]
    exact ptr_add p d 4
  have allow4 : c.mem.canWrite (reg c 14 + 4) 4 = true := by
    rw [rc]
    exact rb.write_state fit4 (by decide)
  have ed : run p.entry 48 c = t := by
    rw [effect48 _ _ allow4, rc, show reg c 17 = 1 from putReg_same b 17 1 (by decide)]
    rfl
  have od : observe p.entry 48 c = writeEvent p 48 (d+4) 4 := by
    change (⟨pcAt p.entry 48, 4, [(.write, reg c 14+4, 4)]⟩ : Event) = _
    rw [rc]
    rfl
  have w4 := advance_store32 (s := c) (i := ⟨48, by decide⟩) (value := 1)
    rb live pcC fit4 (by decide) ed od
  have trace := steps_append (one (s := s) ⟨45, by decide⟩ scope.image live cpu.pc ea) <|
    steps_append w0.1 <| steps_append (one (s := b) ⟨47, by decide⟩ rb.image live pcB ec) w4.1
  have regs (r : BitVec 5) (avoid : r ≠ 14#5) (avoid' : r ≠ 17#5) :
      reg t r = reg s r := (eqC r avoid').trans (eqA r avoid)
  refine ⟨t, trace, ⟨⟨w4.2.1, ?_, ?_, ?_, ?_, ?_⟩, (eqC _ (by decide)).trans ra⟩, w4.2.2.1, ?_, ?_⟩
  · exact (regs _ (by decide) (by decide)).trans cpu.heapBase
  · exact (regs _ (by decide) (by decide)).trans cpu.lists
  · exact (regs _ (by decide) (by decide)).trans cpu.offsetWord
  · exact (regs _ (by decide) (by decide)).trans cpu.orderWord
  · exact (regs _ (by decide) (by decide)).trans cpu.topWord
  · change bytes t.mem = absoluteWrites p ([⟨d, 4, order⟩] ++ [⟨d+4, 4, 1⟩]) (bytes a.mem)
    rw [absolute_append, ← w0.2.2.2.1]
    exact w4.2.2.2.1
  · exact (Preserved.put s 14 _ (by decide)).trans <| (Preserved.advance _).trans <|
      w0.2.2.2.2.trans <| (Preserved.put b 17 1 (by decide)).trans <|
      (Preserved.advance _).trans w4.2.2.2.2

def pushLinkTrace (p : Buffers) (d k : Nat) : List Event :=
  [⟨pcAt p.entry 49, 4, [(.read, ptr p (headField k), 8)]⟩, writeEvent p 50 (d+8) 8,
   plain p 51, writeEvent p 52 (d+16) 8]

structure PushLinkCPU {m : Bytes} {extent : Nat} (p : Buffers)
    (heap : Heap m extent) (s : State) (site offset order : Nat) : Prop extends
    PushCPU p heap s site offset order where
  head : reg s 17 = BitVec.ofNat 64 (link (heap.freeList order).head?)

set_option maxHeartbeats 1200000 in
theorem push_links {p : Buffers} {m : Bytes} {heap : Heap m p.extent}
    {s : State} {offset order : Nat}
    (cpu : PushCPU p heap s 49 offset order) (scope : RAM p s.mem) (live : s.status = .Running)
    (fit : heap.start + offset + 24 ≤ p.extent) (headFit : headField order + 8 ≤ p.extent)
    (headRead : Quic.HeapAlloc.readLE (stateBytes (bytes s.mem) p) (headField order) 8 =
      link (heap.freeList order).head?) :
    let d := heap.start + offset
    let hd := link (heap.freeList order).head?
    ∃ t, Steps p.entry (pushLinkTrace p d order) s t ∧ PushLinkCPU p heap t 53 offset order ∧
      RAM p t.mem ∧ bytes t.mem = absoluteWrites p [⟨d+8, 8, hd⟩,
        ⟨d+16, 8, Quic.HeapAlloc.noBlock⟩] (bytes s.mem) ∧ Preserved s t := by
  dsimp only
  let d := heap.start + offset
  let hd := link (heap.freeList order).head?
  let word := BitVec.ofNat 64 hd
  let a := (putReg s 17 word).advancePC
  let b := (a.setMem (a.mem.write64 (ptr p (d+8)) word)).advancePC
  let c := (putReg b 1 (-1)).advancePC
  let t := (c.setMem (c.mem.write64 (ptr p (d+16)) (-1))).advancePC
  have addr : reg s 13 + (reg s 9 <<< 3) = ptr p (headField order) := by
    rw [cpu.lists, cpu.orderWord, head_address]
  have readPerm : s.mem.canRead (reg s 13 + (reg s 9 <<< 3)) 8 = true := by
    rw [addr]
    exact scope.read_state headFit (by decide)
  have readEq : s.mem.read64 (ptr p (headField order)) = word :=
    exact_word ((read_state64 scope headFit).trans headRead)
  have ea : run p.entry 49 s = a := by rw [effect49 _ _ readPerm, addr, readEq]
  have oa : observe p.entry 49 s = ⟨pcAt p.entry 49, 4, [(.read, ptr p (headField order), 8)]⟩ := by
    change (⟨pcAt p.entry 49, 4, [(.read, reg s 13 + (reg s 9 <<< 3), 8)]⟩ : Event) = _
    rw [addr]
  have pcA : a.pc = pcAt p.entry 50 := pc_put cpu.pc 17 word
  have headA : reg a 17 = word := putReg_same s 17 word (by decide)
  have eqA (r : BitVec 5) (avoid : r ≠ 17#5) : reg a r = reg s r := putReg_other s 17 r word avoid
  have d8 : reg a 14 + 8 = ptr p (d+8) := by
    rw [eqA _ (by decide), cpu.headerAddr]
    exact ptr_add p d 8
  have f8 : d+8+8 ≤ p.extent := by dsimp [d]; omega
  have f16 : d+16+8 ≤ p.extent := fit
  have hdFit : hd < 2^64 := link_bound heap (fun _ => List.mem_of_head?)
  have eb : run p.entry 50 a = b := by
    have allow : a.mem.canWrite (reg a 14 + 8) 8 = true := by
      rw [d8]
      exact scope.write_state f8 (by decide)
    rw [effect50 _ _ allow, d8, headA]
  have ob : observe p.entry 50 a = writeEvent p 50 (d+8) 8 := by
    change (⟨pcAt p.entry 50, 4, [(.write, reg a 14+8, 8)]⟩ : Event) = _
    rw [d8]
    rfl
  have w8 := advance_store64 (s := a) (i := ⟨50, by decide⟩) scope live pcA f8 hdFit eb ob
  have ramB : RAM p b.mem := w8.2.2.1
  have pcB : b.pc = pcAt p.entry 51 := w8.2.1
  have ec : run p.entry 51 b = c := effect51 _ _
  have pcC : c.pc = pcAt p.entry 52 := pc_put pcB 1 _
  have eqC (r : BitVec 5) (avoid : r ≠ 1#5) : reg c r = reg a r := putReg_other b 1 r _ avoid
  have d16 : reg c 14+16 = ptr p (d+16) := by
    rw [eqC _ (by decide), eqA _ (by decide), cpu.headerAddr]
    exact ptr_add p d 16
  have ed : run p.entry 52 c = t := by
    have allow : c.mem.canWrite (reg c 14 + 16) 8 = true := by
      rw [d16]
      exact ramB.write_state f16 (by decide)
    rw [effect52 _ _ allow, d16, show reg c 1 = -1 from putReg_same b 1 _ (by decide)]
  have od : observe p.entry 52 c = writeEvent p 52 (d+16) 8 := by
    change (⟨pcAt p.entry 52, 4, [(.write, reg c 14+16, 8)]⟩ : Event) = _
    rw [d16]
    rfl
  have w16 := advance_store64 (s := c) (i := ⟨52, by decide⟩) (value := Quic.HeapAlloc.noBlock)
    ramB live pcC f16 (by decide) ed od
  have first := oa ▸ one (s := s) ⟨49, by decide⟩ scope.image live cpu.pc ea
  have trace := steps_append first <| steps_append w8.1 <|
    steps_append (one (s := b) ⟨51, by decide⟩ ramB.image live pcB ec) w16.1
  have regs (r : BitVec 5) (avoid : r ≠ 1#5) (avoid' : r ≠ 17#5) :
      reg t r = reg s r := (eqC r avoid).trans (eqA r avoid')
  refine ⟨t, trace, ⟨⟨⟨w16.2.1, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, (eqC _ (by decide)).trans headA⟩,
    w16.2.2.1, ?_, ?_⟩
  · exact (regs _ (by decide) (by decide)).trans cpu.heapBase
  · exact (regs _ (by decide) (by decide)).trans cpu.lists
  · exact (regs _ (by decide) (by decide)).trans cpu.offsetWord
  · exact (regs _ (by decide) (by decide)).trans cpu.orderWord
  · exact (regs _ (by decide) (by decide)).trans cpu.topWord
  · exact (regs _ (by decide) (by decide)).trans cpu.headerAddr
  · change bytes t.mem = absoluteWrites p ([⟨d+8, 8, hd⟩] ++ [⟨d+16, 8, Quic.HeapAlloc.noBlock⟩])
      (bytes a.mem)
    rw [absolute_append, ← w8.2.2.2.1]
    exact w16.2.2.2.1
  · exact (Preserved.put s 17 word (by decide)).trans <| (Preserved.advance _).trans <|
      w8.2.2.2.2.trans <| (Preserved.put b 1 _ (by decide)).trans <|
      (Preserved.advance _).trans w16.2.2.2.2

def pushTailTrace (p : Buffers) (start order : Nat) (head : Option Nat) : List Event :=
  [plain p 53, plain p 54] ++
    (head.toList.flatMap fun n => [plain p 55, writeEvent p 56 (start+n+16) 8]) ++
    [writeEvent p 57 (headField order) 8, plain p 58, plain p 59]

theorem push_gate {p : Buffers} {s : State}
    (scope : RAM p s.mem) (live : s.status = .Running) (pc : s.pc = pcAt p.entry 53) :
    let dest := if reg s (17#5) = 0xffffffffffffffff#64 then 57 else 55
    ∃ t, Steps p.entry [plain p 53, plain p 54] s t ∧
      t.pc = pcAt p.entry dest ∧ t.mem = s.mem ∧ (∀ q, reg t q = reg s q) ∧ Preserved s t := by
  dsimp only
  let u := (s.setPState (AddWithCarry64 (reg s 17) 1 false).2).advancePC
  let dest := if reg s (17#5) = 0xffffffffffffffff#64 then 57 else 55
  let t := u.setPC (pcAt p.entry dest)
  have pcU : u.pc = pcAt p.entry 54 := pc_next pc
  have branch : run p.entry 54 u = t := by
    rw [effect54, sentinel_branch _ _ _ rfl]
    change (if reg s (17#5) = 0xffffffffffffffff#64 then u.setPC (u.pc+12) else u.advancePC) = t
    by_cases absent : reg s (17#5) = 0xffffffffffffffff#64
    · rw [if_pos absent, pcU, show pcAt p.entry 54 + (12 : Word) = pcAt p.entry 57 from pc_plus _ 54 3]
      simp [t, dest, absent]
    · rw [if_neg absent]
      change u.setPC (u.pc + 4) = t
      rw [pcU, show pcAt p.entry 54 + (4 : Word) = pcAt p.entry 55 from pc_plus _ 54 1]
      simp [t, dest, absent]
  exact ⟨t, steps_append (one (s := s) ⟨53, by decide⟩ scope.image live pc (effect53 _ _))
    (one (s := u) ⟨54, by decide⟩ scope.image live pcU branch), rfl, rfl, fun _ => rfl,
    (Preserved.flags _ _).trans <| (Preserved.advance _).trans <| Preserved.setPC _ _⟩

theorem push_old_head {p : Buffers} {s : State} {start head offset : Nat}
    (scope : RAM p s.mem) (live : s.status = .Running) (pc : s.pc = pcAt p.entry 55)
    (base : reg s 8 = ptr p start) (hd : reg s 17 = BitVec.ofNat 64 head)
    (ofs : reg s 12 = BitVec.ofNat 64 offset)
    (fit : start + head + 16 + 8 ≤ p.extent) (word : offset < 2^64) :
    ∃ t, Steps p.entry [plain p 55, writeEvent p 56 (start+head+16) 8] s t ∧
      t.pc = pcAt p.entry 57 ∧ RAM p t.mem ∧
      bytes t.mem = absoluteWrites p [⟨start+head+16, 8, offset⟩] (bytes s.mem) ∧
      (∀ r, r ≠ 1#5 → reg t r = reg s r) ∧ Preserved s t := by
  let u := (putReg s 1 (ptr p (start+head))).advancePC
  have pcU : u.pc = pcAt p.entry 56 := pc_put pc 1 _
  have regU (r : BitVec 5) (avoid : r ≠ 1#5) : reg u r = reg s r := putReg_other s 1 r _ avoid
  have address : reg u 1+16 = ptr p (start+head+16) := by
    rw [show reg u 1 = ptr p (start+head) from putReg_same s 1 _ (by decide)]
    exact ptr_add p (start+head) 16
  have doA : run p.entry 55 s = u := by rw [effect55, base, hd, ptr_add]
  have doB : run p.entry 56 u =
      (u.setMem (u.mem.write64 (ptr p (start+head+16)) (BitVec.ofNat 64 offset))).advancePC := by
    have allow : u.mem.canWrite (reg u 1+16) 8 = true := by
      rw [address]
      exact scope.write_state fit (by decide)
    rw [effect56 _ _ allow, address, regU _ (by decide), ofs]
  have obsB : observe p.entry 56 u = writeEvent p 56 (start+head+16) 8 := by
    change (⟨pcAt p.entry 56, 4, [(.write, reg u 1+16, 8)]⟩ : Event) = _
    rw [address]
    rfl
  have a := one (s := s) ⟨55, by decide⟩ scope.image live pc doA
  have b := advance_store64 (s := u) (i := ⟨56, by decide⟩) scope live pcU fit word doB obsB
  exact ⟨_, steps_append a b.1, b.2.1, b.2.2.1, b.2.2.2.1, regU,
    (Preserved.put s 1 _ (by decide)).trans <| (Preserved.advance _).trans b.2.2.2.2⟩

theorem arm_return {p : Buffers} {s : State} (scope : RAM p s.mem)
    (live : s.status = .Running) (pc : s.pc = pcAt p.entry 58) :
    ∃ t, Steps p.entry [plain p 58, plain p 59] s t ∧
      t.pc = reg s 30 ∧ reg t 0 = 0 ∧ t.mem = s.mem ∧ Preserved s t := by
  let u := (putReg s 0 0).advancePC
  let t := u.setPC (reg s 30)
  have pcU : u.pc = pcAt p.entry 59 := pc_put pc 0 0
  have doB : run p.entry 59 u = t := by
    rw [effect59]
    exact congrArg u.setPC (putReg_other s 0 30 0 (by decide))
  exact ⟨t, steps_append (one (s := s) ⟨58, by decide⟩ scope.image live pc (effect58 _ _))
    (one (s := u) ⟨59, by decide⟩ scope.image live pcU doB), rfl, putReg_same s 0 0 (by decide), rfl,
    (Preserved.put s 0 0 (by decide)).trans <| (Preserved.advance _).trans <| Preserved.setPC _ _⟩

theorem push_tail {p : Buffers} {m : Bytes} {heap : Heap m p.extent}
    {s : State} {offset order : Nat}
    (cpu : PushLinkCPU p heap s 53 offset order) (scope : RAM p s.mem) (live : s.status = .Running)
    (fit : headField order + 8 ≤ p.extent) (word : offset < 2^64) :
    let hd := (heap.freeList order).head?
    let writes := (hd.toList.map fun n => (⟨heap.start+n+16, 8, offset⟩ : Write)) ++
      [⟨headField order, 8, offset⟩]
    ∃ t, Steps p.entry (pushTailTrace p heap.start order hd) s t ∧
      t.pc = reg s 30 ∧ reg t 0 = 0 ∧ RAM p t.mem ∧
      bytes t.mem = absoluteWrites p writes (bytes s.mem) ∧ Preserved s t := by
  dsimp only
  let hd := (heap.freeList order).head?
  have hm (x : Nat) (hit : hd = some x) : x ∈ heap.freeList order := List.mem_of_head? hit
  have sentinel : reg s (17#5) = 0xffffffffffffffff#64 ↔ hd = none :=
    cpu.head ▸ link_sentinel heap hm
  obtain ⟨u, stepsU, pcU, memU, regsU, presU⟩ := push_gate scope live cpu.pc
  have ramU : RAM p u.mem := memU ▸ scope
  have liveU := presU.status.trans live
  have stage : ∃ v, Steps p.entry ([plain p 53, plain p 54] ++ hd.toList.flatMap
      (fun n => [plain p 55, writeEvent p 56 (heap.start+n+16) 8])) s v ∧
      v.pc = pcAt p.entry 57 ∧ RAM p v.mem ∧ bytes v.mem =
        absoluteWrites p (hd.toList.map fun n => ⟨heap.start+n+16, 8, offset⟩) (bytes s.mem) ∧
      (∀ r, r ≠ 1#5 → reg v r = reg s r) ∧ Preserved s v := by
    cases eqHD : hd with
    | none =>
      change u.pc = pcAt p.entry (if reg s (17#5) = _ then 57 else 55) at pcU
      rw [if_pos (sentinel.mpr eqHD)] at pcU
      exact ⟨u, stepsU, pcU, ramU, by simp [memU, absoluteWrites, applyWrites], fun r _ => regsU r, presU⟩
    | some next =>
      have absent : reg s (17#5) ≠ 0xffffffffffffffff#64 := fun zero => by simpa [eqHD] using sentinel.mp zero
      change u.pc = pcAt p.entry (if reg s (17#5) = _ then 57 else 55) at pcU
      rw [if_neg absent] at pcU
      have atHead : reg u 17 = BitVec.ofNat 64 next := by
        have curr : reg u 17 = BitVec.ofNat 64 (link hd) := (regsU _).trans cpu.head
        simpa [eqHD, link] using curr
      have bound : heap.start + next + 16 + 8 ≤ p.extent :=
        (block_bounds heap ((heap.listed order).2.2 _ (hm next eqHD))).2
      obtain ⟨v, sv, pcV, ramV, memV, regsV, presV⟩ := push_old_head ramU liveU pcU
        ((regsU _).trans cpu.heapBase) atHead ((regsU _).trans cpu.offsetWord) bound word
      exact ⟨v, steps_append stepsU sv, pcV, ramV, by simpa [memU] using memV,
        fun r hr => (regsV r hr).trans (regsU r), presU.trans presV⟩
  obtain ⟨v, stepsV, pcV, ramV, memV, regsV, presV⟩ := stage
  obtain ⟨w, stepsW, pcW, ramW, memW, regsW, presW⟩ := head_store ramV (presV.status.trans live) pcV
    ((regsV 13 (by decide)).trans cpu.lists) ((regsV 9 (by decide)).trans cpu.orderWord)
    (Or.inr ⟨rfl, (regsV 12 (by decide)).trans cpu.offsetWord⟩) fit word
  obtain ⟨t, stepsT, pcT, out, memT, presT⟩ := arm_return ramW (presW.status.trans (presV.status.trans live)) pcW
  refine ⟨t, steps_append stepsV (steps_append stepsW stepsT),
    pcT.trans ((regsW 30).trans (regsV 30 (by decide))), out, memT ▸ ramW, ?_,
    presV.trans (presW.trans presT)⟩
  rw [memT, memW, memV, absolute_append]

def pushTrace (p : Buffers) (start offset order : Nat) (head : Option Nat) : List Event :=
  headerTrace p (start+offset) ++ pushLinkTrace p (start+offset) order ++ pushTailTrace p start order head

theorem push_round {p : Buffers} {m : Bytes} {heap : Heap m p.extent}
    {s : State} {offset order : Nat} {anchor : Quic.HeapAlloc.Block} {history : List Merge}
    (cpu : BlockCPU p heap s 45 offset order) (scope : RAM p s.mem) (live : s.status = .Running)
    (h : History heap anchor offset order history)
    (view : stateBytes (bytes s.mem) p = applyWrites (prefixWrites heap anchor history) m)
    (fit : heap.start + offset + 24 ≤ p.extent) (offFit : offset < 2^64) :
    ∃ t, Steps p.entry (pushTrace p heap.start offset order (heap.freeList order).head?) s t ∧
      t.pc = reg s 30 ∧ reg t 0 = 0 ∧ RAM p t.mem ∧
      bytes t.mem = absoluteWrites p (push heap.start (heap.freeList order) offset order) (bytes s.mem) ∧
      Preserved s t := by
  let d := heap.start + offset
  have k := Nat.lt_of_le_of_lt h.aligned.orderBound heap.maximum
  have small := Quic.HeapAlloc.head_fits k
  have startLo := heap.containsHeap.1
  have headFit : headField order+8 ≤ p.extent := by omega
  obtain ⟨a, sa, cpuA, ramA, memA, presA⟩ := push_headers cpu scope live fit h.aligned.orderBound
  have liveA := presA.status.trans live
  have headRead : Quic.HeapAlloc.readLE (stateBytes (bytes a.mem) p) (headField order) 8 =
      link (heap.freeList order).head? := by
    rw [memA, restrict_absolute, read_unchanged, view]
    · exact history_head h
    · intro w occurs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at occurs
      rcases occurs with rfl | rfl <;> exact Or.inr (by dsimp; omega)
  obtain ⟨b, sb, cpuB, ramB, memB, presB⟩ := push_links cpuA ramA liveA fit headFit headRead
  obtain ⟨t, st, ret, out, ramT, memT, presT⟩ := push_tail cpuB ramB (presB.status.trans liveA) headFit offFit
  have sameRet : reg b 30 = reg s 30 := (presA.trans presB).regs (30#5) (by decide)
  refine ⟨t, steps_append (steps_append sa sb) st, ret.trans sameRet, out, ramT, ?_,
    presA.trans (presB.trans presT)⟩
  rw [memT, memB, memA, ← absolute_append, ← absolute_append]
  rfl

end Quic.HeapFree.ARM64
