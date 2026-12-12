import Proofs.QuicHeapFreeARM64ListWrite

namespace Quic.HeapFree.ARM64

open Arm64 Quic.Baseline Registered
open Quic.HeapAlloc (Bytes Heap Block Write headField link)

def prevTrace (p : Buffers) (start order : Nat) (prev : Option Nat) : List Event :=
  [plain p 30, plain p 31] ++
    match prev with
    | none => [writeEvent p 35 (headField order) 8]
    | some n => [plain p 32, writeEvent p 33 (start + n + 8) 8, plain p 34]

def nextTrace (p : Buffers) (start : Nat) (next : Option Nat) : List Event :=
  [plain p 36, plain p 37] ++
    match next with
    | none => []
    | some n => [plain p 38, writeEvent p 39 (start + n + 16) 8]

def firstUnlink (start order : Nat) (pair : Option Nat × Option Nat) : Write :=
  ⟨pair.1.elim (headField order) (fun prev => start + prev + 8), 8, link pair.2⟩

def secondUnlink (start : Nat) (pair : Option Nat × Option Nat) : List Write :=
  pair.2.toList.map fun next => ⟨start + next + 16, 8, link pair.1⟩

private theorem link_after {p : Buffers} {m : Bytes} {heap : Heap m p.extent}
    {s t : State} {site target offset order : Nat} (cpu : LinkCPU p heap s site offset order)
    (pc : t.pc = pcAt p.entry target) (eq : ∀ r, r ≠ 3#5 → reg t r = reg s r) :
    LinkCPU p heap t target offset order := by
  refine ⟨⟨⟨pc, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · exact (eq 8 (by decide)).trans cpu.heapBase
  · exact (eq 13 (by decide)).trans cpu.lists
  · exact (eq 12 (by decide)).trans cpu.offsetWord
  · exact (eq 9 (by decide)).trans cpu.orderWord
  · exact (eq 10 (by decide)).trans cpu.topWord
  · exact (eq 15 (by decide)).trans cpu.buddyWord
  · exact (eq 16 (by decide)).trans cpu.buddyAddr
  · exact (eq 1 (by decide)).trans cpu.next
  · exact (eq 2 (by decide)).trans cpu.prev

theorem unlink_previous {p : Buffers} {m : Bytes} {heap : Heap m p.extent}
    {s : State} {offset order : Nat}
    (cpu : LinkCPU p heap s 30 offset order) (scope : RAM p s.mem) (live : s.status = .Running)
    (member : ⟨buddyOffset offset order, order, true⟩ ∈ heap.blocks) :
    let pair := neighbors (heap.freeList order) (buddyOffset offset order)
    ∃ t, Steps p.entry (prevTrace p heap.start order pair.1) s t ∧ LinkCPU p heap t 36 offset order ∧
      RAM p t.mem ∧ bytes t.mem = absoluteWrites p [firstUnlink heap.start order pair] (bytes s.mem) ∧
      Preserved s t := by
  dsimp only
  let pair := neighbors (heap.freeList order) (buddyOffset offset order)
  have prevMember (x : Nat) (eq : pair.1 = some x) : x ∈ heap.freeList order := neighbors_prev eq
  have nextMember (x : Nat) (eq : pair.2 = some x) : x ∈ heap.freeList order := neighbors_next eq
  have sentinel : reg s (2#5) = 0xffffffffffffffff#64 ↔ pair.1 = none :=
    cpu.prev ▸ link_sentinel heap prevMember
  have bound := link_bound heap nextMember
  have fits := unlink_fits heap member (firstUnlink heap.start order pair) (by
    unfold firstUnlink unlink
    exact List.mem_cons_self)
  obtain ⟨u, gate, pc, same, eq, pres⟩ :=
    unlink_gate (target := 35) (r := 2) scope live cpu.pc (Or.inl ⟨rfl, rfl, rfl⟩)
  have ramU : RAM p u.mem := same ▸ scope
  have liveU := pres.status.trans live
  have orig := link_after cpu pc (fun r _ => eq r)
  have trace : Steps p.entry [plain p 30, plain p 31] s u := gate
  cases hprev : pair.1 with
  | none =>
    have pcU : u.pc = pcAt p.entry 35 := by
      change u.pc = pcAt p.entry (if reg s (2#5) = _ then 35 else 32) at pc
      rwa [if_pos (sentinel.mpr hprev)] at pc
    have fit : headField order + 8 ≤ p.extent := by simpa [firstUnlink, hprev] using fits
    obtain ⟨t, steps, pcT, ramT, result, eqT, presT⟩ := head_store ramU liveU pcU orig.lists
      orig.orderWord (Or.inl ⟨rfl, orig.next⟩) fit bound
    refine ⟨t, ?_, link_after cpu pcT (fun r _ => (eqT r).trans (eq r)), ramT, ?_, pres.trans presT⟩
    · exact steps_append trace steps
    · change bytes t.mem = absoluteWrites p [firstUnlink heap.start order pair] (bytes s.mem)
      simpa [firstUnlink, hprev, same] using result
  | some prev =>
    have nonzero : reg s (2#5) ≠ 0xffffffffffffffff#64 := fun eq => by simpa [hprev] using sentinel.mp eq
    have pcU : u.pc = pcAt p.entry 32 := by
      change u.pc = pcAt p.entry (if reg s (2#5) = _ then 35 else 32) at pc
      rwa [if_neg nonzero] at pc
    have fit : heap.start + prev + 8 + 8 ≤ p.extent := by simpa [firstUnlink, hprev] using fits
    have prevValue : reg u 2 = BitVec.ofNat 64 prev := by
      have eqv : reg u 2 = BitVec.ofNat 64 (link pair.1) := orig.prev
      simpa [hprev, link] using eqv
    obtain ⟨v, steps, pcV, ramV, result, eqV, presV⟩ :=
      neighbor_store ramU liveU pcU orig.heapBase (Or.inl ⟨rfl, prevValue, orig.next⟩) fit bound
    obtain ⟨jump, presJ⟩ := skip_head ramV (presV.status.trans liveU) pcV
    let t := v.setPC (pcAt p.entry 36)
    refine ⟨t, ?_, link_after cpu (show t.pc = _ from rfl)
      (fun r hr => (eqV r hr).trans (eq r)), ramV, ?_, pres.trans (presV.trans presJ)⟩
    · exact steps_append trace (steps_append steps jump)
    · change bytes v.mem = absoluteWrites p [firstUnlink heap.start order pair] (bytes s.mem)
      simpa [firstUnlink, hprev, same] using result

theorem unlink_next {p : Buffers} {m : Bytes} {heap : Heap m p.extent}
    {s : State} {offset order : Nat}
    (cpu : LinkCPU p heap s 36 offset order) (scope : RAM p s.mem) (live : s.status = .Running) :
    let pair := neighbors (heap.freeList order) (buddyOffset offset order)
    ∃ t, Steps p.entry (nextTrace p heap.start pair.2) s t ∧
      ProbeCPU p heap t 40 offset order ∧ RAM p t.mem ∧
      bytes t.mem = absoluteWrites p (secondUnlink heap.start pair) (bytes s.mem) ∧
      Preserved s t := by
  dsimp only
  let pair := neighbors (heap.freeList order) (buddyOffset offset order)
  have prevMember (x : Nat) (eq : pair.1 = some x) : x ∈ heap.freeList order := neighbors_prev eq
  have nextMember (x : Nat) (eq : pair.2 = some x) : x ∈ heap.freeList order := neighbors_next eq
  have sentinel : reg s (1#5) = 0xffffffffffffffff#64 ↔ pair.2 = none :=
    cpu.next ▸ link_sentinel heap nextMember
  obtain ⟨u, gate, pc, same, eq, pres⟩ :=
    unlink_gate (target := 40) (r := 1) scope live cpu.pc (Or.inr ⟨rfl, rfl, rfl⟩)
  have ramU : RAM p u.mem := same ▸ scope
  have liveU := pres.status.trans live
  have orig := link_after cpu pc (fun r _ => eq r)
  have trace : Steps p.entry [plain p 36, plain p 37] s u := gate
  cases hnext : pair.2 with
  | none =>
    have pcU : u.pc = pcAt p.entry 40 := by
      change u.pc = pcAt p.entry (if reg s (1#5) = _ then 40 else 38) at pc
      rwa [if_pos (sentinel.mpr hnext)] at pc
    refine ⟨u, trace, (link_after cpu pcU (fun r _ => eq r)).toProbeCPU, ramU, ?_, pres⟩
    change bytes u.mem = absoluteWrites p (secondUnlink heap.start pair) (bytes s.mem)
    simp [secondUnlink, hnext, same, absoluteWrites, applyWrites]
  | some next =>
    have nonzero : reg s (1#5) ≠ 0xffffffffffffffff#64 := fun eq => by simpa [hnext] using sentinel.mp eq
    have pcU : u.pc = pcAt p.entry 38 := by
      change u.pc = pcAt p.entry (if reg s (1#5) = _ then 40 else 38) at pc
      rwa [if_neg nonzero] at pc
    have fit : heap.start + next + 16 + 8 ≤ p.extent :=
      (block_bounds heap ((heap.listed order).2.2 _ (nextMember next hnext))).2
    have nextValue : reg u 1 = BitVec.ofNat 64 next := by
      have eqv : reg u 1 = BitVec.ofNat 64 (link pair.2) := orig.next
      simpa [hnext, link] using eqv
    obtain ⟨t, steps, pcT, ramT, result, eqT, presT⟩ :=
      neighbor_store ramU liveU pcU orig.heapBase (Or.inr ⟨rfl, nextValue, orig.prev⟩)
        fit (link_bound heap prevMember)
    refine ⟨t, steps_append trace steps,
      (link_after cpu pcT (fun r hr => (eqT r hr).trans (eq r))).toProbeCPU, ramT,
      ?_, pres.trans presT⟩
    change bytes t.mem = absoluteWrites p (secondUnlink heap.start pair) (bytes s.mem)
    simpa [secondUnlink, hnext, same] using result

theorem merge_round {p : Buffers} {m : Bytes} {heap : Heap m p.extent}
    {s : State} {offset order : Nat} {anchor : Block} {history : List Merge}
    (cpu : ProbeCPU p heap s 28 offset order) (scope : RAM p s.mem) (live : s.status = .Running)
    (h : History heap anchor offset order history)
    (view : stateBytes (bytes s.mem) p = applyWrites (prefixWrites heap anchor history) m)
    (member : ⟨buddyOffset offset order, order, true⟩ ∈ heap.blocks)
    (offFit : offset < 2^64) (buddyFit : buddyOffset offset order < 2^64) :
    let buddy := buddyOffset offset order
    let pair := neighbors (heap.freeList order) buddy
    let trace := linkReads p heap.start buddy ++ prevTrace p heap.start order pair.1 ++
      nextTrace p heap.start pair.2 ++
      [writeEvent p 40 (heap.start + buddy + 4) 4, plain p 41, plain p 42, plain p 43, plain p 44]
    ∃ t, Steps p.entry trace s t ∧ LoopCPU p heap t (min offset buddy) (order+1) ∧
      RAM p t.mem ∧ bytes t.mem = absoluteWrites p (unlink heap.start order (heap.freeList order) buddy)
        (bytes s.mem) ∧ Preserved s t := by
  dsimp only
  obtain ⟨a, sa, cpuA, memA, presA⟩ := buddy_links cpu scope live h view member
  have ramA : RAM p a.mem := memA ▸ scope
  have liveA := presA.status.trans live
  obtain ⟨b, sb, cpuB, ramB, memB, presB⟩ := unlink_previous cpuA ramA liveA member
  have liveB := presB.status.trans liveA
  obtain ⟨c, sc, cpuC, ramC, memC, presC⟩ := unlink_next cpuB ramB liveB
  have fit : heap.start + buddyOffset offset order + 4 + 4 ≤ p.extent := by
    have bound := (block_bounds heap member).2
    change heap.start + buddyOffset offset order + 24 ≤ p.extent at bound
    omega
  obtain ⟨t, st, cpuT, ramT, memT, presT⟩ :=
    merge_backedge cpuC ramC (presC.status.trans liveB) fit offFit buddyFit
  refine ⟨t, steps_append (steps_append (steps_append sa sb) sc) st, cpuT, ramT, ?_,
    presA.trans (presB.trans (presC.trans presT))⟩
  rw [memT, memC, memB, memA, ← absolute_append, ← absolute_append]
  rfl

end Quic.HeapFree.ARM64
