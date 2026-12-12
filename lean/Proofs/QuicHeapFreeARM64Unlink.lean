import Proofs.QuicHeapFreeARM64Probe
import Proofs.QuicHeapFreeLinks

namespace Quic.HeapFree.ARM64

open Arm64 Quic.Baseline Registered
open Quic.HeapAlloc (Bytes Heap Block link)
open Quic.HeapAlloc.ARM64 (putReg putReg_same putReg_other branchOn)

def linkReads (p : Buffers) (start buddy : Nat) : List Event :=
  [⟨pcAt p.entry 28, 4, [(.read, ptr p (start + buddy + 8), 8)]⟩,
   ⟨pcAt p.entry 29, 4, [(.read, ptr p (start + buddy + 16), 8)]⟩]

structure LinkCPU {m : Bytes} {extent : Nat} (p : Buffers)
    (heap : Heap m extent) (s : State) (site offset order : Nat) : Prop extends
    ProbeCPU p heap s site offset order where
  next : reg s 1 = BitVec.ofNat 64 (link (neighbors (heap.freeList order) (buddyOffset offset order)).2)
  prev : reg s 2 = BitVec.ofNat 64 (link (neighbors (heap.freeList order) (buddyOffset offset order)).1)

private theorem reg_put {s : State} {r : BitVec 5} {v : Word} (valid : r ≠ 31#5) :
    reg (putReg s r v) r = v := putReg_same s r v valid

private theorem reg_other {s : State} {r q : BitVec 5} {v : Word} (different : q ≠ r) :
    reg (putReg s r v) q = reg s q := putReg_other s r q v different

theorem buddy_links {p : Buffers} {m : Bytes} {heap : Heap m p.extent}
    {s : State} {offset order : Nat} {anchor : Block} {history : List Merge}
    (cpu : ProbeCPU p heap s 28 offset order) (scope : RAM p s.mem)
    (live : s.status = .Running) (h : History heap anchor offset order history)
    (view : stateBytes (bytes s.mem) p = applyWrites (prefixWrites heap anchor history) m)
    (member : ⟨buddyOffset offset order, order, true⟩ ∈ heap.blocks) :
    ∃ t, Steps p.entry (linkReads p heap.start (buddyOffset offset order)) s t ∧
      LinkCPU p heap t 30 offset order ∧ t.mem = s.mem ∧ Preserved s t := by
  let buddy := buddyOffset offset order
  let pair := neighbors (heap.freeList order) buddy
  let next := BitVec.ofNat 64 (link pair.2)
  let prev := BitVec.ofNat 64 (link pair.1)
  let u := (putReg s 1 next).advancePC
  let t := (putReg u 2 prev).advancePC
  have fits := (block_bounds heap member).2
  change heap.start + buddy + 24 ≤ p.extent at fits
  have h8 : heap.start + buddy + 8 + 8 ≤ p.extent := by omega
  have h16 : heap.start + buddy + 16 + 8 ≤ p.extent := by omega
  have addr8 : reg s 16 + 8 = ptr p (heap.start + buddy + 8) := by
    rw [cpu.buddyAddr]
    exact ptr_add p (heap.start + buddy) 8
  have addr16 : reg u 16 + 16 = ptr p (heap.start + buddy + 16) := by
    change reg (putReg s 1 next) 16 + 16 = _
    rw [show reg (putReg s 1 next) 16 = reg s 16 from putReg_other s 1 16 next (by decide),
      cpu.buddyAddr]
    exact ptr_add p (heap.start + buddy) 16
  have pairs := link_neighbors heap member
  have reads (field : Nat) (lo : 8 ≤ field) (hi : field + 8 ≤ 24) :
      (s.mem.read64 (ptr p (heap.start + buddy + field))).toNat =
        Quic.HeapAlloc.readLE m (heap.start + buddy + field) 8 := by
    rw [read_state64 scope (by omega), view, history_links h member rfl field lo hi]
  have exactRead (word : Word) (n : Nat) (eq : word.toNat = n) : word = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, ← eq, Nat.mod_eq_of_lt word.isLt]
  have a : run p.entry 28 s = u := by
    have allow : s.mem.canRead (reg s 16 + 8) 8 = true := by
      rw [addr8]
      exact scope.read_state h8 (by decide)
    rw [effect28 _ _ allow, addr8, exactRead _ _ ((reads 8 (by decide) (by decide)).trans pairs.1)]
  have b : run p.entry 29 u = t := by
    have allow : u.mem.canRead (reg u 16 + 16) 8 = true := by
      rw [addr16]
      exact scope.read_state h16 (by decide)
    rw [effect29 _ _ allow, addr16]
    change (putReg u 2 (s.mem.read64 (ptr p (heap.start + buddy + 16)))).advancePC = t
    rw [exactRead _ _ ((reads 16 (by decide) (by decide)).trans pairs.2)]
  have pcU : u.pc = pcAt p.entry 29 := pc_put cpu.pc 1 next
  have pcT : t.pc = pcAt p.entry 30 := pc_put pcU 2 prev
  have trace := steps_append (one (s := s) ⟨28, by decide⟩ scope.image live cpu.pc a)
    (one (s := u) ⟨29, by decide⟩ scope.image live pcU b)
  refine ⟨t, ?_, ⟨⟨⟨pcT, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩, rfl, ?_⟩
  · simpa only [linkReads, observe, addr8, addr16, pcAt, Nat.reduceMul, List.singleton_append] using trace
  all_goals try solve | simp (disch := decide) only [t, u, reg_advance, reg_other, reg_put,
    cpu.heapBase, cpu.lists, cpu.offsetWord, cpu.orderWord, cpu.topWord, cpu.buddyWord, cpu.buddyAddr,
    next, prev, pair, buddy]
  exact (Preserved.put s 1 next (by decide)).trans <| (Preserved.advance _).trans <|
    (Preserved.put u 2 prev (by decide)).trans <| Preserved.advance _

theorem flags_inc (word : Word) :
    (AddWithCarry64 word 1 false).2.z = decide (word = 0xffffffffffffffff#64) := by
  simp [AddWithCarry64]
  bv_decide

theorem sentinel_branch (s : State) (v delta : Word)
    (flags : s.pstate = (AddWithCarry64 v 1 false).2) :
    branchOn s .EQ delta =
      if v = 0xffffffffffffffff#64 then s.setPC (s.pc + delta) else s.advancePC := by
  simp only [branchOn, ConditionHolds, flags]
  rw [flags_inc v]
  simp

theorem advance_store64 {p : Buffers} {s : State} {d value : Nat} {i : Fin words.length}
    (scope : RAM p s.mem) (live : s.status = .Running) (pc : s.pc = pcAt p.entry i.val)
    (fit : d + 8 ≤ p.extent) (word : value < 2^64)
    (eval : run p.entry i.val s =
      (s.setMem (s.mem.write64 (ptr p d) (BitVec.ofNat 64 value))).advancePC)
    (obs : observe p.entry i.val s = ⟨pcAt p.entry i.val, 4, [(.write, ptr p d, 8)]⟩) :
    let t := (s.setMem (s.mem.write64 (ptr p d) (BitVec.ofNat 64 value))).advancePC
    Steps p.entry [⟨pcAt p.entry i.val, 4, [(.write, ptr p d, 8)]⟩] s t ∧
    t.pc = pcAt p.entry (i.val+1) ∧ RAM p t.mem ∧
    bytes t.mem = absoluteWrites p [⟨d, 8, value⟩] (bytes s.mem) ∧ Preserved s t := by
  refine ⟨?_, pc_next pc, scope.after64 (state_fits scope.leases fit (by decide)) _,
    store64_bytes scope fit word, (Preserved.memory _ _).trans (Preserved.advance _)⟩
  exact obs ▸ one i scope.image live pc eval

theorem advance_store32 {p : Buffers} {s : State} {d value : Nat} {i : Fin words.length}
    (scope : RAM p s.mem) (live : s.status = .Running) (pc : s.pc = pcAt p.entry i.val)
    (fit : d + 4 ≤ p.extent) (word : value < 2^32)
    (eval : run p.entry i.val s =
      (s.setMem (s.mem.write32 (ptr p d) (BitVec.ofNat 32 value))).advancePC)
    (obs : observe p.entry i.val s = ⟨pcAt p.entry i.val, 4, [(.write, ptr p d, 4)]⟩) :
    let t := (s.setMem (s.mem.write32 (ptr p d) (BitVec.ofNat 32 value))).advancePC
    Steps p.entry [⟨pcAt p.entry i.val, 4, [(.write, ptr p d, 4)]⟩] s t ∧
    t.pc = pcAt p.entry (i.val+1) ∧ RAM p t.mem ∧
    bytes t.mem = absoluteWrites p [⟨d, 4, value⟩] (bytes s.mem) ∧ Preserved s t := by
  refine ⟨?_, pc_next pc, scope.after32 (state_fits scope.leases fit (by decide)) _,
    store32_bytes scope fit word, (Preserved.memory _ _).trans (Preserved.advance _)⟩
  exact obs ▸ one i scope.image live pc eval

end Quic.HeapFree.ARM64
