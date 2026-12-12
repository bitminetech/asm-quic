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

theorem link_bound {p : Buffers} {m : Bytes} (heap : Heap m p.extent)
    {order : Nat} {n : Option Nat} (member : ∀ x, n = some x → x ∈ heap.freeList order) :
    link n < 2^64 := by
  cases n with
  | none => decide
  | some x =>
    have block := (heap.listed order).2.2 x (member x rfl)
    have bounds := (heap.headers _ block).2.2.2.1
    have size := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr heap.maximum
    change x < 2^64
    have pos := Quic.HeapFree.blockBytes_pos order
    simp only [Quic.HeapAlloc.blockBytes] at pos
    simp only [Quic.HeapAlloc.blockBytes] at bounds
    omega

theorem link_sentinel {p : Buffers} {m : Bytes} (heap : Heap m p.extent)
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
      have pos := Quic.HeapFree.blockBytes_pos order
      simp only [Quic.HeapAlloc.blockBytes] at pos
      omega
    · intro eq
      cases eq

/-- Run either of the two sentinel tests in the unlink sequence with live code fetches. -/
theorem unlink_gate {p : Buffers} {s : State} {site target : Nat} {r : BitVec 5}
    (scope : RAM p s.mem) (live : s.status = .Running) (pc : s.pc = pcAt p.entry site)
    (sites : (site = 30 ∧ target = 35 ∧ r = 2) ∨ (site = 36 ∧ target = 40 ∧ r = 1)) :
    let dest := if reg s r = 0xffffffffffffffff#64 then target else site + 2
    ∃ t, Steps p.entry [plain p site, plain p (site+1)] s t ∧
      t.pc = pcAt p.entry dest ∧ t.mem = s.mem ∧ (∀ q, reg t q = reg s q) ∧ Preserved s t := by
  dsimp only
  let flags := (AddWithCarry64 (reg s r) 1 false).2
  let u := (s.setPState flags).advancePC
  let dest := if reg s r = 0xffffffffffffffff#64 then target else site + 2
  let t := u.setPC (pcAt p.entry dest)
  have pcU : u.pc = pcAt p.entry (site+1) := pc_next pc
  have bounds : site < words.length ∧ site+1 < words.length := by
    rcases sites with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
  have a : run p.entry site s = u := by
    rcases sites with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact effect30 _ _
    · exact effect36 _ _
  have b : run p.entry (site+1) u = t := by
    have jump (delta : Nat) (off : site+1+delta = target)
        (eval : run p.entry (site+1) u = branchOn u .EQ (BitVec.ofNat 64 (4*delta))) :
        run p.entry (site+1) u = t := by
      rw [eval, sentinel_branch _ _ _ rfl]
      by_cases yes : reg s r = 0xffffffffffffffff#64
      · rw [if_pos yes, pcU, pc_plus, off]
        simp [t, dest, yes]
      · rw [if_neg yes]
        change u.setPC (u.pc + 4) = _
        rw [pcU, show pcAt p.entry (site+1) + (4 : Word) = pcAt p.entry (site+1+1) from pc_plus p.entry (site+1) 1]
        simp [t, dest, yes, Nat.add_assoc]
    rcases sites with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact jump 4 rfl (effect31 _ _)
    · exact jump 3 rfl (effect37 _ _)
  have trace := steps_append (one (s := s) ⟨site, bounds.1⟩ scope.image live pc a)
    (one (s := u) ⟨site+1, bounds.2⟩ scope.image live pcU b)
  refine ⟨t, ?_, rfl, rfl, fun _ => rfl, ?_⟩
  · rcases sites with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> exact trace
  exact (Preserved.flags _ _).trans <| (Preserved.advance _).trans <| Preserved.setPC _ _

end Quic.HeapFree.ARM64
