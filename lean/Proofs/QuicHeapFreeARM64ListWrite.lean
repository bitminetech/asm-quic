import Proofs.QuicHeapFreeARM64Unlink

namespace Quic.HeapFree.ARM64

open Arm64 Quic.Baseline Registered
open Quic.HeapAlloc (Bytes Heap headField)
open Quic.HeapAlloc.ARM64 (putReg putReg_same putReg_other)

def writeEvent (p : Buffers) (site offset width : Nat) : Event :=
  ⟨pcAt p.entry site, 4, [(.write, ptr p offset, width)]⟩

theorem neighbor_store {p : Buffers} {s : State} {site start offset value : Nat}
    (scope : RAM p s.mem) (live : s.status = .Running) (pc : s.pc = pcAt p.entry site)
    (base : reg s 8 = ptr p start)
    (sites : (site = 32 ∧ reg s 2 = BitVec.ofNat 64 offset ∧ reg s 1 = BitVec.ofNat 64 value) ∨
             (site = 38 ∧ reg s 1 = BitVec.ofNat 64 offset ∧ reg s 2 = BitVec.ofNat 64 value))
    (fit : start + offset + (if site = 32 then 8 else 16) + 8 ≤ p.extent)
    (word : value < 2^64) :
    let d := start + offset + (if site = 32 then 8 else 16)
    ∃ t, Steps p.entry [plain p site, writeEvent p (site+1) d 8] s t ∧
      t.pc = pcAt p.entry (site+2) ∧ RAM p t.mem ∧
      bytes t.mem = absoluteWrites p [⟨d, 8, value⟩] (bytes s.mem) ∧
      (∀ r, r ≠ 3#5 → reg t r = reg s r) ∧ Preserved s t := by
  dsimp only
  let d := start + offset + (if site = 32 then 8 else 16)
  let u := (putReg s 3 (ptr p (start + offset))).advancePC
  have pcU : u.pc = pcAt p.entry (site+1) := pc_put pc 3 _
  have r3 : reg u 3 = ptr p (start + offset) := putReg_same s 3 _ (by decide)
  have other (r : BitVec 5) (ne : r ≠ 3#5) : reg u r = reg s r :=
    putReg_other s 3 r _ ne
  have a : run p.entry site s = u := by
    rcases sites with ⟨rfl, address, _⟩ | ⟨rfl, address, _⟩
    · rw [effect32, base, address, ptr_add]
    · rw [effect38, base, address, ptr_add]
  have pos : site < words.length ∧ site+1 < words.length := by
    rcases sites with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> decide
  have observe_first : observe p.entry site s = plain p site := by
    rcases sites with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> rfl
  have store : run p.entry (site+1) u =
      (u.setMem (u.mem.write64 (ptr p d) (BitVec.ofNat 64 value))).advancePC := by
    have allow : u.mem.canWrite (ptr p d) 8 = true := scope.write_state fit (by decide)
    rcases sites with ⟨rfl, _, source⟩ | ⟨rfl, _, source⟩
    · have addr : reg u 3 + 8 = ptr p d := (congrArg (· + (8 : Word)) r3).trans
        (ptr_add p (start+offset) 8)
      rw [effect33 _ _ (addr ▸ allow), addr, other _ (by decide), source]
    · have addr : reg u 3 + 16 = ptr p d := (congrArg (· + (16 : Word)) r3).trans
        (ptr_add p (start+offset) 16)
      rw [effect39 _ _ (addr ▸ allow), addr, other _ (by decide), source]
  have obs : observe p.entry (site+1) u = writeEvent p (site+1) d 8 := by
    rcases sites with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
    · change (⟨pcAt p.entry 33, 4, [(.write, reg u 3 + 8, 8)]⟩ : Event) = _
      rw [r3, show ptr p (start+offset) + (8 : Word) = ptr p d from ptr_add p (start+offset) 8]
      rfl
    · change (⟨pcAt p.entry 39, 4, [(.write, reg u 3 + 16, 8)]⟩ : Event) = _
      rw [r3, show ptr p (start+offset) + (16 : Word) = ptr p d from ptr_add p (start+offset) 16]
      rfl
  have first := observe_first ▸ one ⟨site, pos.1⟩ scope.image live pc a
  have last := advance_store64 (s := u) (i := ⟨site+1, pos.2⟩) scope live pcU fit word store obs
  exact ⟨_, steps_append first last.1, by simpa [Nat.add_assoc] using last.2.1,
    last.2.2.1, last.2.2.2.1, other,
    ((Preserved.put s 3 _ (by decide)).trans (Preserved.advance _)).trans last.2.2.2.2⟩

theorem head_address (p : Buffers) (order : Nat) :
    ptr p 968 + (BitVec.ofNat 64 order <<< 3) = ptr p (headField order) := by
  have scale : BitVec.ofNat 64 order <<< 3 = BitVec.ofNat 64 (order * 8) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_mod]
  rw [scale, ptr_add]
  rfl

theorem merge_backedge {p : Buffers} {m : Bytes} {heap : Heap m p.extent}
    {s : State} {offset order : Nat}
    (cpu : ProbeCPU p heap s 40 offset order) (scope : RAM p s.mem)
    (live : s.status = .Running)
    (fit : heap.start + buddyOffset offset order + 4 + 4 ≤ p.extent)
    (offFit : offset < 2^64) (buddyFit : buddyOffset offset order < 2^64) :
    let d := heap.start + buddyOffset offset order + 4
    ∃ t, Steps p.entry [writeEvent p 40 d 4, plain p 41, plain p 42, plain p 43, plain p 44] s t ∧
      LoopCPU p heap t (min offset (buddyOffset offset order)) (order+1) ∧
      RAM p t.mem ∧ bytes t.mem = absoluteWrites p [⟨d, 4, 0⟩] (bytes s.mem) ∧ Preserved s t := by
  dsimp only
  let d := heap.start + buddyOffset offset order + 4
  let a := (s.setMem (s.mem.write32 (ptr p d) 0)).advancePC
  let flags := Quic.HeapAlloc.ARM64.compareFlags (reg s 15) (reg s 12)
  let b := (a.setPState flags).advancePC
  let lower := BitVec.ofNat 64 (min offset (buddyOffset offset order))
  let c := (putReg b 12 lower).advancePC
  let k := BitVec.ofNat 64 (order+1)
  let e := (putReg c 9 k).advancePC
  let t := e.setPC (pcAt p.entry 17)
  have addr : reg s 16 + 4 = ptr p d := by
    rw [cpu.buddyAddr]
    exact ptr_add p _ 4
  have allow : s.mem.canWrite (reg s 16+4) 4 = true := by
    rw [addr]
    exact scope.write_state fit (by decide)
  have ea : run p.entry 40 s = a := by rw [effect40 _ _ allow, addr]
  have oa : observe p.entry 40 s = writeEvent p 40 d 4 := by
    change (⟨pcAt p.entry 40, 4, [(.write, reg s 16 + 4, 4)]⟩ : Event) = _
    rw [addr]
    rfl
  have first := advance_store32 (s := s) (i := ⟨40, by decide⟩) (value := 0)
    scope live cpu.pc fit (by decide) ea oa
  have ramA : RAM p a.mem := first.2.2.1
  have pcA : a.pc = pcAt p.entry 41 := first.2.1
  have pcB : b.pc = pcAt p.entry 42 := pc_next pcA
  have pcC : c.pc = pcAt p.entry 43 := pc_put pcB 12 lower
  have pcE : e.pc = pcAt p.entry 44 := pc_put pcC 9 k
  have eb : run p.entry 41 a = b := effect41 _ _
  have ec : run p.entry 42 b = c := by
    rw [effect42]
    change (putReg b 12 (if ConditionHolds .CC flags then reg s 15 else reg s 12)).advancePC = _
    apply congrArg (fun w => (putReg b 12 w).advancePC)
    unfold flags
    simp only [ConditionHolds, Quic.HeapAlloc.ARM64.compareCarry, cpu.buddyWord, cpu.offsetWord,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt offFit, Nat.mod_eq_of_lt buddyFit, Bool.not_eq_true',
      decide_eq_false_iff_not]
    by_cases smaller : offset ≤ buddyOffset offset order
    · simp [smaller, lower, Nat.min_eq_left smaller]
    · simp [smaller, lower, Nat.min_eq_right (by omega : buddyOffset offset order ≤ offset)]
  have ed : run p.entry 43 c = e := by
    rw [effect43]
    apply congrArg (fun w => (putReg c 9 w).advancePC)
    have h9 : reg c 9 = reg s 9 := putReg_other b 12 9 lower (by decide)
    rw [h9, cpu.orderWord]
    exact add_word order 1
  have ee : run p.entry 44 e = t := by
    rw [effect44, pcE]
    change e.setPC (p.entry + 176 + (-108)) = e.setPC (p.entry + 68)
    rw [BitVec.add_assoc, show (176 : Word) + (-108) = 68 from by decide]
  have tail := steps_append (one (s := a) ⟨41, by decide⟩ ramA.image live pcA eb) <|
    steps_append (one (s := b) ⟨42, by decide⟩ ramA.image live pcB ec) <|
    steps_append (one (s := c) ⟨43, by decide⟩ ramA.image live pcC ed)
      (one (s := e) ⟨44, by decide⟩ ramA.image live pcE ee)
  refine ⟨t, steps_append first.1 tail, ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩,
    ramA, first.2.2.2.1, ?_⟩
  all_goals try solve | simp (disch := decide) only [t, e, c, b, a, reg_setPC, reg_advance, reg_setMem,
    reg_setState, putReg_other, putReg_same, cpu.heapBase, cpu.lists, cpu.topWord, lower, k]
  exact first.2.2.2.2.trans <| (Preserved.flags _ _).trans <| (Preserved.advance _).trans <|
    (Preserved.put b 12 _ (by decide)).trans <| (Preserved.advance _).trans <|
    (Preserved.put c 9 _ (by decide)).trans <| (Preserved.advance _).trans <| Preserved.setPC _ _

theorem head_store {p : Buffers} {s : State} {site order value : Nat}
    (scope : RAM p s.mem) (live : s.status = .Running) (pc : s.pc = pcAt p.entry site)
    (lists : reg s 13 = ptr p 968) (k : reg s 9 = BitVec.ofNat 64 order)
    (sites : (site = 35 ∧ reg s 1 = BitVec.ofNat 64 value) ∨
             (site = 57 ∧ reg s 12 = BitVec.ofNat 64 value))
    (fit : headField order + 8 ≤ p.extent) (word : value < 2^64) :
    ∃ t, Steps p.entry [writeEvent p site (headField order) 8] s t ∧
      t.pc = pcAt p.entry (site+1) ∧ RAM p t.mem ∧
      bytes t.mem = absoluteWrites p [⟨headField order, 8, value⟩] (bytes s.mem) ∧
      (∀ r, reg t r = reg s r) ∧ Preserved s t := by
  have addr : reg s 13 + (reg s 9 <<< 3) = ptr p (headField order) := by rw [lists, k, head_address]
  have allow : s.mem.canWrite (reg s 13 + (reg s 9 <<< 3)) 8 = true := by
    rw [addr]
    exact scope.write_state fit (by decide)
  have pos : site < words.length := by
    rcases sites with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have eval : run p.entry site s =
      (s.setMem (s.mem.write64 (ptr p (headField order)) (BitVec.ofNat 64 value))).advancePC := by
    rcases sites with ⟨rfl, result⟩ | ⟨rfl, result⟩
    · rw [effect35 _ _ allow, addr, result]
    · rw [effect57 _ _ allow, addr, result]
  have obs : observe p.entry site s = writeEvent p site (headField order) 8 := by
    rcases sites with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · change (⟨pcAt p.entry 35, 4, [(.write, _, 8)]⟩ : Event) = _
      rw [addr]
      rfl
    · change (⟨pcAt p.entry 57, 4, [(.write, _, 8)]⟩ : Event) = _
      rw [addr]
      rfl
  obtain ⟨steps, pcT, ram, bytes, pres⟩ := advance_store64 (i := ⟨site, pos⟩) scope live pc fit word eval obs
  exact ⟨_, steps, pcT, ram, bytes, fun _ => rfl, pres⟩

theorem skip_head {p : Buffers} {s : State} (scope : RAM p s.mem)
    (live : s.status = .Running) (pc : s.pc = pcAt p.entry 34) :
    let t := s.setPC (pcAt p.entry 36)
    Steps p.entry [plain p 34] s t ∧ Preserved s t := by
  refine ⟨one ⟨34, by decide⟩ scope.image live pc ?_, Preserved.setPC _ _⟩
  rw [effect34, pc]
  exact congrArg s.setPC (pc_plus p.entry 34 2)

end Quic.HeapFree.ARM64
