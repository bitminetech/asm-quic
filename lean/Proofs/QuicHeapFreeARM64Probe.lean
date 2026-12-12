import Proofs.QuicHeapFreeARM64Entry
import Proofs.QuicHeapFreeARM64Bytes

namespace Quic.HeapFree.ARM64

open Arm64 Quic.Baseline Registered
open Quic.HeapAlloc (Bytes Heap Block blockBytes)
open Quic.HeapAlloc.ARM64
  (putReg putReg_same putReg_other compareFlags branchCS branchNE)
open Quic.Put24.Contract (Profile Load)

def plain (p : Buffers) (i : Nat) : Event := ⟨pcAt p.entry i, 4, []⟩

def stopProbe (p : Buffers) : List Event := [plain p 17, plain p 18]

def basicProbe (p : Buffers) (start buddy : Nat) : List Event :=
  stopProbe p ++
    [plain p 19, plain p 20, plain p 21, plain p 22,
     ⟨pcAt p.entry 23, 4, [(.read, ptr p (start + buddy + 4), 4)]⟩, plain p 24]

def orderProbe (p : Buffers) (start buddy : Nat) : List Event :=
  [⟨pcAt p.entry 25, 4, [(.read, ptr p (start + buddy), 4)]⟩, plain p 26, plain p 27]

theorem loop_gate {p : Buffers} {m : Bytes} {extent : Nat} {heap : Heap m extent}
    {s : State} {offset order : Nat}
    (cpu : LoopCPU p heap s offset order) (scope : RAM p s.mem)
    (live : s.status = .Running) (ord : order ≤ heap.top) :
    let site := if order = heap.top then 45 else 19
    ∃ t, Steps p.entry (stopProbe p) s t ∧ BlockCPU p heap t site offset order ∧
      t.mem = s.mem ∧ Preserved s t := by
  dsimp only
  let flags := compareFlags (reg s 9) (reg s 10)
  let u := (s.setPState flags).advancePC
  let site := if order = heap.top then 45 else 19
  let t := u.setPC (pcAt p.entry site)
  have pc'u : u.pc = pcAt p.entry 18 := pc_next cpu.pc
  have a := one (s := s) ⟨17, by decide⟩ scope.image live cpu.pc (effect17 p.entry s)
  have ordBn : order < 2^64 := by have h := heap.maximum; omega
  have topBn : heap.top < 2^64 := by have h := heap.maximum; omega
  have eqOrder : (reg s 9).toNat = order := by
    rw [cpu.orderWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ordBn]
  have eqTop : (reg s 10).toNat = heap.top := by
    rw [cpu.topWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt topBn]
  have eq : run p.entry 18 u = t := by
    rw [effect18, branchCS u (reg s 9) (reg s 10) _ rfl, eqOrder, eqTop]
    by_cases stop : order = heap.top
    · rw [if_pos (by omega), pc'u]
      change u.setPC (pcAt p.entry 18 + 108) = u.setPC (pcAt p.entry site)
      rw [show pcAt p.entry 18 + (108 : Word) = pcAt p.entry 45 from pc_plus _ 18 27]
      simp [site, stop]
    · rw [if_neg (by omega)]
      change u.setPC (u.pc + 4) = u.setPC (pcAt p.entry site)
      rw [pc'u, show pcAt p.entry 18 + (4 : Word) = pcAt p.entry 19 from pc_plus _ 18 1]
      simp [site, stop]
  have b := one (s := u) ⟨18, by decide⟩ scope.image live pc'u eq
  refine ⟨t, steps_append a b, ⟨rfl, cpu.heapBase, cpu.lists, cpu.offsetWord,
    cpu.orderWord, cpu.topWord⟩, rfl, ?_⟩
  exact (Preserved.flags s flags).trans <| (Preserved.advance _).trans <| Preserved.setPC _ _

theorem words_xor (left right : Nat) :
    BitVec.ofNat 64 left ^^^ BitVec.ofNat 64 right = BitVec.ofNat 64 (left ^^^ right) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_xor]

structure ProbeCPU {m : Bytes} {extent : Nat} (p : Buffers)
    (heap : Heap m extent) (s : State) (site offset order : Nat) : Prop extends
    BlockCPU p heap s site offset order where
  buddyWord : reg s 15 = BitVec.ofNat 64 (buddyOffset offset order)
  buddyAddr : reg s 16 = ptr p (heap.start + buddyOffset offset order)

private theorem reg_put {s : State} {r : BitVec 5} {v : Word} (valid : r ≠ 31#5) :
    reg (putReg s r v) r = v := putReg_same s r v valid

private theorem reg_other {s : State} {r q : BitVec 5} {v : Word} (different : q ≠ r) :
    reg (putReg s r v) q = reg s q := putReg_other s r q v different

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1300000 in
theorem buddy_flag {p : Buffers} {m : Bytes} {heap : Heap m p.extent}
    {s : State} {offset order : Nat} {anchor buddy : Block} {history : List Merge}
    (cpu : BlockCPU p heap s 19 offset order) (scope : RAM p s.mem)
    (live : s.status = .Running) (h : History heap anchor offset order history)
    (view : stateBytes (bytes s.mem) p = applyWrites (prefixWrites heap anchor history) m)
    (member : buddy ∈ heap.blocks) (atBuddy : buddy.offset = buddyOffset offset order) :
    let site := if buddy.free then 25 else 45
    ∃ t, Steps p.entry ((basicProbe p heap.start buddy.offset).drop 2) s t ∧
      ProbeCPU p heap t site offset order ∧ t.mem = s.mem ∧ Preserved s t := by
  dsimp only
  let word := BitVec.ofNat 64 (buddyOffset offset order)
  let addr := ptr p (heap.start + buddyOffset offset order)
  let v : Word := if buddy.free then 1 else 0
  let s1 := (putReg s 15 1).advancePC
  let s2 := (putReg s1 15 (BitVec.ofNat 64 (blockBytes order))).advancePC
  let s3 := (putReg s2 15 word).advancePC
  let s4 := (putReg s3 16 addr).advancePC
  let s5 := (putReg s4 17 v).advancePC
  let site := if buddy.free then 25 else 45
  let s6 := s5.setPC (pcAt p.entry site)
  have canFit : heap.start + buddy.offset + 4 + 4 ≤ p.extent := by
    have fit := (block_bounds heap member).2
    omega
  have orderBound := Nat.lt_of_le_of_lt h.aligned.orderBound heap.maximum
  have flag : (s.mem.read32 (ptr p (heap.start + buddy.offset + 4))).zeroExtend 64 = v := by
    apply BitVec.eq_of_toNat_eq
    have small := (s.mem.read32 (ptr p (heap.start + buddy.offset + 4))).isLt
    rw [show (s.mem.read32 (ptr p (heap.start + buddy.offset + 4))).zeroExtend 64 =
      (s.mem.read32 (ptr p (heap.start + buddy.offset + 4))).setWidth 64 from rfl,
      BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (Nat.lt_trans small (by decide : 2^32 < 2^64)), read_state32 scope canFit,
      view, history_header h member atBuddy 4 (by decide), (heap.headers _ member).2.2.2.2.2]
    cases hb : buddy.free <;> simp [v, hb]
  have pc1 : s1.pc = pcAt p.entry 20 := pc_put cpu.pc 15 1
  have pc2 : s2.pc = pcAt p.entry 21 := pc_next pc1
  have pc3 : s3.pc = pcAt p.entry 22 := pc_next pc2
  have pc4 : s4.pc = pcAt p.entry 23 := pc_next pc3
  have pc5 : s5.pc = pcAt p.entry 24 := pc_next pc4
  have eval1 : run p.entry 20 s1 = s2 := by
    rw [effect20]
    change (putReg s1 15 (reg s1 15 <<< ((reg s1 9).toNat % 64))).advancePC = _
    apply congrArg (fun w => (putReg s1 15 w).advancePC)
    simp (disch := decide) only [s1, reg_advance, reg_put, reg_other, cpu.orderWord]
    exact bv_lsl_order order orderBound
  have eval2 : run p.entry 21 s2 = s3 := by
    rw [effect21]
    change (putReg s2 15 (reg s2 12 ^^^ reg s2 15)).advancePC = _
    apply congrArg (fun w => (putReg s2 15 w).advancePC)
    simp (disch := decide) only [s2, s1, reg_advance, reg_put, reg_other, cpu.offsetWord, words_xor]
    simp only [word, buddy_eq_xor h.aligned.aligned]
  have eval3 : run p.entry 22 s3 = s4 := by
    rw [effect22]
    change (putReg s3 16 (reg s3 8 + reg s3 15)).advancePC = _
    apply congrArg (fun w => (putReg s3 16 w).advancePC)
    simp (disch := decide) only [s3, s2, s1, reg_advance, reg_put, reg_other, cpu.heapBase, word, ptr_add]
    rfl
  have addr4 : reg s4 16 + 4 = ptr p (heap.start + buddy.offset + 4) := by
    simp (disch := decide) only [s4, reg_advance, reg_put, addr, ← atBuddy]
    exact ptr_add p (heap.start + buddy.offset) 4
  have canRead : s4.mem.canRead (reg s4 16 + 4) 4 = true := by
    rw [addr4]
    exact scope.read_state canFit (by decide)
  have eval4 : run p.entry 23 s4 = s5 := by
    rw [effect23 _ _ canRead, addr4]
    change (putReg s4 17 ((s.mem.read32 (ptr p (heap.start + buddy.offset + 4))).zeroExtend 64)).advancePC = _
    rw [flag]
  have v5 : reg s5 17 = v := by exact reg_put (s := s4) (r := 17) (v := v) (by decide)
  have cmp5 : s5.readReg .W32 (.gpr 17) = (v.setWidth 32).zeroExtend 64 := by
    change ((reg s5 17).setWidth 32).zeroExtend 64 = _
    rw [v5]
  have eval5 : run p.entry 24 s5 = s6 := by
    rw [effect24, cmp5]
    cases hb : buddy.free
    · have same : v = 0 := by simp [v, hb]
      simp only [same]
      change s5.setPC (s5.pc + 84) = s6
      rw [pc5, show pcAt p.entry 24 + (84 : Word) = pcAt p.entry 45 from pc_plus _ 24 21]
      simp [s6, site, hb]
    · have same : v = 1 := by simp [v, hb]
      simp only [same]
      change s5.advancePC = s6
      unfold s6 site
      simp only [hb, if_true]
      change s5.setPC (s5.pc + 4) = _
      rw [pc5, show pcAt p.entry 24 + (4 : Word) = pcAt p.entry 25 from pc_plus _ 24 1]
  have fetched := steps_append (one (s := s) ⟨19, by decide⟩ scope.image live cpu.pc (effect19 _ _)) <|
    steps_append (one (s := s1) ⟨20, by decide⟩ scope.image live pc1 eval1) <|
    steps_append (one (s := s2) ⟨21, by decide⟩ scope.image live pc2 eval2) <|
    steps_append (one (s := s3) ⟨22, by decide⟩ scope.image live pc3 eval3) <|
    steps_append (one (s := s4) ⟨23, by decide⟩ scope.image live pc4 eval4)
      (one (s := s5) ⟨24, by decide⟩ scope.image live pc5 eval5)
  have trace : Steps p.entry ((basicProbe p heap.start buddy.offset).drop 2) s s6 := by
    simpa only [basicProbe, stopProbe, plain, List.cons_append, List.nil_append, List.drop_succ_cons,
      Nat.reduceSub, List.drop_zero, observe, pcAt, addr4, List.singleton_append] using fetched
  refine ⟨s6, trace, ⟨⟨rfl, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, rfl, ?_⟩
  all_goals try solve | simp (disch := decide) only [s6, s5, s4, s3, s2, s1, reg_setPC,
    reg_advance, reg_put, reg_other, cpu.heapBase, cpu.lists, cpu.offsetWord, cpu.orderWord,
    cpu.topWord, word, addr]
  exact (Preserved.put s 15 1 (by decide)).trans <| (Preserved.advance _).trans <|
    (Preserved.put s1 15 _ (by decide)).trans <| (Preserved.advance _).trans <|
    (Preserved.put s2 15 _ (by decide)).trans <| (Preserved.advance _).trans <|
    (Preserved.put s3 16 _ (by decide)).trans <| (Preserved.advance _).trans <|
    (Preserved.put s4 17 _ (by decide)).trans <| (Preserved.advance _).trans <|
    Preserved.setPC _ _

theorem buddy_order {p : Buffers} {m : Bytes} {heap : Heap m p.extent}
    {s : State} {offset order : Nat} {anchor buddy : Block} {history : List Merge}
    (cpu : ProbeCPU p heap s 25 offset order) (scope : RAM p s.mem)
    (live : s.status = .Running) (h : History heap anchor offset order history)
    (view : stateBytes (bytes s.mem) p = applyWrites (prefixWrites heap anchor history) m)
    (member : buddy ∈ heap.blocks) (atBuddy : buddy.offset = buddyOffset offset order) :
    let site := if buddy.order = order then 28 else 45
    ∃ t, Steps p.entry (orderProbe p heap.start buddy.offset) s t ∧
      ProbeCPU p heap t site offset order ∧ t.mem = s.mem ∧ Preserved s t := by
  dsimp only
  let word := BitVec.ofNat 64 buddy.order
  let u := (putReg s 17 word).advancePC
  let v := (u.setPState (compareFlags word (BitVec.ofNat 64 order))).advancePC
  let site := if buddy.order = order then 28 else 45
  let t := v.setPC (pcAt p.entry site)
  have canFit : heap.start + buddy.offset + 4 ≤ p.extent := by
    have fit := (block_bounds heap member).2
    omega
  have address : reg s 16 = ptr p (heap.start + buddy.offset) := by rw [cpu.buddyAddr, atBuddy]
  have canRead : s.mem.canRead (reg s 16) 4 = true := by
    rw [address]
    exact scope.read_state canFit (by decide)
  have rd : (s.mem.read32 (reg s 16)).zeroExtend 64 = word := by
    rw [address]
    apply BitVec.eq_of_toNat_eq
    rw [show (s.mem.read32 (ptr p (heap.start + buddy.offset))).zeroExtend 64 =
      (s.mem.read32 (ptr p (heap.start + buddy.offset))).setWidth 64 from rfl,
      BitVec.toNat_setWidth]
    have small := (s.mem.read32 (ptr p (heap.start + buddy.offset))).isLt
    rw [Nat.mod_eq_of_lt (Nat.lt_trans small (by decide : 2^32 < 2^64)), read_state32 scope canFit,
      view, show heap.start + buddy.offset = heap.start + buddy.offset + 0 from rfl,
      history_header h member atBuddy 0 (by decide), Nat.add_zero, (heap.headers _ member).2.2.2.2.1]
    have fit := (heap.headers _ member).2.1
    simp [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
      (by have maximum := heap.maximum; omega : buddy.order < 2^64)]
  have pcU : u.pc = pcAt p.entry 26 := pc_put cpu.pc 17 word
  have pcV : v.pc = pcAt p.entry 27 := pc_next pcU
  have a : run p.entry 25 s = u := by rw [effect25 _ _ canRead, rd]
  have b : run p.entry 26 u = v := by
    rw [effect26]
    simp (disch := decide) only [v, u, reg_advance, reg_put, reg_other, cpu.orderWord]
  have eqWord : word = BitVec.ofNat 64 order ↔ buddy.order = order := by
    have max := heap.maximum
    have fit := (heap.headers _ member).2.1
    have fit' := h.aligned.orderBound
    constructor
    · intro eq
      have eq' := congrArg BitVec.toNat eq
      simpa [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show buddy.order < 2^64 by omega),
        Nat.mod_eq_of_lt (show order < 2^64 by omega)] using eq'
    · intro eq
      simp [word, eq]
  have c : run p.entry 27 v = t := by
    rw [effect27, branchNE _ _ _ _ rfl]
    by_cases equal : buddy.order = order
    · rw [if_neg (not_not_intro (eqWord.mpr equal))]
      change v.setPC (v.pc + 4) = _
      rw [pcV, show pcAt p.entry 27 + (4 : Word) = pcAt p.entry 28 from pc_plus _ 27 1]
      simp [site, equal, t]
    · rw [if_pos (mt eqWord.mp equal), pcV]
      change v.setPC (pcAt p.entry 27 + 72) = _
      rw [show pcAt p.entry 27 + (72 : Word) = pcAt p.entry 45 from pc_plus _ 27 18]
      simp [site, equal, t]
  have trace := steps_append (one (s := s) ⟨25, by decide⟩ scope.image live cpu.pc a) <|
    steps_append (one (s := u) ⟨26, by decide⟩ scope.image live pcU b)
      (one (s := v) ⟨27, by decide⟩ scope.image live pcV c)
  refine ⟨t, ?_, ⟨⟨rfl, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, rfl, ?_⟩
  · simpa only [orderProbe, plain, observe, address, pcAt, Nat.reduceMul, List.singleton_append] using trace
  all_goals try solve | simp (disch := decide) only [t, v, u, reg_setPC, reg_advance, reg_setState,
    reg_other, cpu.heapBase, cpu.lists, cpu.offsetWord, cpu.orderWord, cpu.topWord, cpu.buddyWord, cpu.buddyAddr]
  exact (Preserved.put s 17 word (by decide)).trans <| (Preserved.advance _).trans <|
    (Preserved.flags _ _).trans <| (Preserved.advance _).trans <| Preserved.setPC _ _

end Quic.HeapFree.ARM64
