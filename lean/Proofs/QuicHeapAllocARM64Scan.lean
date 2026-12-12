import Proofs.QuicHeapAllocARM64Entry

namespace Quic.HeapAlloc.ARM64
open Arm64 Registered Quic.Baseline

def headPtr (s : State) : Word := reg s 12 + (reg s 9 <<< 3)

def scanPrefix (base : Word) (addr : Word) : List Event :=
  [⟨pcAt base 16, 4, some (.read, addr, 8)⟩, plain base 17, plain base 18]

def examined (s : State) : State :=
  let head := s.mem.read64 (headPtr s)
  (putReg s 14 head).setPState (compareFlags head (reg s 13))

theorem scan_load (base : Word) (s : State)
    (image : HasImage base s.mem) (live : s.status = .Running)
    (pc : s.pc = pcAt base 16) (read : s.mem.canRead (headPtr s) 8 = true) :
    let nonempty := s.mem.read64 (headPtr s) ≠ reg s 13
    let dest := if nonempty then pcAt base 24 else pcAt base 19
    Steps base (scanPrefix base (headPtr s)) s ((examined s).setPC dest) := by
  dsimp only
  let a := (putReg s 14 (s.mem.read64 (headPtr s))).advancePC
  let b := (a.setPState (compareFlags (s.mem.read64 (headPtr s)) (reg s 13))).advancePC
  have aPC : a.pc = pcAt base 17 := by
    change s.pc + 4#64 = _
    rw [pc]
    exact pc_plus base 16 1
  have bPC : b.pc = pcAt base 18 := by
    change a.pc + 4#64 = _
    rw [aPC]
    exact pc_plus base 17 1
  have a14 : reg a 14 = s.mem.read64 (headPtr s) := putReg_same s 14 _ (by decide)
  have a13 : reg a 13 = reg s 13 := putReg_other s 14 13 _ (by decide)
  have cmp : run base 17 a = b := by rw [effect17, a14, a13]
  have branch : run base 18 b = (examined s).setPC
      (if s.mem.read64 (headPtr s) ≠ reg s 13 then pcAt base 24 else pcAt base 19) := by
    rw [effect18, branchNE _ (s.mem.read64 (headPtr s)) (reg s 13) _ rfl, bPC,
      show pcAt base 18 + (24 : Word) = pcAt base 24 from pc_plus base 18 6]
    by_cases c : s.mem.read64 (headPtr s) ≠ reg s 13
    · simp only [if_pos c]
      rfl
    · simp only [if_neg c]
      unfold State.advancePC
      rw [bPC, show pcAt base 18 + 4#64 = pcAt base 19 from pc_plus base 18 1]
      rfl
  exact steps_append (one ⟨16, by decide⟩ image live pc (effect16 base s read)) <|
    steps_append (one (s := a) ⟨17, by decide⟩ image live aPC cmp)
      (one (s := b) ⟨18, by decide⟩ image live bPC branch)

def scanStop (base : Word) (s : State) : State :=
  (s.setPState (compareFlags (reg s 10) (reg s 8))).setPC (pcAt base 54)

theorem scan_exhausted (base : Word) (s : State) (image : HasImage base s.mem)
    (live : s.status = .Running) (pc : s.pc = pcAt base 19) (top : reg s 10 = reg s 8) :
    Steps base [plain base 19, plain base 20] s (scanStop base s) := by
  let a := (s.setPState (compareFlags (reg s 10) (reg s 8))).advancePC
  have aPC : a.pc = pcAt base 20 := by
    change s.pc + 4#64 = _
    rw [pc]
    exact pc_plus base 19 1
  have last : run base 20 a = scanStop base s := by
    rw [effect20, branchEQ _ (reg s 10) (reg s 8) _ rfl, if_pos top, aPC,
      show pcAt base 20 + (136 : Word) = pcAt base 54 from pc_plus base 20 34]
    rfl
  exact steps_append (one ⟨19, by decide⟩ image live pc (effect19 base s))
    (one (s := a) ⟨20, by decide⟩ image live aPC last)

def scanContinue (base : Word) (s : State) : State :=
  (putReg (putReg (s.setPState (compareFlags (reg s 10) (reg s 8))) 10
    (reg s 10 + reg s 10)) 9 (reg s 9 + 1)).setPC (pcAt base 16)

theorem scan_advance (base : Word) (s : State) (image : HasImage base s.mem)
    (live : s.status = .Running) (pc : s.pc = pcAt base 19) (notTop : reg s 10 ≠ reg s 8) :
    Steps base [plain base 19, plain base 20, plain base 21, plain base 22, plain base 23]
      s (scanContinue base s) := by
  let a := (s.setPState (compareFlags (reg s 10) (reg s 8))).advancePC
  let b := a.advancePC
  let c := (putReg b 10 (reg s 10 + reg s 10)).advancePC
  let d := (putReg c 9 (reg s 9 + 1)).advancePC
  have aPC : a.pc = pcAt base 20 := by
    change s.pc + 4#64 = _
    rw [pc]
    exact pc_plus base 19 1
  have bPC : b.pc = pcAt base 21 := by
    change a.pc + 4#64 = _
    rw [aPC]
    exact pc_plus base 20 1
  have cPC : c.pc = pcAt base 22 := by
    change b.pc + 4#64 = _
    rw [bPC]
    exact pc_plus base 21 1
  have dPC : d.pc = pcAt base 23 := by
    change c.pc + 4#64 = _
    rw [cPC]
    exact pc_plus base 22 1
  have branch : run base 20 a = b := by
    rw [effect20, branchEQ _ (reg s 10) (reg s 8) _ rfl, if_neg notTop]
  have order : run base 22 c = d := by
    rw [effect22, show reg c 9 = reg s 9 from putReg_other b 10 9 _ (by decide)]
  have jump : run base 23 d = scanContinue base s := by
    rw [effect23, dPC]
    have label : pcAt base 23 + (-28 : Word) = pcAt base 16 := by
      rw [← pc_plus base 16 7, BitVec.add_assoc]
      simp
    rw [label]
    rfl
  exact steps_append (one ⟨19, by decide⟩ image live pc (effect19 base s)) <|
    steps_append (one (s := a) ⟨20, by decide⟩ image live aPC branch) <|
    steps_append (one (s := b) ⟨21, by decide⟩ image live bPC (effect21 base b)) <|
    steps_append (one (s := c) ⟨22, by decide⟩ image live cPC order)
      (one (s := d) ⟨23, by decide⟩ image live dPC jump)

structure ScanHead (p : Buffers) (mem : Memory) (s : State) (top order : Nat) : Prop where
  pc : s.pc = pcAt p.entry 16
  live : s.status = .Running
  image : HasImage p.entry s.mem
  bytes : s.mem = mem
  lists : reg s 12 = p.state + 968
  index : reg s 9 = BitVec.ofNat 64 order
  size : reg s 10 = BitVec.ofNat 64 (blockBytes order)
  limit : reg s 8 = BitVec.ofNat 64 (blockBytes top)
  none : reg s 13 = BitVec.ofNat 64 noBlock

def scanEvents (p : Buffers) (first : Nat) : Nat → List Event
  | 0 => []
  | n+1 => scanPrefix p.entry (p.state + BitVec.ofNat 64 (headField first)) ++
      [plain p.entry 19, plain p.entry 20, plain p.entry 21, plain p.entry 22, plain p.entry 23] ++
      scanEvents p (first+1) n

def ScanFrame (s t : State) : Prop :=
  t.mem = s.mem ∧ t.status = s.status ∧ t.sp = s.sp ∧ t.vregs = s.vregs ∧
    (∀ r : BitVec 5, r ≠ 9 → r ≠ 10 → r ≠ 14 → reg t r = reg s r) ∧
    t.regs.read 31 = s.regs.read 31

theorem scan_ptr {p : Buffers} {m : Memory} {s : State} {top order : Nat}
    (h : ScanHead p m s top order) :
    headPtr s = p.state + BitVec.ofNat 64 (headField order) := by
  unfold headPtr headField
  rw [h.lists, h.index, BitVec.add_assoc]
  congr 1
  change BitVec.ofNat 64 968 + (BitVec.ofNat 64 order <<< (3 : Nat)) = _
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change BitVec.ofNat 64 968 + BitVec.ofNat 64 order * BitVec.ofNat 64 8 = _
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add]

theorem scan_iteration {p : Buffers} {m : Memory} {s : State} {top order : Nat}
    (h : ScanHead p m s top order) (read : s.mem.canRead (headPtr s) 8 = true)
    (empty : s.mem.read64 (headPtr s) = BitVec.ofNat 64 noBlock)
    (larger : order < top) (bound : top < 64) :
    ∃ t, Steps p.entry (scanEvents p order 1) s t ∧
      ScanHead p m t top (order+1) ∧ ScanFrame s t := by
  let middle := (examined s).setPC (pcAt p.entry 19)
  let t := scanContinue p.entry middle
  have same (r : BitVec 5) (ne : r ≠ 14) : reg middle r = reg s r :=
    putReg_other s 14 r _ ne
  have ne : reg middle 10 ≠ reg middle 8 := by
    rw [same 10 (by decide), same 8 (by decide), h.size, h.limit]
    intro eq
    have nat := congrArg BitVec.toNat eq
    have orderSize := block_max (show order < 64 by omega)
    have topSize := block_max bound
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show blockBytes order < 2^64 by omega),
      Nat.mod_eq_of_lt (show blockBytes top < 2^64 by omega)] at nat
    have expected := block_lt_block.mpr larger
    omega
  have first := scan_load p.entry s h.image h.live h.pc read
  dsimp only at first
  simp only [empty, h.none, ne_self_iff_false, if_false] at first
  rw [scan_ptr h] at first
  have next := scan_advance p.entry middle h.image h.live rfl ne
  have total := steps_append first next
  have other (r : BitVec 5) (o9 : r ≠ 9) (o10 : r ≠ 10) (o14 : r ≠ 14) : reg t r = reg s r := by
    change reg (putReg (putReg (middle.setPState _) 10 _) 9 _) r = _
    rw [putReg_other _ _ _ _ o9, putReg_other _ _ _ _ o10]
    exact same r o14
  have idx : reg t 9 = BitVec.ofNat 64 (order+1) := by
    change reg (putReg _ 9 _) 9 = _
    rw [putReg_same _ _ _ (by decide), same 9 (by decide), h.index, BitVec.ofNat_add]
    rfl
  have sizeEq : reg t 10 = BitVec.ofNat 64 (blockBytes (order+1)) := by
    change reg (putReg (putReg _ 10 _) 9 _) 10 = _
    rw [putReg_other _ _ _ _ (by decide), putReg_same _ _ _ (by decide), same 10 (by decide), h.size,
      block_double, Nat.mul_two, BitVec.ofNat_add]
  refine ⟨t, ?_, ⟨rfl, h.live, h.image, h.bytes, ?_, idx, sizeEq, ?_, ?_⟩,
    ⟨rfl, rfl, rfl, rfl, other, rfl⟩⟩
  · simpa only [scanEvents, List.append_nil] using total
  · exact (other 12 (by decide) (by decide) (by decide)).trans h.lists
  · exact (other 8 (by decide) (by decide) (by decide)).trans h.limit
  · exact (other 13 (by decide) (by decide) (by decide)).trans h.none

theorem scan_frame_trans {s u t : State} (a : ScanFrame s u) (b : ScanFrame u t) : ScanFrame s t :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, b.2.2.2.1.trans a.2.2.2.1,
    fun r j k l => (b.2.2.2.2.1 r j k l).trans (a.2.2.2.2.1 r j k l), b.2.2.2.2.2.trans a.2.2.2.2.2⟩

theorem scan_skip {p : Buffers} {m : Memory} {s : State} {top order : Nat}
    (h : ScanHead p m s top order) (count : Nat) (bound : order + count ≤ top) (max : top < 64)
    (read : ∀ k, order ≤ k → k < order+count → m.canRead
      (p.state + BitVec.ofNat 64 (headField k)) 8 = true)
    (empty : ∀ k, order ≤ k → k < order+count → m.read64
      (p.state + BitVec.ofNat 64 (headField k)) = BitVec.ofNat 64 noBlock) :
    ∃ t, Steps p.entry (scanEvents p order count) s t ∧
      ScanHead p m t top (order+count) ∧ ScanFrame s t := by
  induction count generalizing s order with
  | zero => exact ⟨s, .nil _, by simpa using h, ⟨rfl,rfl,rfl,rfl,fun _ _ _ _ => rfl, rfl⟩⟩
  | succ n ih =>
    obtain ⟨u, step, head, frame⟩ := scan_iteration h
      (by rw [scan_ptr h, h.bytes]; exact read _ (by omega) (by omega))
      (by rw [scan_ptr h, h.bytes]; exact empty _ (by omega) (by omega))
      (by omega) max
    obtain ⟨t, later, endHead, endFrame⟩ := ih (s := u) (order := order+1) head (by omega)
      (fun k a b => read k (by omega) (by omega)) (fun k a b => empty k (by omega) (by omega))
    refine ⟨t, ?_, ?_, scan_frame_trans frame endFrame⟩
    · simpa only [scanEvents, List.append_nil, List.append_assoc] using (steps_append step later)
    · rwa [show order + (n+1) = order + 1 + n by omega]

end Quic.HeapAlloc.ARM64
