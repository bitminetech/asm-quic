import Proofs.QuicDerIntGetX86_64Blocks

set_option maxHeartbeats 600000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Quic.DerIntGet.X86_64
open X86
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Load)

def nextMem (p : Public) (m : Mem) (v : BitVec 64) : Mem := m.writeSize .q p.next v

def nextRange (p : Public) (a : Address) : Prop := (region p.next 8).Contains a

def magnitudeRange (p : Public) (n : Nat) (a : Address) : Prop :=
  (region p.magnitude n).Contains a

def writtenRange (p : Public) (n : Nat) (a : Address) : Prop :=
  nextRange p a ∨ magnitudeRange p n a

def valueAt (p : Public) (m : Mem) (i : Nat) : BitVec 8 :=
  if i < p.zeroCount then 0
  else m.read (address p.input (p.copyOffset + (i-p.zeroCount)))

def writtenMem (p : Public) (m : Mem) : Nat → Mem
  | 0 => nextMem p m (BitVec.ofNat 64 p.endOffset)
  | i+1 => (writtenMem p m i).writeSize .b (address p.magnitude i) ((valueAt p m i).setWidth 64)

theorem nextMemFrame {os : OS} {l : Load os.profile} {g : Guest}
    (h : Loaded os l g) (safe : 8 ≤ g.extents.next) (v : BitVec 64) :
    ByteFrame (nextRange (key (os := os) l g.cpu)) g.cpu.mem
      (nextMem (key (os := os) l g.cpu) g.cpu.mem v) := by
  apply ByteFrame.word
  exact fun i hi => contains_of_index _ (valid_mono safe h.geometry.nextValid) hi

theorem writeFrame {os : OS} {l : Load os.profile} {g : Guest} (h : Loaded os l g)
    (safe : 8 ≤ g.extents.next) (n : Nat) (fitted : n ≤ g.extents.magnitude) :
    ByteFrame (writtenRange (key (os := os) l g.cpu) n) g.cpu.mem
      (writtenMem (key (os := os) l g.cpu) g.cpu.mem n) := by
  let p := key (os := os) l g.cpu
  induction n with
  | zero => exact (nextMemFrame h safe _).mono (fun _ hn => .inl hn)
  | succ n ih =>
    have earlier : ByteFrame (writtenRange p (n+1)) g.cpu.mem (writtenMem p g.cpu.mem n) :=
      (ih (by omega)).mono (fun a ha => ha.imp id (contains_mono (by omega)))
    exact earlier.trans (ByteFrame.byte (Or.inr (contains_of_index p.magnitude
      (valid_mono fitted h.geometry.magnitudeValid) (by omega))))

theorem writeOutputFrame {os : OS} {l : Load os.profile} {g : Guest} (h : Loaded os l g)
    (safe : 8 ≤ g.extents.next) (n : Nat) (fitted : n ≤ g.extents.magnitude) :
    ByteFrame (OutputRange (key (os := os) l g.cpu) g.extents) g.cpu.mem
      (writtenMem (key (os := os) l g.cpu) g.cpu.mem n) :=
  (writeFrame h safe n fitted).mono (fun _ ha => ha.imp (contains_mono safe) (contains_mono fitted))

theorem updateCell {os : OS} {l : Load os.profile} {g : Guest} (h : Loaded os l g)
    (n : Nat) (fit : n ≤ g.extents.magnitude) (i : Nat) (hi : i < n) :
    let p := key (os := os) l g.cpu
    (writtenMem p g.cpu.mem n).read (address p.magnitude i) = valueAt p g.cpu.mem i := by
  dsimp only
  let p := key (os := os) l g.cpu
  induction n with
  | zero => omega
  | succ n ih =>
    rw [writtenMem, readByteWrite]
    by_cases ei : i = n
    · simp [ei, BitVec.setWidth_setWidth_of_le]
    · have sep : address p.magnitude i ≠ address p.magnitude n := by
        intro eq
        have q := congrArg BitVec.toNat eq
        rw [add_toNat p.magnitude h.geometry.magnitudeValid (by omega),
          add_toNat p.magnitude h.geometry.magnitudeValid (by omega)] at q
        omega
      rw [if_neg sep]
      exact ih (by omega) (by omega)

theorem publishedWord {os : OS} {l : Load os.profile} {g : Guest} (h : Loaded os l g)
    (safe : 8 ≤ g.extents.next) (n : Nat) (fit : n ≤ g.extents.magnitude) :
    let p := key (os := os) l g.cpu
    (writtenMem p g.cpu.mem n).readSize .q p.next = BitVec.ofNat 64 p.endOffset := by
  dsimp only
  let p := key (os := os) l g.cpu
  induction n with
  | zero =>
    change (g.cpu.mem.writeSize .q p.next (BitVec.ofNat 64 p.endOffset)).readSize .q p.next = _
    exact readWordWrite g.cpu.mem p.next _
  | succ n ih =>
    rw [writtenMem]
    have unique (i : Nat) (hi : i < 8) :
        address p.next i ≠ address p.magnitude n := by
      intro eq
      have w := contains_of_index p.next h.geometry.nextValid (by omega : i < g.extents.next)
      have m := contains_of_index p.magnitude h.geometry.magnitudeValid (by omega : n < g.extents.magnitude)
      exact h.geometry.outputsDisjoint _ w (eq ▸ m)
    have frame : ByteFrame (· = address p.magnitude n) (writtenMem p g.cpu.mem n)
        ((writtenMem p g.cpu.mem n).writeSize .b (address p.magnitude n) ((valueAt p g.cpu.mem n).setWidth 64)) :=
      ByteFrame.byte rfl
    have same : ((writtenMem p g.cpu.mem n).writeSize .b (address p.magnitude n)
        ((valueAt p g.cpu.mem n).setWidth 64)).readSize .q p.next =
        (writtenMem p g.cpu.mem n).readSize .q p.next :=
      agreeReadN _ _ _ _ (fun i hi => frame _ (unique i hi))
    rw [same]
    exact ih (by omega)

/-- The remaining count is positive on entry to either loop body. -/
structure ZeroState (p : Public) (m : Mem) (i : Nat) (s : Cpu) : Prop where
  pc : s.rip = address p.entry (if i < p.zeroCount then 169 else 180)
  dest : s.regs.rcx = address p.magnitude i
  remaining : s.regs.r9 = BitVec.ofNat 64 (p.zeroCount-i)
  source : s.regs.rdi = address p.input p.copyOffset
  width : s.regs.r10 = BitVec.ofNat 64 p.copyCount
  stack : s.regs.rsp = p.stack
  mem : s.mem = writtenMem p m i

structure CopyState (p : Public) (m : Mem) (i : Nat) (s : Cpu) : Prop where
  pc : s.rip = address p.entry (if i < p.copyCount then 180 else 196)
  dest : s.regs.rcx = address p.magnitude (p.zeroCount+i)
  remaining : s.regs.r10 = BitVec.ofNat 64 (p.copyCount-i)
  source : s.regs.rdi = address p.input (p.copyOffset+i)
  stack : s.regs.rsp = p.stack
  mem : s.mem = writtenMem p m (p.zeroCount+i)

@[simp] theorem decBranch (a : Address) (f : Flags) :
    Cc.ne.eval (Flags.dec .q a f) = decide (a - 1#64 ≠ 0#64) := by
  apply Bool.eq_iff_iff.mpr
  simp [Cc.eval, Flags.dec, Flags.fromResult, Flags.sub, Flags.subResult, Value.isZero,
    Value.trunc, Size.mask, show ∀ a : Address, a &&& 18446744073709551615#64 = a from
      fun _ => BitVec.and_allOnes]

private theorem byteMask (b : BitVec 8) :
    b.setWidth 64 &&& Size.b.mask = b.setWidth 64 := by
  change b.setWidth 64 &&& 255#64 = b.setWidth 64
  have narrow : (b.setWidth 64).setWidth 8 = b := by
    apply BitVec.eq_of_toNat_eq
    simp [byteWordNat]
  rw [trimByte, narrow]

def zeroTrace (p : Public) (i : Nat) : List Access :=
  [writeAt p.entry 169 (address p.magnitude i) 1,
    event p.entry 172, event p.entry 175, event p.entry 178]

def copyTrace (p : Public) (i : Nat) : List Access :=
  [readAt p.entry 180 (address p.input (p.copyOffset + i)) 1,
    writeAt p.entry 183 (address p.magnitude (p.zeroCount + i)) 1,
    event p.entry 185, event p.entry 188, event p.entry 191, event p.entry 194]

private theorem decrement (n : Nat) (positive : 0 < n) (bound : n < 2^64) :
    BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n-1) := by
  apply BitVec.eq_of_toNat_eq
  have nval : (BitVec.ofNat 64 n).toNat = n := by simp [Nat.mod_eq_of_lt bound]
  have ordered : 1#64 ≤ BitVec.ofNat 64 n := BitVec.le_def.mpr (by simp [nval]; omega)
  rw [BitVec.toNat_sub_of_le ordered, nval]
  simp [Nat.mod_eq_of_lt (by omega : n-1 < 2^64)]

private theorem ofNat_zero (n : Nat) (bound : n < 2^64) :
    BitVec.ofNat 64 n = 0#64 ↔ n = 0 := by
  rw [← BitVec.toNat_inj]
  simp [Nat.mod_eq_of_lt bound]

@[simp] private theorem addrZero (a : Address) : address a 0 = a := by simp [address]

private theorem nextAddress (a : Address) (i : Nat) :
    address a i + 1#64 = address a (i+1) := by
  simpa only [address] using address_add a i 1

set_option maxHeartbeats 500000 in
theorem zeroStep {os : OS} {l : Load os.profile} {g : Guest} {s : Cpu}
    (h : Loaded os l g) (p := key (os := os) l g.cpu)
    (same : p = key (os := os) l g.cpu := by rfl)
    (writtenNext : 8 ≤ g.extents.next) (room : 32 ≤ g.extents.magnitude)
    (i : Nat) (hi : i < p.zeroCount) (inv : ZeroState p g.cpu.mem i s)
    (live : s.ms = none) :
    ∃ t, Executes p.entry (zeroTrace p i) s t ∧ Frame s t ∧
      t.ms = none ∧ ZeroState p g.cpu.mem (i+1) t := by
  subst p
  let p := key (os := os) l g.cpu
  change i < p.zeroCount at hi
  change ZeroState p g.cpu.mem i s at inv
  have ⟨pc, dest, rem, src, width, stack, mem⟩ := inv
  have hz : p.zeroCount ≤ 32 := Nat.sub_le _ _
  have posPC : s.rip = address p.entry 169 := by simpa [hi] using pc
  have before : ByteFrame (OutputRange p g.extents) g.cpu.mem (writtenMem p g.cpu.mem i) :=
    writeOutputFrame h writtenNext i (by omega)
  have after : ByteFrame (OutputRange p g.extents) g.cpu.mem (writtenMem p g.cpu.mem (i+1)) :=
    writeOutputFrame h writtenNext (i+1) (by omega)
  have ret : canonical (s.mem.readSize .q s.regs.rsp) = true := by
    rw [mem, stack, show p.stack = g.cpu.regs.rsp from rfl, before.stack h]
    exact h.canonicalReturn
  have ret' : canonical (((writtenMem p g.cpu.mem (i+1)).readSize .q g.cpu.regs.rsp)) = true := by
    rw [after.stack h]
    exact h.canonicalReturn
  have wrStack : canonical ((s.mem.writeSize .b (address p.magnitude i) 0#64).readSize .q s.regs.rsp) = true := by
    rw [mem, stack, show p.stack = g.cpu.regs.rsp from rfl]
    simpa only [writtenMem, valueAt, if_pos hi] using ret'
  have img : HasImage p.entry s.mem := by rw [mem]; exact before.image h
  have img' : HasImage p.entry (s.mem.writeSize .b (address p.magnitude i) 0#64) := by
    rw [mem]
    simpa only [writtenMem, valueAt, if_pos hi] using after.image h
  have dec := decrement (p.zeroCount-i) (by omega) (by omega)
  have sub : p.zeroCount - i - 1 = p.zeroCount - (i+1) := by omega
  have test := ofNat_zero (p.zeroCount-(i+1)) (by omega)
  let is : List Nat := [45, 46, 47, 48]
  have ready : BlockReady p.entry is s := by
    simp [is, BlockReady, scalar, atPC, store, unary, write, reg, branch, byteWord, Regs.get, Regs.set,
      address_zero, encodings, inst, offset, offsets, observe, Ea.addr, Ea.offset, Scale.toVal, posPC, dest, rem, img, img', ret, wrStack, BitVec.and_allOnes]
  obtain ⟨run, frame, finalLive⟩ := blockExec ready live (codeCanonical h)
  have obs : blockTrace p.entry is s = zeroTrace p i := by
    simp [is, zeroTrace, blockTrace, observation, scalar, atPC, store, unary, write, reg, branch, byteWord, Regs.get, Regs.set,
      address_zero, encodings, inst, offset, offsets, observe, Ea.addr, Ea.offset, Scale.toVal, dest, posPC, readAt, writeAt, event]
  rw [obs] at run
  refine ⟨_, run, frame, finalLive, ?_⟩
  change ZeroState p g.cpu.mem (i+1) (along p.entry is s)
  constructor <;>
    simp [is, along, scalar, atPC, store, unary, write, reg, branch, byteWord, Regs.get, Regs.set,
      address_zero, encodings, inst, offset, offsets, observe, Ea.addr, Ea.offset, Scale.toVal, posPC, dest, rem, src, width, stack, mem,
      dec, sub, test, nextAddress, writtenMem, valueAt, hi]
  all_goals by_cases guard : i+1 < p.zeroCount <;>
    simp [guard, src, width, stack, mem, writtenMem, valueAt, hi, show p.zeroCount - (i+1) = 0 ↔ ¬ i+1 < p.zeroCount by omega]

set_option maxHeartbeats 500000 in
theorem copyStep {os : OS} {l : Load os.profile} {g : Guest} {s : Cpu}
    (h : Loaded os l g) (p := key (os := os) l g.cpu)
    (same : p = key (os := os) l g.cpu := by rfl)
    (writtenNext : 8 ≤ g.extents.next) (room : 32 ≤ g.extents.magnitude)
    (total : p.zeroCount + p.copyCount = 32)
    (inputFit : p.copyOffset + p.copyCount ≤ g.extents.input)
    (i : Nat) (hi : i < p.copyCount) (inv : CopyState p g.cpu.mem i s)
    (live : s.ms = none) :
    ∃ t, Executes p.entry (copyTrace p i) s t ∧ Frame s t ∧
      t.ms = none ∧ CopyState p g.cpu.mem (i+1) t := by
  subst p
  let p := key (os := os) l g.cpu
  change i < p.copyCount at hi
  change p.zeroCount + p.copyCount = 32 at total
  change p.copyOffset + p.copyCount ≤ g.extents.input at inputFit
  change CopyState p g.cpu.mem i s at inv
  obtain ⟨pc, dest, rem, src, stack, mem⟩ := inv
  have posPC : s.rip = address p.entry 180 := by simpa [hi] using pc
  have before : ByteFrame (OutputRange p g.extents) g.cpu.mem
      (writtenMem p g.cpu.mem (p.zeroCount+i)) :=
    writeOutputFrame h writtenNext _ (by omega)
  have after : ByteFrame (OutputRange p g.extents) g.cpu.mem
      (writtenMem p g.cpu.mem (p.zeroCount+i+1)) :=
    writeOutputFrame h writtenNext _ (by omega)
  have ret : canonical (s.mem.readSize .q s.regs.rsp) = true := by
    rw [mem, stack, show p.stack = g.cpu.regs.rsp from rfl, before.stack h]
    exact h.canonicalReturn
  have ret' : canonical (((writtenMem p g.cpu.mem (p.zeroCount+i+1)).readSize .q g.cpu.regs.rsp)) = true := by
    rw [after.stack h]
    exact h.canonicalReturn
  have img : HasImage p.entry s.mem := by rw [mem]; exact before.image h
  have value : valueAt p g.cpu.mem (p.zeroCount+i) =
      g.cpu.mem.read (address p.input (p.copyOffset+i)) := by simp [valueAt, show ¬ p.zeroCount+i < p.zeroCount by omega]
  have wrStack : canonical ((s.mem.writeSize .b (address p.magnitude (p.zeroCount+i))
      ((g.cpu.mem.read (address p.input (p.copyOffset+i))).setWidth 64)).readSize .q s.regs.rsp) = true := by
    rw [mem, stack, show p.stack = g.cpu.regs.rsp from rfl]
    simpa only [writtenMem, value] using ret'
  have img' : HasImage p.entry
      (s.mem.writeSize .b (address p.magnitude (p.zeroCount+i))
        ((g.cpu.mem.read (address p.input (p.copyOffset+i))).setWidth 64)) := by
    rw [mem]
    simpa only [writtenMem, value] using after.image h
  have byte : s.mem.read (address p.input (p.copyOffset+i)) =
      g.cpu.mem.read (address p.input (p.copyOffset+i)) := by
    rw [mem]
    exact before.input h _ (by omega)
  have dec := decrement (p.copyCount-i) (by omega) (by omega)
  have sub : p.copyCount - i - 1 = p.copyCount - (i+1) := by omega
  have test := ofNat_zero (p.copyCount-(i+1)) (by omega)
  let is : List Nat := [49, 50, 51, 52, 53, 54]
  have ready : BlockReady p.entry is s := by
    simp [is, BlockReady, scalar, atPC, store, unary, write, reg, branch, byteWord, Regs.get, Regs.set,
      address_zero, encodings, inst, offset, offsets, observe, Ea.addr, Ea.offset, Scale.toVal, posPC, dest, rem, src, img, img', ret, wrStack, byte, byteMask]
  obtain ⟨run, frame, finalLive⟩ := blockExec ready live (codeCanonical h)
  have obs : blockTrace p.entry is s = copyTrace p i := by
    simp [is, copyTrace, blockTrace, observation, scalar, atPC, store, unary, write, reg, branch, byteWord, Regs.get, Regs.set,
      address_zero, encodings, inst, offset, offsets, observe, Ea.addr, Ea.offset, Scale.toVal, dest, src, posPC, readAt, writeAt, event]
  rw [obs] at run
  refine ⟨_, run, frame, finalLive, ?_⟩
  change CopyState p g.cpu.mem (i+1) (along p.entry is s)
  constructor <;>
    simp [is, along, scalar, atPC, store, unary, write, reg, branch, byteWord, Regs.get, Regs.set,
      address_zero, encodings, inst, offset, offsets, observe, Ea.addr, Ea.offset, Scale.toVal, posPC, dest, rem, src, stack,
      dec, sub, test, nextAddress, Nat.add_assoc, byte, byteMask]
  all_goals by_cases guard : i+1 < p.copyCount <;>
    simp [guard, stack, mem, ← Nat.add_assoc, writtenMem, value,
      show p.copyCount - (i+1) = 0 ↔ ¬ i+1 < p.copyCount by omega]

def loopTrace (event : Nat → List Access) (i : Nat) : Nat → List Access
  | 0 => []
  | n+1 => event i ++ loopTrace event (i+1) n

theorem zeroLoop {os : OS} {l : Load os.profile} {g : Guest}
    (h : Loaded os l g) (writtenNext : 8 ≤ g.extents.next)
    (room : 32 ≤ g.extents.magnitude) :
    let p := key (os := os) l g.cpu
    ∀ (n i : Nat) (s : Cpu), i+n = p.zeroCount →
    ZeroState p g.cpu.mem i s → s.ms = none →
    ∃ t, Executes p.entry (loopTrace (zeroTrace p) i n) s t ∧ Frame s t ∧
      t.ms = none ∧ ZeroState p g.cpu.mem p.zeroCount t := by
  dsimp only
  let p := key (os := os) l g.cpu
  intro n
  induction n with
  | zero =>
    intro i s eq inv live
    simp only [Nat.add_zero] at eq
    exact ⟨s, .stop _, .refl s, live, eq ▸ inv⟩
  | succ n ih =>
    intro i s eq inv live
    have progress : i < p.zeroCount := by
      change i + (n+1) = p.zeroCount at eq
      omega
    obtain ⟨u, run, frame, alive, after⟩ := zeroStep h p rfl writtenNext room i progress inv live
    obtain ⟨t, tail, tailFrame, finalLive, final⟩ := ih (i+1) u (by omega) after alive
    exact ⟨t, join run tail, frame.trans tailFrame, finalLive, final⟩

theorem copyLoop {os : OS} {l : Load os.profile} {g : Guest}
    (h : Loaded os l g) (writtenNext : 8 ≤ g.extents.next)
    (room : 32 ≤ g.extents.magnitude) :
    let p := key (os := os) l g.cpu
    p.zeroCount + p.copyCount = 32 →
    p.copyOffset + p.copyCount ≤ g.extents.input →
    ∀ (n i : Nat) (s : Cpu), i+n = p.copyCount →
    CopyState p g.cpu.mem i s → s.ms = none →
    ∃ t, Executes p.entry (loopTrace (copyTrace p) i n) s t ∧ Frame s t ∧
      t.ms = none ∧ CopyState p g.cpu.mem p.copyCount t := by
  dsimp only
  let p := key (os := os) l g.cpu
  intro total fit n
  induction n with
  | zero =>
    intro i s eq inv live
    simp only [Nat.add_zero] at eq
    exact ⟨s, .stop _, .refl s, live, eq ▸ inv⟩
  | succ n ih =>
    intro i s eq inv live
    have progress : i < p.copyCount := by
      change i + (n+1) = p.copyCount at eq
      omega
    obtain ⟨u, run, frame, alive, after⟩ := copyStep h p rfl writtenNext room total fit i progress inv live
    obtain ⟨t, tail, tailFrame, finalLive, final⟩ := ih (i+1) u (by omega) after alive
    exact ⟨t, join run tail, frame.trans tailFrame, finalLive, final⟩

end Quic.DerIntGet.X86_64
