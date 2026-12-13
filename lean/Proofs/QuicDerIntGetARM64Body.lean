import Proofs.QuicDerIntGetARM64Memory
import Proofs.QuicDerIntGetARM64Prefix

set_option maxHeartbeats 12000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Quic.DerIntGet.ARM64
open Arm64
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Load)

def BlockReady (base : Address) : List Nat → State → Prop
  | [], _ => True
  | i :: is, s => i < 64 ∧ s.pc = site base i ∧ allowed s i ∧
      HasImage base s.mem ∧ BlockReady base is (scalar base s i)

def blockTrace (base : Address) : List Nat → State → List Access
  | [], _ => []
  | i :: is, s => observation base s i :: blockTrace base is (scalar base s i)

theorem blockExec {base is s} (ready : BlockReady base is s) (live : s.status = .Running) :
    Executes base (blockTrace base is s) s (along base is s) ∧
    Frame s (along base is s) ∧ (along base is s).status = .Running := by
  induction is generalizing s with
  | nil => exact ⟨.stop _, Frame.refl _, live⟩
  | cons i is ih =>
    obtain ⟨hi, pc, grant, image, rest⟩ := ready
    have frame := scalarFrame base s i hi
    have step := executesScalar base s i hi pc grant image live
    obtain ⟨run, preserved, after⟩ := ih rest ((scalarLive base s i hi).trans live)
    exact ⟨join step run, frame.trans preserved, after⟩

theorem Plan.frame {p is s t} (plan : Plan p is s t) : Frame s t := by
  induction is generalizing s with
  | nil =>
    have eq : s = t := plan
    subst t
    exact Frame.refl _
  | cons i is ih =>
    obtain ⟨hi, _, _, _, _, _, tail⟩ := plan
    exact (scalarFrame p.entry s i hi).trans (ih tail)

def nextMem (p : Public) (m : Memory) (v : BitVec 64) : Memory := m.write64 p.next v

def nextRange (p : Public) (a : Address) : Prop := (region p.next 8).Contains a

def magnitudeRange (p : Public) (n : Nat) (a : Address) : Prop :=
  (region p.magnitude n).Contains a

def writtenRange (p : Public) (n : Nat) (a : Address) : Prop :=
  nextRange p a ∨ magnitudeRange p n a

def valueAt (p : Public) (m : Memory) (i : Nat) : BitVec 8 :=
  if i < p.zeroCount then 0
  else m.read8 (address p.input (p.copyOffset + (i-p.zeroCount)))

def writtenMem (p : Public) (m : Memory) : Nat → Memory
  | 0 => nextMem p m (BitVec.ofNat 64 p.endOffset)
  | i+1 => (writtenMem p m i).write8 (address p.magnitude i) (valueAt p m i)

theorem nextMemFrame {os : OS} {l : Load os.profile} {g : Guest}
    (h : Loaded os l g) (safe : 8 ≤ g.extents.next) (v : BitVec 64) :
    ByteFrame (nextRange (key (os := os) l g.state)) g.state.mem
      (nextMem (key (os := os) l g.state) g.state.mem v) := by
  apply ByteFrame.word
  exact fun i hi => contains_of_index _ (valid_mono safe h.geometry.nextValid) hi

theorem writeFrame {os : OS} {l : Load os.profile} {g : Guest} (h : Loaded os l g)
    (safe : 8 ≤ g.extents.next) (n : Nat) (fitted : n ≤ g.extents.magnitude) :
    ByteFrame (writtenRange (key (os := os) l g.state) n) g.state.mem
      (writtenMem (key (os := os) l g.state) g.state.mem n) := by
  let p := key (os := os) l g.state
  induction n with
  | zero => exact (nextMemFrame h safe _).mono (fun _ hn => .inl hn)
  | succ n ih =>
    have earlier : ByteFrame (writtenRange p (n+1)) g.state.mem (writtenMem p g.state.mem n) :=
      (ih (by omega)).mono (fun a ha => ha.imp id (contains_mono (by omega)))
    exact earlier.trans (ByteFrame.byte (Or.inr (contains_of_index p.magnitude
      (valid_mono fitted h.geometry.magnitudeValid) (by omega))))

theorem writeOutputFrame {os : OS} {l : Load os.profile} {g : Guest} (h : Loaded os l g)
    (safe : 8 ≤ g.extents.next) (n : Nat) (fitted : n ≤ g.extents.magnitude) :
    ByteFrame (OutputRange (key (os := os) l g.state) g.extents) g.state.mem
      (writtenMem (key (os := os) l g.state) g.state.mem n) :=
  (writeFrame h safe n fitted).mono (fun _ ha => ha.imp (contains_mono safe) (contains_mono fitted))

theorem inputOutside {os : OS} {l : Load os.profile} {g : Guest} (h : Loaded os l g)
    (i : Nat) (hi : i < g.extents.input) :
    ¬ OutputRange (key (os := os) l g.state) g.extents
      (address (key (os := os) l g.state).input i) := by
  let p := key (os := os) l g.state
  have input := contains_of_index p.input h.geometry.inputValid hi
  intro output
  exact output.elim
    (fun hn => h.geometry.disjoint _ (by simp) _ (by simp only [List.mem_cons]; exact .inl rfl) _ hn input)
    (fun hm => h.geometry.disjoint _ (by simp) _ (by simp only [List.mem_cons]; exact .inl rfl) _ hm input)

theorem updateCell {os : OS} {l : Load os.profile} {g : Guest} (h : Loaded os l g)
    (n : Nat) (fit : n ≤ g.extents.magnitude) (i : Nat) (hi : i < n) :
    let p := key (os := os) l g.state
    (writtenMem p g.state.mem n).read8 (address p.magnitude i) = valueAt p g.state.mem i := by
  dsimp only
  let p := key (os := os) l g.state
  induction n with
  | zero => omega
  | succ n ih =>
    rw [writtenMem, readByteWrite]
    by_cases ei : i = n
    · simp [ei]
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
    let p := key (os := os) l g.state
    (writtenMem p g.state.mem n).read64 p.next = BitVec.ofNat 64 p.endOffset := by
  dsimp only
  let p := key (os := os) l g.state
  induction n with
  | zero => exact readWordWrite _ _ _
  | succ n ih =>
    rw [writtenMem]
    have unique (i : Nat) (hi : i < 8) :
        address p.next i ≠ address p.magnitude n := by
      intro eq
      have w := contains_of_index p.next h.geometry.nextValid (by omega : i < g.extents.next)
      have m := contains_of_index p.magnitude h.geometry.magnitudeValid (by omega : n < g.extents.magnitude)
      exact h.geometry.outputsDisjoint _ w (eq ▸ m)
    have frame : ByteFrame (· = address p.magnitude n) (writtenMem p g.state.mem n)
        ((writtenMem p g.state.mem n).write8 (address p.magnitude n) (valueAt p g.state.mem n)) :=
      ByteFrame.byte rfl
    rw [frame.read64 unique]
    exact ih (by omega)

/-- The remaining count is positive on entry to either loop body. -/
structure ZeroState (p : Public) (m : Memory) (i : Nat) (s : State) : Prop where
  pc : s.pc = site p.entry (if i < p.zeroCount then 47 else 51)
  dest : r64 s .x3 = address p.magnitude i
  remaining : r64 s .x9 = BitVec.ofNat 64 (p.zeroCount-i)
  source : r64 s .x0 = address p.input p.copyOffset
  width : r64 s .x10 = BitVec.ofNat 64 p.copyCount
  link : r64 s .lr = p.continuation
  mem : s.mem = writtenMem p m i

structure CopyState (p : Public) (m : Memory) (i : Nat) (s : State) : Prop where
  pc : s.pc = site p.entry (if i < p.copyCount then 51 else 57)
  dest : r64 s .x3 = address p.magnitude (p.zeroCount+i)
  remaining : r64 s .x10 = BitVec.ofNat 64 (p.copyCount-i)
  source : r64 s .x0 = address p.input (p.copyOffset+i)
  link : r64 s .lr = p.continuation
  mem : s.mem = writtenMem p m (p.zeroCount+i)

def zeroTrace (p : Public) (i : Nat) : List Access :=
  [writeAt p.entry 188 (address p.magnitude i) 1,
    event p.entry 192, event p.entry 196, event p.entry 200]

def copyTrace (p : Public) (i : Nat) : List Access :=
  [readAt p.entry 204 (address p.input (p.copyOffset + i)) 1,
    writeAt p.entry 208 (address p.magnitude (p.zeroCount + i)) 1,
    event p.entry 212, event p.entry 216, event p.entry 220, event p.entry 224]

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

set_option maxHeartbeats 3000000 in
theorem zeroStep {os : OS} {l : Load os.profile} {g : Guest} {s : State}
    (h : Loaded os l g) (p := key (os := os) l g.state)
    (same : p = key (os := os) l g.state := by rfl)
    (writtenNext : 8 ≤ g.extents.next) (room : 32 ≤ g.extents.magnitude)
    (i : Nat) (hi : i < p.zeroCount) (inv : ZeroState p g.state.mem i s)
    (live : s.status = .Running) :
    ∃ t, Executes p.entry (zeroTrace p i) s t ∧ Frame s t ∧
      t.status = .Running ∧ ZeroState p g.state.mem (i+1) t := by
  subst p
  let p := key (os := os) l g.state
  change i < p.zeroCount at hi
  change ZeroState p g.state.mem i s at inv
  have ⟨pc, dest, rem, src, width, link, mem⟩ := inv
  have hz : p.zeroCount ≤ 32 := Nat.sub_le _ _
  have atPC : s.pc = site p.entry 47 := by simpa [hi] using pc
  have before : ByteFrame (OutputRange p g.extents) g.state.mem (writtenMem p g.state.mem i) :=
    writeOutputFrame h writtenNext i (by omega)
  have after : ByteFrame (OutputRange p g.extents) g.state.mem (writtenMem p g.state.mem (i+1)) :=
    writeOutputFrame h writtenNext (i+1) (by omega)
  have img : HasImage p.entry s.mem := by rw [mem]; exact before.image h
  have img' : HasImage p.entry (s.mem.write8 (address p.magnitude i) 0) := by
    rw [mem]
    simpa only [writtenMem, valueAt, if_pos hi] using after.image h
  have write : s.mem.canWrite (address p.magnitude i) 1 = true := by
    rw [mem, before.canWrite]
    exact h.magnitudeWritable _ (by omega)
  have dec := decrement (p.zeroCount-i) (by omega) (by omega)
  have sub : p.zeroCount - i - 1 = p.zeroCount - (i+1) := by omega
  have test := ofNat_zero (p.zeroCount-(i+1)) (by omega)
  change s.regs.regs 3#5 = _ at dest
  change s.regs.regs 9#5 = _ at rem
  change s.regs.regs 0#5 = _ at src
  change s.regs.regs 10#5 = _ at width
  change s.regs.regs 30#5 = _ at link
  let is : List Nat := [47, 48, 49, 50]
  have ready : BlockReady p.entry is s := by
    simp [is, BlockReady, allowed, scalar, use, r64, State.setPC, State.setMem, State.writeReg64,
      State.readReg64, RegFile.read, RegFile.write, atPC, dest, rem, img, img', write] <;> exact img'
  obtain ⟨run, frame, finalLive⟩ := blockExec ready live
  have obs : blockTrace p.entry is s = zeroTrace p i := by
    simp [is, zeroTrace, blockTrace, observation, scalar, use, r64, State.setPC, State.setMem,
      State.writeReg64, State.readReg64, RegFile.read, RegFile.write, dest]
  rw [obs] at run
  refine ⟨_, run, frame, finalLive, ?_⟩
  change ZeroState p g.state.mem (i+1) (along p.entry is s)
  constructor <;>
    simp [is, along, scalar, use, r64, State.setPC, State.setMem, State.writeReg64,
      State.readReg64, RegFile.read, RegFile.write, atPC, dest, rem, src, width, link, mem,
      dec, sub, test, nextAddress, writtenMem, valueAt, hi]
  all_goals by_cases guard : i+1 < p.zeroCount <;>
    simp [guard, src, width, link, mem, writtenMem, valueAt, hi, show p.zeroCount - (i+1) = 0 ↔ ¬ i+1 < p.zeroCount by omega]

set_option maxHeartbeats 3000000 in
theorem copyStep {os : OS} {l : Load os.profile} {g : Guest} {s : State}
    (h : Loaded os l g) (p := key (os := os) l g.state)
    (same : p = key (os := os) l g.state := by rfl)
    (writtenNext : 8 ≤ g.extents.next) (room : 32 ≤ g.extents.magnitude)
    (total : p.zeroCount + p.copyCount = 32)
    (inputFit : p.copyOffset + p.copyCount ≤ g.extents.input)
    (i : Nat) (hi : i < p.copyCount) (inv : CopyState p g.state.mem i s)
    (live : s.status = .Running) :
    ∃ t, Executes p.entry (copyTrace p i) s t ∧ Frame s t ∧
      t.status = .Running ∧ CopyState p g.state.mem (i+1) t := by
  subst p
  let p := key (os := os) l g.state
  change i < p.copyCount at hi
  change p.zeroCount + p.copyCount = 32 at total
  change p.copyOffset + p.copyCount ≤ g.extents.input at inputFit
  change CopyState p g.state.mem i s at inv
  obtain ⟨pc, dest, rem, src, link, mem⟩ := inv
  have atPC : s.pc = site p.entry 51 := by simpa [hi] using pc
  have before : ByteFrame (OutputRange p g.extents) g.state.mem
      (writtenMem p g.state.mem (p.zeroCount+i)) :=
    writeOutputFrame h writtenNext _ (by omega)
  have after : ByteFrame (OutputRange p g.extents) g.state.mem
      (writtenMem p g.state.mem (p.zeroCount+i+1)) :=
    writeOutputFrame h writtenNext _ (by omega)
  have img : HasImage p.entry s.mem := by rw [mem]; exact before.image h
  have value : valueAt p g.state.mem (p.zeroCount+i) =
      g.state.mem.read8 (address p.input (p.copyOffset+i)) := by simp [valueAt, show ¬ p.zeroCount+i < p.zeroCount by omega]
  have img' : HasImage p.entry
      (s.mem.write8 (address p.magnitude (p.zeroCount+i))
        (g.state.mem.read8 (address p.input (p.copyOffset+i)))) := by
    rw [mem]
    simpa only [writtenMem, value] using after.image h
  have read : s.mem.canRead (address p.input (p.copyOffset+i)) 1 = true := by
    rw [mem, before.canRead (inputOutside h _ (by omega))]
    exact h.inputReadable _ (by omega)
  have byte : s.mem.read8 (address p.input (p.copyOffset+i)) =
      g.state.mem.read8 (address p.input (p.copyOffset+i)) := by
    rw [mem]
    exact before.input h _ (by omega)
  have byteWidth (b : BitVec 8) : (b.setWidth 64).setWidth 8 = b := by
    apply BitVec.eq_of_toNat_eq
    simp [byteWord]
  have write : s.mem.canWrite (address p.magnitude (p.zeroCount+i)) 1 = true := by
    rw [mem, before.canWrite]
    exact h.magnitudeWritable _ (by omega)
  have dec := decrement (p.copyCount-i) (by omega) (by omega)
  have sub : p.copyCount - i - 1 = p.copyCount - (i+1) := by omega
  have test := ofNat_zero (p.copyCount-(i+1)) (by omega)
  change s.regs.regs 3#5 = _ at dest
  change s.regs.regs 10#5 = _ at rem
  change s.regs.regs 0#5 = _ at src
  change s.regs.regs 30#5 = _ at link
  let is : List Nat := [51, 52, 53, 54, 55, 56]
  have ready : BlockReady p.entry is s := by
    simp [is, BlockReady, allowed, scalar, use, r64, State.setPC, State.setMem, State.writeReg64,
      State.readReg64, RegFile.read, RegFile.write, atPC, dest, rem, src, img, img', read, write,
      byte, byteWidth] <;> exact img'
  obtain ⟨run, frame, finalLive⟩ := blockExec ready live
  have obs : blockTrace p.entry is s = copyTrace p i := by
    simp [is, copyTrace, blockTrace, observation, scalar, use, r64, State.setPC, State.setMem,
      State.writeReg64, State.readReg64, RegFile.read, RegFile.write, dest, src]
  rw [obs] at run
  refine ⟨_, run, frame, finalLive, ?_⟩
  change CopyState p g.state.mem (i+1) (along p.entry is s)
  constructor <;>
    simp [is, along, scalar, use, r64, State.setPC, State.setMem, State.writeReg64,
      State.readReg64, RegFile.read, RegFile.write, atPC, dest, rem, src, link,
      dec, sub, test, nextAddress, Nat.add_assoc, byte, byteWidth]
  all_goals by_cases guard : i+1 < p.copyCount <;>
    simp [guard, link, mem, ← Nat.add_assoc, writtenMem, value,
      show p.copyCount - (i+1) = 0 ↔ ¬ i+1 < p.copyCount by omega]

def loopTrace (event : Nat → List Access) (i : Nat) : Nat → List Access
  | 0 => []
  | n+1 => event i ++ loopTrace event (i+1) n

theorem zeroLoop {os : OS} {l : Load os.profile} {g : Guest}
    (h : Loaded os l g) (writtenNext : 8 ≤ g.extents.next)
    (room : 32 ≤ g.extents.magnitude) :
    let p := key (os := os) l g.state
    ∀ (n i : Nat) (s : State), i+n = p.zeroCount →
    ZeroState p g.state.mem i s → s.status = .Running →
    ∃ t, Executes p.entry (loopTrace (zeroTrace p) i n) s t ∧ Frame s t ∧
      t.status = .Running ∧ ZeroState p g.state.mem p.zeroCount t := by
  dsimp only
  let p := key (os := os) l g.state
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
    let p := key (os := os) l g.state
    p.zeroCount + p.copyCount = 32 →
    p.copyOffset + p.copyCount ≤ g.extents.input →
    ∀ (n i : Nat) (s : State), i+n = p.copyCount →
    CopyState p g.state.mem i s → s.status = .Running →
    ∃ t, Executes p.entry (loopTrace (copyTrace p) i n) s t ∧ Frame s t ∧
      t.status = .Running ∧ CopyState p g.state.mem p.copyCount t := by
  dsimp only
  let p := key (os := os) l g.state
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

end Quic.DerIntGet.ARM64
