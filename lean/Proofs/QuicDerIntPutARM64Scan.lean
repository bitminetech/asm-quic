import Proofs.QuicDerIntPutARM64Memory
import Proofs.QuicDerIntPutBaseline
set_option linter.unusedSimpArgs false


set_option maxHeartbeats 3000000

namespace Quic.DerIntPut.ARM64
open Arm64
open Quic.Baseline (Address)
open Quic.Put24.Contract (Load)

/-- A block lists the reached instruction indices. Each instruction's live
fetch, status and data-access prerequisites are checked in order. -/
def BlockReady (base : Address) : List Nat → State → Prop
  | [], _ => True
  | i :: rest, s =>
    i < 30 ∧ s.pc = site base i ∧ allowed s i ∧ HasImage base s.mem ∧
    s.status = .Running ∧ BlockReady base rest (scalar base s i)

def blockEnd (base : Address) : List Nat → State → State
  | [], s => s
  | i :: rest, s => blockEnd base rest (scalar base s i)

def blockTrace (base : Address) : List Nat → State → List Access
  | [], _ => []
  | i :: rest, s => observation base s i :: blockTrace base rest (scalar base s i)

theorem blockVerified {base is s} (pr : BlockReady base is s) :
    Executes base (blockTrace base is s) s (blockEnd base is s) := by
  induction is generalizing s with
  | nil => exact .stop s
  | cons i is ih =>
    obtain ⟨valid, pc, grant, img, live, tail⟩ := pr
    exact join (executesScalar base s i valid pc grant img live) (ih tail)

theorem blockFrame {base is s} (ready : BlockReady base is s) :
    Frame s (blockEnd base is s) := by
  induction is generalizing s with
  | nil => exact ⟨fun _ _ _ _ _ _ => rfl, rfl⟩
  | cons i is ih => exact (scalarFrame base s i ready.1).trans (ih ready.2.2.2.2.2)

theorem eq64 (a b : BitVec 64) :
    ConditionHolds .EQ (compare64 a b) = decide (a = b) := by
  apply Bool.eq_iff_iff.mpr
  simp [ConditionHolds, compare64, AddWithCarry64, ← BitVec.toNat_inj]
  have aMax := a.isLt
  have bMax := b.isLt
  omega

theorem cc32 (a b : BitVec 32) :
    ConditionHolds .CC (compare32 a b) = decide (a.toNat < b.toNat) := by
  have maxA := a.isLt
  have maxB := b.isLt
  let sum := 1#33 + ((~~~b).setWidth 33 + a.setWidth 33)
  have sumNat : sum.toNat = 2^32 - b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change (!sum.msb) = _
  rw [BitVec.msb_eq_decide, sumNat]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

@[local simp] theorem read_setPC (s : State) (a : Address) (r : Reg) :
    r64 (s.setPC a) r = r64 s r := rfl

@[local simp] theorem read_setFlags (s : State) (p : PState) (r : Reg) :
    r64 (s.setPState p) r = r64 s r := rfl

@[local simp] theorem read_setMem (s : State) (m : Memory) (r : Reg) :
    r64 (s.setMem m) r = r64 s r := rfl

private theorem zeroWidth (b : BitVec 8) :
    b.setWidth 32 = 0#32 ↔ b = 0#8 := by bv_omega

structure ScanState (base : Address) (initial now : State) (cursor : Address) (n : Nat) : Prop where
  pc : now.pc = site base 1
  sameMem : now.mem = initial.mem
  live : now.status = .Running
  source : r64 now .x0 = cursor
  count : r64 now .x3 = BitVec.ofNat 64 n
  destination : r64 now .x1 = dst initial
  length : r64 now .x2 = written initial
  link : r64 now .lr = r64 initial .lr
  frame : Frame initial now

structure HeaderState (base : Address) (initial now : State) (cursor : Address)
    (n : Nat) : Prop where
  pc : now.pc = site base 8
  sameMem : now.mem = initial.mem
  live : now.status = .Running
  source : r64 now .x0 = cursor
  count : r64 now .x3 = BitVec.ofNat 64 n
  byte : r64 now .x4 = (initial.mem.read8 cursor).zeroExtend 64
  destination : r64 now .x1 = dst initial
  length : r64 now .x2 = written initial
  link : r64 now .lr = r64 initial .lr
  frame : Frame initial now

private theorem scanRegisterEffects (base : Address) (s : State) (n : Nat)
    (hn : 1 < n) (hmax : n ≤ 32)
    (count : r64 s .x3 = BitVec.ofNat 64 n)
    (byte : s.mem.read8 (r64 s .x0) = 0#8) :
    let endState := blockEnd base [1, 2, 3, 4, 5, 6, 7] s
    endState.pc = site base 1 ∧ endState.status = s.status ∧ endState.mem = s.mem ∧
    r64 endState .x0 = r64 s .x0 + 1 ∧
    r64 endState .x3 = BitVec.ofNat 64 (n - 1) ∧
    r64 endState .x1 = r64 s .x1 ∧ r64 endState .x2 = r64 s .x2 ∧
    r64 endState .lr = r64 s .lr := by
  have h₁ : BitVec.ofNat 64 n ≠ 1#64 := by
    intro h
    have q := congrArg BitVec.toNat h
    simp [Nat.mod_eq_of_lt (by omega : n < 2^64)] at q
    omega
  have hnSub : BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega : n < 2^64),
      Nat.mod_eq_of_lt (by omega : n - 1 < 2^64)]
    omega
  simp [r64, State.readReg64, RegFile.read] at count byte

  simp [blockEnd, scalar, r64, r32, State.setPC, State.setPState, State.writeReg64,
    State.readReg64, State.readReg32, RegFile.read, RegFile.write, eq64, count, byte, h₁, hnSub]


theorem scanStart {os : OS} {l : Load os.profile} {s : State} (h : Loaded os l s) :
    ∃ t, Executes l.actualEntry [event l.actualEntry 0] s t ∧
      ScanState l.actualEntry s t (src s) 32 := by
  refine ⟨scalar l.actualEntry s 0, ?_, ?_⟩
  · exact executesScalar l.actualEntry s 0 (by decide)
      (by simpa [site, address] using h.pc) trivial h.image h.live
  · exact ⟨rfl, rfl, h.live, rfl, rfl, rfl, rfl, rfl, scalarFrame _ _ _ (by decide)⟩

def skipStepTrace (base cursor : Address) : List Access :=
  readAt base 4 cursor 1 :: sites base [8, 12, 16, 20, 24, 28]

theorem scanSkipStep {os : OS} {l : Load os.profile} {s t : State} (h : Loaded os l s)
    (i : Nat) (hi : i < 31)
    (zero : s.mem.read8 (address (src s) i) = 0#8)
    (st : ScanState l.actualEntry s t (address (src s) i) (32 - i)) :
    ∃ u, Executes l.actualEntry (skipStepTrace l.actualEntry (address (src s) i)) t u ∧
      ScanState l.actualEntry s u (address (src s) (i + 1)) (32 - (i+1)) := by
  let base := l.actualEntry
  let is := [1, 2, 3, 4, 5, 6, 7]
  have byte : t.mem.read8 (r64 t .x0) = 0#8 := by rw [st.sameMem, st.source, zero]
  have read : t.mem.canRead (r64 t .x0) 1 = true := by
    rw [st.sameMem, st.source]
    exact h.sourceReadable i (by omega)
  have img : HasImage base t.mem := by simpa only [st.sameMem] using h.image
  have n1 : BitVec.ofNat 64 (32-i) ≠ 1#64 := by
    intro e
    have q := congrArg BitVec.toNat e
    simp [Nat.mod_eq_of_lt (by omega : 32-i < 2^64)] at q
    omega
  have count := st.count
  have inPC := st.pc
  have live := st.live
  simp [r64, State.readReg64, RegFile.read] at count byte read
  have ready : BlockReady base is t := by
    simp [is, BlockReady, scalar, eq64, allowed, r64, r32, State.readReg64, State.readReg32,
      State.setPC, State.setPState, State.writeReg64, RegFile.read, RegFile.write,
      base, inPC, img, live, count, n1, read, byte]
  have events : blockTrace base is t = skipStepTrace base (address (src s) i) := by
    have cursor := st.source
    simp [r64, State.readReg64, RegFile.read] at cursor
    simp [is, blockTrace, scalar, observation, eq64, skipStepTrace, sites,
      r64, r32, State.readReg64, State.readReg32, State.setPC, State.setPState,
      State.writeReg64, RegFile.read, RegFile.write, count, n1, byte, cursor]
  obtain ⟨pc, live', mem, src', count', dst', length', link'⟩ :=
    scanRegisterEffects base t (32-i) (by omega) (by omega) st.count
      (by rw [st.sameMem, st.source, zero])
  refine ⟨blockEnd base is t, events ▸ blockVerified ready, ?_⟩
  exact ⟨pc, mem.trans st.sameMem, live'.trans live,
    src'.trans (st.source ▸ address_next (src s) i),
    count'.trans (congrArg (BitVec.ofNat 64) (by omega)),
    dst'.trans st.destination, length'.trans st.length, link'.trans st.link, st.frame.trans (blockFrame ready)⟩

theorem bitByte_zero_of_UInt8 (b : BitVec 8) (h : UInt8.ofBitVec b = 0) : b = 0#8 :=
  congrArg UInt8.toBitVec h

def skipTrace (p : Public) (n : Nat) : List Access :=
  (List.range n).flatMap (fun i => skipStepTrace p.entry (address p.src i))

theorem scanPrefix {os : OS} {l : Load os.profile} {s t : State} (h : Loaded os l s)
    (st : ScanState l.actualEntry s t (src s) 32)
    {n : Nat} (hn : n ≤ (key (os := os) l s).skip) :
    ∃ u, Executes l.actualEntry (skipTrace (key (os := os) l s) n) t u ∧
      ScanState l.actualEntry s u (address (src s) n) (32 - n) := by
  have hbound : (key (os := os) l s).skip < 32 := by
    have hspec := reference_split (length_slice s.mem.read8 (src s) 32)
    exact hspec.1
  induction n with
  | zero => exact ⟨t, .stop t, by simpa [address_zero] using st⟩
  | succ n ih =>
    obtain ⟨v, run, atScan⟩ := ih (by omega)
    have zero : s.mem.read8 (address (src s) n) = 0#8 := by
      apply bitByte_zero_of_UInt8
      have hlt : n < (slice s.mem.read8 (src s) 32).length := by rw [length_slice]; omega
      have bz := scan_zero (xs := slice s.mem.read8 (src s) 32) n (by
        change n < (key (os := os) l s).skip
        omega)
      simpa only [List.getElem?_eq_getElem hlt, Option.getD_some,
        slice_get s.mem.read8 (src s) 32 n (by omega)] using bz
    obtain ⟨u, oneRun, finish⟩ := scanSkipStep h n (by omega) zero atScan
    refine ⟨u, ?_, finish⟩
    rw [skipTrace, List.range_succ, List.flatMap_append]
    exact join run oneRun


def scanExitTrace (p : Public) : List Access :=
  readAt p.entry 4 (address p.src p.skip) 1 ::
    sites p.entry ([8, 12] ++ if p.skip = 31 then [] else [16])

theorem scanExit {os : OS} {l : Load os.profile} {s t : State} (h : Loaded os l s)
    (st : ScanState l.actualEntry s t (address (src s) (key (os := os) l s).skip)
      (32 - (key (os := os) l s).skip)) :
    ∃ u, Executes l.actualEntry (scanExitTrace (key (os := os) l s)) t u ∧
      HeaderState l.actualEntry s u (address (src s) (key (os := os) l s).skip)
        (32 - (key (os := os) l s).skip) := by
  let p := key (os := os) l s
  let b := l.actualEntry
  let cur := address (src s) p.skip
  let n := 32 - p.skip
  have hbound : p.skip < 32 := (reference_split (length_slice s.mem.read8 (src s) 32)).1
  have cursor : r64 t .x0 = cur := st.source
  have mem := st.sameMem
  have dest := st.destination
  have out := st.length
  have lr := st.link
  have pc : t.pc = site b 1 := st.pc
  have read : t.mem.canRead (r64 t .x0) 1 = true := by
    rw [st.sameMem, st.source]
    exact h.sourceReadable p.skip hbound
  have img : HasImage b t.mem := by rw [st.sameMem]; exact h.image
  have live := st.live
  by_cases last : p.skip = 31
  · let is := [1, 2, 3]
    have count : r64 t .x3 = 1#64 := by
      have one : n = 1 := by simp [n, last]
      have c : r64 t .x3 = BitVec.ofNat 64 n := st.count
      rw [c, one]
    simp [r64, State.readReg64, RegFile.read] at count read cursor dest out lr
    have ready : BlockReady b is t := by
      simp [is, BlockReady, scalar, eq64, allowed, r64, r32, State.readReg64, State.readReg32,
        State.setPC, State.setPState, State.writeReg64, RegFile.read, RegFile.write,
        pc, img, live, count, read]
    have ev : blockTrace b is t = scanExitTrace p := by
      simp [is, blockTrace, scalar, observation, eq64, scanExitTrace, last, sites,
        r64, r32, State.readReg64, State.readReg32, State.setPC, State.setPState,
        State.writeReg64, RegFile.read, RegFile.write, count, cursor, cur, b, show p.src = src s from rfl, show p.entry = b from rfl]
    refine ⟨blockEnd b is t, ev ▸ blockVerified ready, ?_⟩
    constructor <;> first
    | exact st.frame.trans (blockFrame ready)
    | simp [is, blockEnd, scalar, r64, r32, State.readReg64, State.readReg32,
        State.setPC, State.setPState, State.writeReg64, RegFile.read, RegFile.write,
        eq64, count, cursor, cur, mem, dest, out, lr, live, last, b, p]
  · let is := [1, 2, 3, 4]
    have count : r64 t .x3 = BitVec.ofNat 64 n := st.count
    have notOne : BitVec.ofNat 64 n ≠ 1#64 := by
      have hn : n < 2^64 := by dsimp [n]; omega
      intro e
      have q := congrArg BitVec.toNat e
      simp [Nat.mod_eq_of_lt hn] at q
      dsimp [n] at q
      omega
    have notZero : t.mem.read8 (r64 t .x0) ≠ 0#8 := by
      intro he
      rw [mem, cursor] at he
      have sz := length_slice s.mem.read8 (src s) 32
      have seek : p.skip + 1 < (slice s.mem.read8 (src s) 32).length := by omega
      apply scan_stop seek
      change (slice s.mem.read8 (src s) 32)[p.skip]?.getD 0 = 0
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some, slice_get _ _ _ _ hbound]
      change UInt8.ofBitVec (s.mem.read8 cur) = 0
      rw [he]
      rfl
    have fixedNonzero : s.mem.read8 (address (src s) (key (os := os) l s).skip) ≠ 0#8 := by
      rw [← show cur = address (src s) p.skip from rfl, ← cursor, ← mem]
      exact notZero
    simp [r64, State.readReg64, RegFile.read] at count read cursor dest out lr notZero
    have ready : BlockReady b is t := by
      simp [is, BlockReady, scalar, eq64, allowed, r64, r32, State.readReg64, State.readReg32,
        State.setPC, State.setPState, State.writeReg64, RegFile.read, RegFile.write,
        pc, img, live, count, notOne, read]
    have ev : blockTrace b is t = scanExitTrace p := by
      simp [is, blockTrace, scalar, observation, eq64, scanExitTrace, last, sites,
        r64, r32, State.readReg64, State.readReg32, State.setPC, State.setPState,
        State.writeReg64, RegFile.read, RegFile.write, count, notOne, cursor, cur, show p.src = src s from rfl, show p.entry = b from rfl]
    refine ⟨blockEnd b is t, ev ▸ blockVerified ready, ?_⟩
    constructor <;> first
    | exact st.frame.trans (blockFrame ready)
    | simp [is, blockEnd, scalar, r64, r32, State.readReg64, State.readReg32,
        State.setPC, State.setPState, State.writeReg64, RegFile.read, RegFile.write,
        eq64, count, notOne, cursor, cur, mem, dest, out, lr, live, zeroWidth, fixedNonzero, b, show p.skip = (key (os := os) l s).skip from rfl] <;> rfl

end Quic.DerIntPut.ARM64
