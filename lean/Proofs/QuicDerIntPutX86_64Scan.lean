import Proofs.QuicDerIntPutX86_64Blocks

set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false

namespace Quic.DerIntPut.X86_64
open X86
open Quic.Baseline (Address)
open Quic.Put24.Contract (Load)

structure ScanState (base : Address) (initial now : Cpu) (cursor : Address) (n : Nat) : Prop where
  pc : now.rip = address base 5
  mem : now.mem = initial.mem
  live : now.ms = none
  source : now.regs.rdi = cursor
  count : now.regs.rcx = BitVec.ofNat 64 n
  destination : now.regs.rsi = initial.regs.rsi
  length : now.regs.rdx = initial.regs.rdx
  stack : now.regs.rsp = initial.regs.rsp
  frame : Frame initial now

def skipStepTrace (base cursor : Address) : List Access :=
  readAt base 5 cursor 1 :: sites base [8, 11, 13, 15, 17, 21, 24]

theorem scanStart {os : OS} {l : Load os.profile} {g : Guest} (h : Loaded os l g) :
    ∃ t, Executes l.actualEntry [event l.actualEntry 0] g.cpu t ∧
      ScanState l.actualEntry g.cpu t g.cpu.regs.rdi 32 := by
  have ret : canonical (g.cpu.mem.readSize .q g.cpu.regs.rsp) = true := h.returnWord ▸ h.canonical
  have pc : g.cpu.rip = address l.actualEntry 0 := by simpa [address] using h.pc
  refine ⟨scalar l.actualEntry g.cpu 0, ?_, ?_⟩
  · have verified := blockVerified (is := [0]) (s := g.cpu) (codeCanonical h)
      ⟨pc, h.live, h.image, ret, trivial⟩
    simpa [blockTrace, observe, inst, encodings, event, h.pc, address] using verified
  · exact ⟨rfl, rfl, h.live, rfl, rfl, rfl, rfl, rfl, scalarFrame _ _ 0⟩

theorem dword_small (n : Nat) (h : n < 2^32) : dword (BitVec.ofNat 64 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  have h' : n < 2^64 := by omega
  simp [dword, BitVec.toNat_and, Nat.mod_eq_of_lt h',
    Nat.and_two_pow_sub_one_eq_mod (n := 32), Nat.mod_eq_of_lt h]

theorem sub_one (n : Nat) (hn : 0 < n) (h : n ≤ 32) :
    BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n-1) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega : n < 2^64),
    Nat.mod_eq_of_lt (by omega : n-1 < 2^64)]
  omega

theorem countFlags (n : Nat) (hn : 0 < n) (hb : n ≤ 32) (flags : Flags) :
    (Flags.sub .d (dword (BitVec.ofNat 64 n)) 1#64 flags).zf = decide (n = 1) := by
  have small := dword_small (n-1) (by omega)
  have eq := sub_one n hn hb
  rw [dword_small n (by omega)]
  simp only [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, Value.trunc, Size.mask]
  change decide (dword (dword (BitVec.ofNat 64 n - 1#64)) = 0#64) = _
  rw [eq, small, small]
  simp only [← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.mod_eq_of_lt (by omega : n-1 < 2^64)]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  change n - 1 = 0 ↔ n = 1
  omega

theorem scanSkipStep {os : OS} {l : Load os.profile} {g : Guest} {t : Cpu} (h : Loaded os l g)
    (i : Nat) (hi : i < 31)
    (zero : g.cpu.mem.read (address g.cpu.regs.rdi i) = 0#8)
    (st : ScanState l.actualEntry g.cpu t (address g.cpu.regs.rdi i) (32-i)) :
    ∃ u, Executes l.actualEntry (skipStepTrace l.actualEntry (address g.cpu.regs.rdi i)) t u ∧
      ScanState l.actualEntry g.cpu u (address g.cpu.regs.rdi (i+1)) (32-(i+1)) := by
  let is : List Index := [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩]
  let base := l.actualEntry
  have ret : canonical (t.mem.readSize .q t.regs.rsp) = true := by
    rw [st.mem, st.stack, h.returnWord]; exact h.canonical
  have img : HasImage base t.mem := by rw [st.mem]; exact h.image
  have byte : byteWord t 0 = 0 := by simp [byteWord, st.mem, st.source, address_zero, zero]
  have count := st.count
  have notLast : 32-i ≠ 1 := by omega
  have flag := countFlags (32-i) (by omega) (by omega) t.flags
  have ready : BlockReady base is t := by
    simp [is, BlockReady, offset, offsets, scalar, branch, atPC, Cc.eval, write, Regs.set, Regs.get,
      cmp, logical, Cpu.undefBit, Flags.logic, Flags.fromResult, Value.isZero, arithmetic,
      st.pc, st.live, img, h.image, base, ret, h.returnWord, h.canonical, byte, count, flag, st.mem, st.stack, notLast, dword_small 0 (by decide), Value.trunc, Size.mask]
  have trace : blockTrace base is t = skipStepTrace base (address g.cpu.regs.rdi i) := by
    simp [is, blockTrace, scalar, observe, inst, encodings, branch, atPC, Cc.eval, write, Regs.set,
      Regs.get, cmp, logical, Cpu.undefBit, Flags.logic, Flags.fromResult, Value.isZero, arithmetic,
      st.pc, st.live, byte, count, flag, st.source, notLast, skipStepTrace, sites, event, readAt,
      Ea.addr, Ea.offset, Scale.toVal, address, base, dword_small 0 (by decide), Value.trunc, Size.mask]
  refine ⟨blockEnd base is t, trace ▸ blockVerified (codeCanonical h) ready, ?_⟩
  constructor <;> first
  | exact st.frame.trans (blockFrame (is := is))
  | simp [is, blockEnd, scalar, branch, atPC, Cc.eval, write, Regs.set, Regs.get, reg, cmp, logical,
      Cpu.undefBit, Flags.logic, Flags.fromResult, Value.isZero, arithmetic, st.source, st.mem, st.live, byte, count,
      flag, st.destination, st.length, st.stack, dword_small _ (by omega : 32-i < 2^32),
      sub_one (32-i) (by omega) (by omega), dword_small _ (by omega : 32-i-1 < 2^32),
      notLast, address_next] <;> first | rfl | congr 1 <;> omega

theorem bitByte_zero_of_UInt8 (b : BitVec 8) (h : UInt8.ofBitVec b = 0) : b = 0#8 :=
  congrArg UInt8.toBitVec h

def skipTrace (p : Public) (n : Nat) : List Access :=
  (List.range n).flatMap (fun i => skipStepTrace p.entry (address p.src i))

theorem scanPrefix {os : OS} {l : Load os.profile} {g : Guest} {t : Cpu} (h : Loaded os l g)
    (st : ScanState l.actualEntry g.cpu t g.cpu.regs.rdi 32)
    {n : Nat} (hn : n ≤ (key (os := os) l g.cpu).skip) :
    ∃ u, Executes l.actualEntry (skipTrace (key (os := os) l g.cpu) n) t u ∧
      ScanState l.actualEntry g.cpu u (address g.cpu.regs.rdi n) (32 - n) := by
  have hbound : (key (os := os) l g.cpu).skip < 32 := by
    have hspec := reference_split (length_slice g.cpu.mem.read g.cpu.regs.rdi 32)
    exact hspec.1
  induction n with
  | zero => exact ⟨t, .stop t, by simpa [address_zero] using st⟩
  | succ n ih =>
    obtain ⟨v, run, atScan⟩ := ih (by omega)
    have zero : g.cpu.mem.read (address g.cpu.regs.rdi n) = 0#8 := by
      apply bitByte_zero_of_UInt8
      have hlt : n < (slice g.cpu.mem.read g.cpu.regs.rdi 32).length := by rw [length_slice]; omega
      have bz := scan_zero (xs := slice g.cpu.mem.read g.cpu.regs.rdi 32) n (by
        change n < (key (os := os) l g.cpu).skip
        omega)
      simpa only [List.getElem?_eq_getElem hlt, Option.getD_some,
        slice_get g.cpu.mem.read g.cpu.regs.rdi 32 n (by omega)] using bz
    obtain ⟨u, oneRun, finish⟩ := scanSkipStep h n (by omega) zero atScan
    refine ⟨u, ?_, finish⟩
    rw [skipTrace, List.range_succ, List.flatMap_append]
    exact executesJoin run oneRun



structure HeaderState (base : Address) (initial now : Cpu) (cursor : Address) (n : Nat) : Prop where
  pc : now.rip = address base 26
  mem : now.mem = initial.mem
  live : now.ms = none
  source : now.regs.rdi = cursor
  count : now.regs.rcx = BitVec.ofNat 64 n
  byte : now.regs.rax = (initial.mem.read cursor).setWidth 64
  destination : now.regs.rsi = initial.regs.rsi
  length : now.regs.rdx = initial.regs.rdx
  stack : now.regs.rsp = initial.regs.rsp
  frame : Frame initial now

def scanExitTrace (p : Public) : List Access :=
  readAt p.entry 5 (address p.src p.skip) 1 ::
    sites p.entry ([8, 11] ++ if p.skip = 31 then [] else [13, 15])

theorem byteMask (x : BitVec 8) (n : Nat) (hn : 8 ≤ n) (h64 : n ≤ 64) :
    x.setWidth 64 &&& BitVec.ofNat 64 (2^n-1) = x.setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  have small : x.toNat < 2^n := by
    have hb := x.isLt
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hn
    omega
  have mask : 2^n - 1 < 2^64 := by
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) h64
    omega
  simp [BitVec.toNat_and, Nat.mod_eq_of_lt mask, Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := x.isLt; omega : x.toNat < 2^64),
    Nat.mod_eq_of_lt small]

private theorem testedByte (x : BitVec 8) :
    Value.isZero .d (dword (x.setWidth 64)) = decide (x = 0#8) := by
  have mask : x.setWidth 64 &&& 4294967295#64 = x.setWidth 64 :=
    byteMask x 32 (by decide) (by decide)
  simp only [Value.isZero, Value.trunc, Size.mask, dword, mask]
  change ((x.setWidth 64 &&& 4294967295#64) == 0#64) = decide (x = 0#8)
  rw [mask]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.zero_mod]
  have hb := x.isLt
  rw [Nat.mod_eq_of_lt (by omega)]

theorem scanExit {os : OS} {l : Load os.profile} {g : Guest} {t : Cpu} (h : Loaded os l g)
    (st : ScanState l.actualEntry g.cpu t (address g.cpu.regs.rdi (key (os := os) l g.cpu).skip)
      (32 - (key (os := os) l g.cpu).skip)) :
    ∃ u, Executes l.actualEntry (scanExitTrace (key (os := os) l g.cpu)) t u ∧
      HeaderState l.actualEntry g.cpu u (address g.cpu.regs.rdi (key (os := os) l g.cpu).skip)
        (32 - (key (os := os) l g.cpu).skip) := by
  let p := key (os := os) l g.cpu
  let b := l.actualEntry
  let cur := address g.cpu.regs.rdi p.skip
  let n := 32-p.skip
  have curEq : p.src = g.cpu.regs.rdi := rfl
  have entryEq : p.entry = b := rfl
  have hbound : p.skip < 32 := (reference_split (length_slice g.cpu.mem.read g.cpu.regs.rdi 32)).1
  have img : HasImage b t.mem := by rw [st.mem]; exact h.image
  have ret : canonical (t.mem.readSize .q t.regs.rsp) = true := by
    rw [st.mem, st.stack, h.returnWord]; exact h.canonical
  have inPC : t.rip = address b 5 := st.pc
  have count : t.regs.rcx = BitVec.ofNat 64 n := st.count
  have source : t.regs.rdi = cur := st.source
  have byte : byteWord t 0 = (g.cpu.mem.read cur).setWidth 64 := by
    simp [byteWord, st.mem, source, address_zero]
  have flag := countFlags n (by dsimp [n]; omega) (by dsimp [n]; omega) t.flags
  by_cases last : p.skip = 31
  · let is : List Index := [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]
    have one : n = 1 := by simp [n, last]
    have ready : BlockReady b is t := by
      simp [is, BlockReady, offset, offsets, scalar, branch, atPC, Cc.eval, write,
        Regs.set, cmp, inPC, st.live, img, ret]
    have trace : blockTrace b is t = scanExitTrace p := by
      simp [is, blockTrace, scalar, observe, inst, encodings, atPC, write, cmp,
        inPC, source, cur, scanExitTrace, last, sites, event, readAt, Ea.addr, Ea.offset,
        curEq, entryEq, Regs.get, Regs.set]
    refine ⟨blockEnd b is t, trace ▸ blockVerified (codeCanonical h) ready, ?_⟩
    constructor <;> first
    | exact st.frame.trans (blockFrame (is := is))
    | exact count
    | simp [is, blockEnd, scalar, branch, atPC, Cc.eval, write, cmp, Regs.set, st.mem,
        st.stack, st.destination, st.length, st.live, count, source, byte, flag, one] <;> rfl
  · let is : List Index := [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
       ⟨4, by decide⟩, ⟨5, by decide⟩]
    have many : n ≠ 1 := by dsimp [n]; omega
    have nonzero : g.cpu.mem.read cur ≠ 0#8 := by
      intro hz
      have size := length_slice g.cpu.mem.read g.cpu.regs.rdi 32
      have bound : p.skip < (slice g.cpu.mem.read g.cpu.regs.rdi 32).length := by omega
      apply scan_stop (xs := slice g.cpu.mem.read g.cpu.regs.rdi 32) (by
        change p.skip + 1 < (slice g.cpu.mem.read g.cpu.regs.rdi 32).length; omega)
      change (slice g.cpu.mem.read g.cpu.regs.rdi 32)[p.skip]?.getD 0 = 0
      rw [List.getElem?_eq_getElem bound, Option.getD_some, slice_get _ _ _ _ hbound]
      change UInt8.ofBitVec (g.cpu.mem.read cur) = 0
      rw [hz]
      rfl
    have ready : BlockReady b is t := by
      simp [is, BlockReady, offset, offsets, scalar, branch, atPC, Cc.eval, write,
        Regs.set, cmp, inPC, st.live, img, ret, count, flag, many, logical, Cpu.undefBit]
    have trace : blockTrace b is t = scanExitTrace p := by
      simp [is, blockTrace, scalar, observe, inst, encodings, atPC, branch, Cc.eval, write,
        cmp, inPC, source, cur, scanExitTrace, last, sites, event, readAt, Ea.addr, Ea.offset,
        curEq, entryEq, Regs.get, Regs.set, count, flag, many]
    refine ⟨blockEnd b is t, trace ▸ blockVerified (codeCanonical h) ready, ?_⟩
    constructor <;> first
    | exact st.frame.trans (blockFrame (is := is))
    | exact count
    | simp [is, blockEnd, scalar, branch, atPC, Cc.eval, write, cmp, Regs.set, st.mem,
        st.stack, st.destination, st.length, st.live, count, source, byte, flag, many,
        logical, Cpu.undefBit, Flags.logic, Flags.fromResult, testedByte, nonzero] <;> rfl

end Quic.DerIntPut.X86_64
