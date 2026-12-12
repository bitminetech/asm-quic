import Proofs.QuicDerIntPutARM64Memory
import Proofs.QuicDerIntPutARM64Scan

set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

namespace Quic.DerIntPut.ARM64
open Arm64
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Load)

def contentSize (p : Public) : Nat := 32 - p.skip + (if p.pad then 1 else 0)

def headerTrace (p : Public) : List Access :=
  let b := p.entry
  let wr := fun off i => writeAt b off (address p.dst i) 1
  sites b [32] ++ [wr 36 0] ++ sites b [40, 44, 48] ++
    (if p.pad then [wr 52 2, event b 56, wr 60 1, event b 64, event b 68]
      else [wr 72 1, event b 76]) ++
    [event b 80, writeAt b 84 p.written 8]

def headerMem (p : Public) (m : Memory) : Memory :=
  let tag := m.write8 p.dst 2
  let pad := if p.pad then tag.write8 (address p.dst 2) 0 else tag
  let length := pad.write8 (address p.dst 1) (BitVec.ofNat 8 (contentSize p))
  length.write64 p.written (BitVec.ofNat 64 (contentSize p + 2))

structure CopyState (p : Public) (initial now : State) (i : Nat) : Prop where
  pc : now.pc = site p.entry (if i = 32 - p.skip then 28 else 22)
  live : now.status = .Running
  source : r64 now .x0 = address p.src (p.skip + i)
  destination : r64 now .x1 = address p.dst (p.prefixSize + i)
  count : r64 now .x3 = BitVec.ofNat 64 (32 - p.skip - i)
  link : r64 now .lr = r64 initial .lr
  frame : Frame initial now

theorem signOfKept (m : Address → BitVec 8) (src : Address) :
    let xs := slice m src 32
    padded xs = decide (128 ≤ (m (address src (skipped xs))).toNat) := by
  dsimp only
  unfold padded
  have hbound : skipped (slice m src 32) < 32 := (reference_split (length_slice m src 32)).1
  rw [slice_take_drop _ _ _ _ (by omega)]
  have hsize : 32 - skipped (slice m src 32) =
      (31 - skipped (slice m src 32)) + 1 := by omega
  rw [hsize, slice]
  rfl

theorem byteStoreAccess (m t : Memory) (a : Address) (w : Nat)
    (h : ∀ p, t.perm p = m.perm p) :
    t.canWrite a w = m.canWrite a w := by
  unfold Memory.canWrite
  induction w generalizing a with
  | zero => rfl
  | succ w ih => simp [Memory.allPerm, h, ih]

theorem byteLoadAccess (m t : Memory) (a : Address) (h : t.cells a = m.cells a) :
    t.canRead a 1 = m.canRead a 1 := by
  simp [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree, Memory.perm,
    Memory.isLazyFree, h]

theorem headerFrame {profile} (p : Public) (h : EntryGeometry profile p) (m : Memory) :
    ByteFrame (fun a => (region p.dst p.prefixSize).Contains a ∨
      (region p.written 8).Contains a) m (headerMem p m) := by
  have hd (i : Nat) (hi : i < p.prefixSize) :
      (region p.dst p.prefixSize).Contains (address p.dst i) := by
    have hm : p.prefixSize ≤ 35 := by unfold Public.prefixSize; split <;> decide
    have hg : (region p.dst p.prefixSize).Valid := by
      have hh := h.destinationValid
      change p.dst.toNat + 35 ≤ 2^64 at hh
      change p.dst.toNat + p.prefixSize ≤ 2^64
      omega
    exact contains_address hg hi
  have ht0 : p.prefixSize > 0 := by unfold Public.prefixSize; split <;> decide
  have ht1 : p.prefixSize > 1 := by unfold Public.prefixSize; split <;> decide
  unfold headerMem
  refine ByteFrame.trans ?_ (ByteFrame.word fun i hi => Or.inr (contains_address h.writtenValid hi))
  refine ByteFrame.trans ?_ (ByteFrame.byte (Or.inl (hd 1 ht1)))
  have tag := ByteFrame.byte (m := m) (v := 2#8) (allowed := fun a =>
    (region p.dst p.prefixSize).Contains a ∨ (region p.written 8).Contains a) (Or.inl (hd 0 ht0) :
    (region p.dst p.prefixSize).Contains (address p.dst 0) ∨ (region p.written 8).Contains (address p.dst 0))
  rw [address_zero] at tag
  by_cases pad : p.pad = true
  · simp only [pad, if_true]
    exact tag.trans (ByteFrame.byte (Or.inl (hd 2 (by simp [Public.prefixSize, pad]))))
  · simpa only [pad, if_false] using tag


private theorem updateImage {os : OS} {l : Load os.profile} {s : State}
    (h : Loaded os l s) (m : Memory)
    (frame : ByteFrame (Outputs (key (os := os) l s)) s.mem m) :
    HasImage l.actualEntry m :=
  ByteFrame.image (t := s.setMem m) h frame

theorem headerRoutine {os : OS} {l : Load os.profile} {s t : State}
    (h : Loaded os l s) (st : HeaderState l.actualEntry s t
      (address (src s) (key (os := os) l s).skip) (32 - (key (os := os) l s).skip)) :
    ∃ u, Executes l.actualEntry (headerTrace (key (os := os) l s)) t u ∧
      CopyState (key (os := os) l s) s u 0 ∧ u.mem = headerMem (key (os := os) l s) s.mem := by
  let p := key (os := os) l s
  let b := l.actualEntry
  let n := 32 - p.skip
  let v := s.mem.read8 (address (src s) p.skip)
  have pos : n > 0 := by
    have hk := (reference_split (length_slice s.mem.read8 (src s) 32)).1
    change p.skip < 32 at hk
    dsimp [n]
    omega
  have count : r64 t .x3 = BitVec.ofNat 64 n := st.count
  have d := st.destination
  have w := st.length
  have srcNow := st.source
  have byte : r64 t .x4 = v.setWidth 64 := st.byte
  have lr := st.link
  have memory := st.sameMem
  have pc : t.pc = site b 8 := st.pc
  have live := st.live
  have eqDst : p.dst = dst s := rfl
  have eqWr : p.written = written s := rfl
  have eqEntry : p.entry = b := rfl
  have out0 : Outputs p (dst s) := Or.inl (by
    have q := contains_address h.geometry.destinationValid (show 0 < 35 by decide)
    simpa [address_zero] using q)
  have outByte (i : Nat) (hi : i < 35) : Outputs p (address (dst s) i) :=
    Or.inl (contains_address h.geometry.destinationValid hi)
  have write0 : s.mem.canWrite (dst s) 1 = true := by
    simpa [address_zero] using h.destinationWritable 0 (by decide)
  have writeAt (m : Memory) (fr : ByteFrame (Outputs p) s.mem m) (i : Nat) (hi : i < 35) :
      m.canWrite (address (dst s) i) 1 = true :=
    (byteStoreAccess s.mem m _ _ fr.1).trans (h.destinationWritable i hi)
  have writeWord (m : Memory) (fr : ByteFrame (Outputs p) s.mem m) :
      m.canWrite (written s) 8 = true :=
    (byteStoreAccess s.mem m _ _ fr.1).trans h.writtenWritable
  have image := h.image
  have pBit : p.pad = decide (128 ≤ v.toNat) := signOfKept _ _
  have small32 (k : Nat) (hk : k < 256) :
      ((BitVec.ofNat 64 k).setWidth 8) = BitVec.ofNat 8 k := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : k < 2^64)]
  have smallSign : (v.setWidth 32).toNat = v.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := v.isLt; omega)]
  simp [r64, State.readReg64, RegFile.read] at count d w srcNow byte lr
  by_cases sign : 128 ≤ v.toNat
  · let is := [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21]
    have pad : p.pad = true := by simp [pBit, sign]
    have notLess : ¬ v.toNat < 128 := by omega
    let a := (dst s) + 2#64
    let c := (dst s) + 1#64
    let m0 := s.mem.write8 (dst s) 2
    let m1 := m0.write8 a 0
    let m2 := m1.write8 c (BitVec.ofNat 8 (n+1))
    have f0 : ByteFrame (Outputs p) s.mem m0 := ByteFrame.byte out0
    have f1 : ByteFrame (Outputs p) s.mem m1 :=
      f0.trans (ByteFrame.byte (outByte 2 (by decide)))
    have f2 : ByteFrame (Outputs p) s.mem m2 :=
      f1.trans (ByteFrame.byte (outByte 1 (by decide)))
    have i0 := updateImage h m0 f0
    have i1 := updateImage h m1 f1
    have i2 := updateImage h m2 f2
    have wa : m0.canWrite a 1 = true := writeAt m0 f0 2 (by decide)
    have wc : m1.canWrite c 1 = true := writeAt m1 f1 1 (by decide)
    have ww := writeWord m2 f2
    have countByte : (BitVec.ofNat 64 n + 1#64).setWidth 8 = BitVec.ofNat 8 (n+1) := by
      rw [← show BitVec.ofNat 64 (n+1) = BitVec.ofNat 64 n + 1#64 by rw [BitVec.ofNat_add]]
      exact small32 _ (by dsimp [n]; omega)
    have ready : BlockReady b is t := by
      simp only [m0, m1, m2, a, c] at i0 i1 i2 wa wc ww
      simp [is, BlockReady, scalar, allowed, r64, r32, use, address, State.readReg64, State.readReg32,
        State.setPC, State.setPState, State.setMem, State.writeReg64, RegFile.read, RegFile.write,
        pc, image, b, live, count, d, w, byte, memory, cc32, smallSign, notLess,
        countByte, write0, wa, wc, ww, i0, i1, i2, m0, m1, m2, a, c]
      all_goals repeat first | assumption | constructor

    have tr : blockTrace b is t = headerTrace p := by
      simp [is, blockTrace, scalar, observation, headerTrace, sites, eqEntry, eqDst, eqWr,
        r64, r32, use, address, State.readReg64, State.readReg32, State.setPC, State.setPState,
        State.setMem, State.writeReg64, RegFile.read, RegFile.write, count, d, w, byte,
        cc32, smallSign, notLess, pad]
    refine ⟨blockEnd b is t, tr ▸ blockVerified ready, ?_, ?_⟩
    · change CopyState p s (blockEnd b is t) 0
      constructor <;> first
      | exact st.frame.trans (blockFrame ready)
      | simp [is, blockEnd, scalar, r64, r32, use, State.readReg64, State.readReg32,
        State.setPC, State.setPState, State.setMem, State.writeReg64, RegFile.read, RegFile.write,
        show ¬ 0 = 32 - p.skip by omega, count, d, w, byte, lr, srcNow, live, cc32, smallSign, notLess,
        eqEntry, eqDst, Public.prefixSize, pad, address] <;> rfl
    · change (blockEnd b is t).mem = headerMem p s.mem
      simp [is, blockEnd, scalar, r64, r32, use, State.readReg64, State.readReg32,
        State.setPC, State.setPState, State.setMem, State.writeReg64, RegFile.read, RegFile.write,
        count, d, w, byte, memory, cc32, smallSign, notLess, eqDst, eqWr, pad, headerMem,
        contentSize, countByte, BitVec.ofNat_add, address, n]
  · let is := [8, 9, 10, 11, 12, 18, 19, 20, 21]
    have pad : p.pad = false := by simp [pBit, sign]
    have less : v.toNat < 128 := by omega
    let c := dst s + 1#64
    let m0 := s.mem.write8 (dst s) 2
    let m2 := m0.write8 c (BitVec.ofNat 8 n)
    have f0 : ByteFrame (Outputs p) s.mem m0 := ByteFrame.byte out0
    have f2 : ByteFrame (Outputs p) s.mem m2 :=
      f0.trans (ByteFrame.byte (outByte 1 (by decide)))
    have i0 := updateImage h m0 f0
    have i2 := updateImage h m2 f2
    have wc : m0.canWrite c 1 = true := writeAt m0 f0 1 (by decide)
    have ww := writeWord m2 f2
    have countByte : (BitVec.ofNat 64 n).setWidth 8 = BitVec.ofNat 8 n :=
      small32 _ (by dsimp [n]; omega)
    have ready : BlockReady b is t := by
      simp only [m0, m2, c] at i0 i2 wc ww
      simp [is, BlockReady, scalar, allowed, r64, r32, use, address, State.readReg64, State.readReg32,
        State.setPC, State.setPState, State.setMem, State.writeReg64, RegFile.read, RegFile.write,
        pc, image, b, live, count, d, w, byte, memory, cc32, smallSign, less,
        countByte, write0, wc, ww, i0, i2, m0, m2, c]
      all_goals repeat first | assumption | constructor

    have tr : blockTrace b is t = headerTrace p := by
      simp [is, blockTrace, scalar, observation, headerTrace, sites, eqEntry, eqDst, eqWr,
        r64, r32, use, address, State.readReg64, State.readReg32, State.setPC, State.setPState,
        State.setMem, State.writeReg64, RegFile.read, RegFile.write, count, d, w, byte,
        cc32, smallSign, less, pad]
    refine ⟨blockEnd b is t, tr ▸ blockVerified ready, ?_, ?_⟩
    · change CopyState p s (blockEnd b is t) 0
      constructor <;> first
      | exact st.frame.trans (blockFrame ready)
      | simp [is, blockEnd, scalar, r64, r32, use, State.readReg64, State.readReg32,
        State.setPC, State.setPState, State.setMem, State.writeReg64, RegFile.read, RegFile.write,
        show ¬ 0 = 32 - p.skip by omega, count, d, w, byte, lr, srcNow, live, cc32, smallSign, less,
        eqEntry, eqDst, Public.prefixSize, pad, address] <;> rfl
    · change (blockEnd b is t).mem = headerMem p s.mem
      simp [is, blockEnd, scalar, r64, r32, use, State.readReg64, State.readReg32,
        State.setPC, State.setPState, State.setMem, State.writeReg64, RegFile.read, RegFile.write,
        count, d, w, byte, memory, cc32, smallSign, less, eqDst, eqWr, pad, headerMem,
        contentSize, countByte, BitVec.ofNat_add, address, n]

end Quic.DerIntPut.ARM64
