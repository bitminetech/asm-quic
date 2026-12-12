import Proofs.QuicDerIntPutX86_64Memory

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace Quic.DerIntPut.X86_64
open X86
open Quic.Baseline (Address)
open Quic.Put24.Contract (Load)

def contentSize (p : Public) : Nat := 32 - p.skip + (if p.pad then 1 else 0)

def headerTrace (p : Public) : List Access :=
  let b := p.entry
  let wr := fun off i => writeAt b off (address p.dst i) 1
  sites b [26] ++ [wr 32 0] ++ sites b [35, 38, 41, 45, 50] ++
    (if p.pad then wr 52 2 :: sites b [55, 59] else []) ++
    [wr 63 1, event b 67, writeAt b 71 p.written 8]

def tagMem (p : Public) (m : Mem) : Mem := m.writeSize .b p.dst 2

def padMem (p : Public) (m : Mem) : Mem :=
  if p.pad then (tagMem p m).writeSize .b (address p.dst 2) 0 else tagMem p m

def lengthMem (p : Public) (m : Mem) : Mem :=
  (padMem p m).writeSize .b (address p.dst 1) (BitVec.ofNat 64 (contentSize p))

def headerMem (p : Public) (m : Mem) : Mem :=
  (lengthMem p m).writeSize .q p.written (BitVec.ofNat 64 (contentSize p + 2))

structure CopyState (p : Public) (initial now : Cpu) (i : Nat) : Prop where
  pc : now.rip = address p.entry (if i = 32 - p.skip then 92 else 74)
  live : now.ms = none
  source : now.regs.rdi = address p.src (p.skip + i)
  destination : now.regs.rsi = address p.dst (p.prefixSize + i)
  count : now.regs.rcx = BitVec.ofNat 64 (32 - p.skip - i)
  stack : now.regs.rsp = initial.regs.rsp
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


private theorem signFlag (b : BitVec 8) (f : Flags) :
    (Flags.sub .d (dword (b.setWidth 64)) 128#64 f).cf = (!decide (128 ≤ b.toNat)) := by
  have small : dword (b.setWidth 64) = b.setWidth 64 := byteMask b 32 (by decide) (by decide)
  rw [small]
  simp [Flags.sub, Flags.subCF, Flags.fromResult, Value.uval, Value.trunc, Size.mask,
    show b.setWidth 64 &&& 4294967295#64 = b.setWidth 64 from byteMask b 32 (by decide) (by decide)]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

theorem headerRoutine {os : OS} {l : Load os.profile} {g : Guest} {t : Cpu}
    (h : Loaded os l g) (st : HeaderState l.actualEntry g.cpu t
      (address g.cpu.regs.rdi (key (os := os) l g.cpu).skip) (32 - (key (os := os) l g.cpu).skip)) :
    ∃ u, Executes l.actualEntry (headerTrace (key (os := os) l g.cpu)) t u ∧
      CopyState (key (os := os) l g.cpu) g.cpu u 0 ∧
      u.mem = headerMem (key (os := os) l g.cpu) g.cpu.mem := by
  let p := key (os := os) l g.cpu
  let b := l.actualEntry
  let n := 32 - p.skip
  let m := g.cpu.mem
  have srcEq : p.src = g.cpu.regs.rdi := rfl
  have dstEq : p.dst = g.cpu.regs.rsi := rfl
  have writeEq : p.written = g.cpu.regs.rdx := rfl
  have entryEq : p.entry = b := rfl
  have hbound : p.skip < 32 := (reference_split (length_slice g.cpu.mem.read g.cpu.regs.rdi 32)).1
  have nonempty : n ≠ 0 := by dsimp [n]; omega
  have sign : p.pad = decide (128 ≤ (m.read (address p.src p.skip)).toNat) := signOfKept _ _
  have frametag : ByteFrame (Outputs p) m (tagMem p m) := by
    apply ByteFrame.byte
    exact Or.inl (by simpa [address_zero] using contains_address h.geometry.destinationValid (i := 0) (by decide))
  have framepad : ByteFrame (Outputs p) m (padMem p m) := by
    unfold padMem
    split
    · exact frametag.trans (ByteFrame.byte (Or.inl (contains_address h.geometry.destinationValid (by decide))))
    · exact frametag
  have framelen : ByteFrame (Outputs p) m (lengthMem p m) :=
    framepad.trans (ByteFrame.byte (Or.inl (contains_address h.geometry.destinationValid (by decide))))
  have frameout : ByteFrame (Outputs p) m (headerMem p m) :=
    framelen.trans (ByteFrame.word fun _ hi => Or.inr (contains_address h.geometry.writtenValid hi))
  have startFrame : ByteFrame (Outputs p) m t.mem := by rw [st.mem]; exact ByteFrame.refl m
  have imageStart := startFrame.image h
  have imageTag : HasImage b (tagMem p m) := frametag.image h
  have imagePad : HasImage b (padMem p m) := framepad.image h
  have imageLength : HasImage b (lengthMem p m) := framelen.image h
  have retStart := startFrame.stack h
  have retTag := frametag.stack h
  have retPad := framepad.stack h
  have retLength := framelen.stack h
  have count : t.regs.rcx = BitVec.ofNat 64 n := st.count
  have lead : t.regs.rax = (m.read (address p.src p.skip)).setWidth 64 := st.byte
  have flag (f : Flags) :
      (Flags.sub .d (dword ((m.read (address p.src p.skip)).setWidth 64)) 128#64 f).cf = !p.pad := by
    rw [signFlag, ← sign]
  have nsmall := dword_small n (by dsimp [n]; omega)
  have nsmall' := dword_small (n+1) (by dsimp [n]; omega)
  have short (v : Nat) (hv : v < 256) :
      BitVec.ofNat 64 v &&& 255#64 = BitVec.ofNat 64 v := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_and, Nat.and_two_pow_sub_one_eq_mod (n := 8), Nat.mod_eq_of_lt hv,
      Nat.mod_eq_of_lt (by omega : v < 2^64)]
  have shortN := short n (by dsimp [n]; omega)
  have shortN' := short (n+1) (by dsimp [n]; omega)
  have tagView : m.writeSize .b p.dst 2#64 = tagMem p m := rfl
  have padView : (tagMem p m).writeSize .b (address p.dst 2) (0#64) =
      (tagMem p m).writeSize .b (address p.dst 2) 0#64 := rfl
  have eq2 : p.dst + 2#64 = address p.dst 2 := rfl
  have eq1 : p.dst + 1#64 = address p.dst 1 := rfl
  have eq3 : g.cpu.regs.rsi + 2#64 + 1#64 = address g.cpu.regs.rsi 3 := by
    simp [address, BitVec.add_assoc]
  have qMask (v : Address) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  by_cases pad : p.pad = true
  · let is : List Index := [⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩, ⟨16, by decide⟩, ⟨17, by decide⟩, ⟨18, by decide⟩, ⟨19, by decide⟩, ⟨20, by decide⟩, ⟨21, by decide⟩]
    have padTrue : (!p.pad) = false := by simp [pad]
    have padMemEq : (tagMem p m).writeSize .b (address p.dst 2) 0#64 = padMem p m := by
      simp [padMem, pad]
    have lenMemEq : (padMem p m).writeSize .b (address p.dst 1) (BitVec.ofNat 64 (n+1)) =
        lengthMem p m := by simp [lengthMem, contentSize, n, pad]
    have ready : BlockReady b is t := by
      simp [is, BlockReady, offset, offsets, scalar, branch, atPC, Cc.eval, write, store, Size.mask,
        cmp, arithmetic, Regs.set, Regs.get, reg, st.pc, st.live, st.mem, st.destination, st.stack,
        count, lead, flag, padTrue, nsmall, nsmall', ← BitVec.ofNat_add, shortN',
        ← dstEq, tagView, eq1, eq2, padView, padMemEq, lenMemEq, show g.cpu.mem = m from rfl,
        show l.actualEntry = b from rfl, show HasImage b m from h.image, show m.readSize .q g.cpu.regs.rsp = callReturn l from h.returnWord, imageTag, imagePad, imageLength, h.image, h.returnWord,
        retTag, retPad, retLength, h.canonical]
    have trace : blockTrace b is t = headerTrace p := by
      simp [is, blockTrace, scalar, observe, inst, encodings, atPC, branch, Cc.eval, write, cmp, store,
        arithmetic, reg, st.pc, st.destination, st.length, lead, flag, padTrue, Regs.get, Regs.set,
        headerTrace, pad, sites, event, writeAt, Ea.addr, Ea.offset, Scale.toVal, address_zero,
        entryEq, dstEq, writeEq, show l.actualEntry = b from rfl]
      <;> simp [address]
    refine ⟨blockEnd b is t, trace ▸ blockVerified (codeCanonical h) ready, ?_, ?_⟩
    · change CopyState p g.cpu (blockEnd b is t) 0
      have notDone : 0 ≠ 32-p.skip := by omega
      constructor <;> first
      | exact st.frame.trans (blockFrame (is := is))
      | simp [is, blockEnd, scalar, branch, atPC, Cc.eval, write, cmp, store, arithmetic, reg,
          Regs.get, Regs.set, st.live, st.stack, st.source, st.destination, count, lead, flag,
          padTrue, pad, notDone, Public.prefixSize, entryEq, dstEq, srcEq, eq3, n] <;> rfl
    · change (blockEnd b is t).mem = headerMem p m
      simp [is, blockEnd, scalar, branch, atPC, Cc.eval, write, cmp, store, arithmetic, reg,
        Regs.get, Regs.set, st.mem, st.destination, st.length, count, lead, flag, padTrue,
        Size.mask, nsmall, nsmall', ← BitVec.ofNat_add, shortN', ← dstEq, ← writeEq, tagView,
        eq1, eq2, padView, padMemEq, lenMemEq, headerMem, contentSize, n, pad,
        show g.cpu.mem = m from rfl, qMask]
  · let is : List Index := [⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩, ⟨19, by decide⟩, ⟨20, by decide⟩, ⟨21, by decide⟩]
    have padFalse : (!p.pad) = true := by
      cases q : p.pad <;> simp_all
    have padMemEq : tagMem p m = padMem p m := by simp [padMem, pad]
    have lenMemEq : (padMem p m).writeSize .b (address p.dst 1) (BitVec.ofNat 64 n) =
        lengthMem p m := by simp [lengthMem, contentSize, n, pad]
    have ready : BlockReady b is t := by
      simp [is, BlockReady, offset, offsets, scalar, branch, atPC, Cc.eval, write, store, Size.mask,
        cmp, arithmetic, Regs.set, Regs.get, reg, st.pc, st.live, st.mem, st.destination, st.stack,
        count, lead, flag, padFalse, nsmall, shortN, ← dstEq, tagView, eq1, padMemEq, lenMemEq,
        show g.cpu.mem = m from rfl, show l.actualEntry = b from rfl, show HasImage b m from h.image, show m.readSize .q g.cpu.regs.rsp = callReturn l from h.returnWord, imagePad, imageLength,
        h.image, h.returnWord, retPad, retLength, h.canonical]
    have trace : blockTrace b is t = headerTrace p := by
      simp [is, blockTrace, scalar, observe, inst, encodings, atPC, branch, Cc.eval, write, cmp, store,
        arithmetic, reg, st.pc, st.destination, st.length, lead, flag, padFalse, Regs.get, Regs.set,
        headerTrace, pad, sites, event, writeAt, Ea.addr, Ea.offset, Scale.toVal, address_zero,
        entryEq, dstEq, writeEq, show l.actualEntry = b from rfl]
      <;> simp [address]
    refine ⟨blockEnd b is t, trace ▸ blockVerified (codeCanonical h) ready, ?_, ?_⟩
    · change CopyState p g.cpu (blockEnd b is t) 0
      have notDone : 0 ≠ 32-p.skip := by omega
      constructor <;> first
      | exact st.frame.trans (blockFrame (is := is))
      | simp [is, blockEnd, scalar, branch, atPC, Cc.eval, write, cmp, store, arithmetic, reg,
          Regs.get, Regs.set, st.live, st.stack, st.source, st.destination, count, lead, flag,
          padFalse, pad, notDone, Public.prefixSize, entryEq, dstEq, srcEq, eq2, n] <;> rfl
    · change (blockEnd b is t).mem = headerMem p m
      simp [is, blockEnd, scalar, branch, atPC, Cc.eval, write, cmp, store, arithmetic, reg,
        Regs.get, Regs.set, st.mem, st.destination, st.length, count, lead, flag, padFalse,
        Size.mask, nsmall, shortN, ← BitVec.ofNat_add, ← dstEq, ← writeEq, tagView,
        eq1, padMemEq, lenMemEq, headerMem, contentSize, n, pad,
        show g.cpu.mem = m from rfl, qMask]

end Quic.DerIntPut.X86_64
