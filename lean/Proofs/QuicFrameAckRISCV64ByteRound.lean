import Proofs.QuicFrameAckRISCV64ByteState

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {xs ys : Slots} {k : ReadKind} {cur last : Address} {wire : Wire} {i : Nat}

theorem byteJump {k : ReadKind} {origin : RAMMachine} {base dest : Address} {off : Nat}
    (src : HasWord s 10 cur) (slot : HasWord s 14 (a.b.slot .linuxRV))
    (lim : HasWord s 13 (BitVec.ofNat 64 (window k wire).length)) (ix : HasWord s 15 (BitVec.ofNat 64 i))
    (keep : Kept origin s) (done : Filled .linuxRV a.b m (bytes a s) xs ys k wire i)
    (pc : At (a := a) l (jumpStep base off s dest) (bytePC k wire i)) :
    ByteAt l a k m xs ys origin (jumpStep base off s dest) cur wire i :=
  ⟨pc,src.jump,slot.jump,lim.jump,ix.jump,keep.jump,done⟩

theorem HasWord.skip {k off : Nat} {base v : Address}  (h : HasWord s k v) :
    HasWord (skipStep base off s) k v :=
  skip_keeps h (by unfold xreg; split <;> decide) (by unfold xreg; split <;> decide)

theorem byteSkip {k : ReadKind} {origin : RAMMachine} {base : Address} {off : Nat}
    (src : HasWord s 10 cur) (slot : HasWord s 14 (a.b.slot .linuxRV))
    (lim : HasWord s 13 (BitVec.ofNat 64 (window k wire).length)) (ix : HasWord s 15 (BitVec.ofNat 64 i))
    (keep : Kept origin s) (done : Filled .linuxRV a.b m (bytes a s) xs ys k wire i)
    (pc : At (a := a) l (skipStep base off s) (bytePC k wire i)) :
    ByteAt l a k m xs ys origin (skipStep base off s) cur wire i :=
  ⟨pc,src.skip,slot.skip,lim.skip,ix.skip,keep.skip,done⟩

theorem byteBranch {k : ReadKind} {origin : RAMMachine}
    (a0 : HasWord s 10 cur) (a4 : HasWord s 14 (a.b.slot .linuxRV))
    (lim : HasWord s 13 (BitVec.ofNat 64 (window k wire).length))
    (ix : HasWord s 15 (BitVec.ofNat 64 (i+1)))
    (keep : Kept origin s) (done : Filled .linuxRV a.b m (bytes a s) xs ys k wire (i+1))
    (hi : i < (window k wire).length)
    (pc : At (a := a) l t (if decide ((BitVec.ofNat 64 i + 1).toNat <
        (BitVec.ofNat 64 (window k wire).length).toNat) then byteOffset k
          else byteOffset k + 18 + instructionWidth (byteOffset k + 18)))
    (edge : t = if decide ((BitVec.ofNat 64 i + 1).toNat < (BitVec.ofNat 64 (window k wire).length).toNat)
      then jumpStep l.actualEntry (byteOffset k+18) s (address l.actualEntry (byteOffset k))
      else skipStep l.actualEntry (byteOffset k+18) s) :
    ByteAt l a k m xs ys origin t cur wire (i+1) := by
  have w : instructionWidth (byteOffset k + 18) = 4 := by cases k <;> rfl
  have pos : At (a := a) l t (bytePC k wire (i+1)) := by
    simp only [decide_eq_true_eq,(nextIndex hi).2,w] at pc
    exact pc
  split at edge
  · subst t; exact byteJump a0 a4 lim ix keep done pos
  · subst t; exact byteSkip a0 a4 lim ix keep done pos

theorem filledReg {base value : Address} {off dst : Nat}
    (h : Filled .linuxRV a.b m (bytes a s) xs ys k wire i) :
    Filled .linuxRV a.b m (bytes a (regStep base off s dst value)) xs ys k wire i := by
  rw [show bytes a (regStep base off s dst value) = bytes a s from bytes_mem_congr rfl]
  exact h

theorem byteRound {k : ReadKind} {origin : RAMMachine} (e : Loaded l a)
    (c : Children RAMMachine) (seg : Segment a.b m cur last wire)
    (hi : i < (window k wire).length) (h : ByteAt l a k m xs ys origin s cur wire i) :
    ∃ t, Route engine .linuxRV a.b c ((byteLog k a.b cur i).map Observation.step) s t ∧
      ByteAt l a k m xs ys origin t cur wire (i+1) := by
  have g := e.geometry
  have here := seg.transfer g h.filled.bank
  have p0 := h.pc
  rw [bytePC,if_pos hi] at p0
  have keep0 : Kept origin s := h.kept
  obtain ⟨r0,p1⟩ := one_add e p0 (lhs := 10) (rhs := 15) (dst := 16)
    (byteSite0 k) (byteDecode0 k s (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h.src h.index rfl
  let src := relativeAddress cur i
  let dst := relativeAddress (a.b.slot .linuxRV) i
  let u := regStep l.actualEntry (byteOffset k) s 16 src
  have v0 : HasWord u 16 src := word_set (validReg _ (by decide)) _
  have keep1 : Kept origin u := keep0.move (by simp [xreg])
  have wd0 : instructionWidth (byteOffset k) = 4 := by cases k <;> rfl
  rw [wd0] at p1
  change At (a := a) l u (byteOffset k+4) at p1
  obtain ⟨r1,p2⟩ := one_load1 e p1 (src := 16) (dst := 16)
    (byteSite1 k) (byteDecode1 k u (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ v0 0 rfl src
    (by change src + 0#64 = _;simp)
    ⟨by decide,by omega,here.byteAccess hi⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have data : mappedBytes (mapping a u) src 1 = (window k wire)[i].toBitVec :=
    (readByte a u src).trans (congrArg UInt8.toBitVec (here.address hi).2)
  have wd1 : instructionWidth (byteOffset k + 4) = 4 := by cases k <;> rfl
  rw [wd1] at p2
  rw [data] at p2 r1
  let value := (window k wire)[i].toBitVec.zeroExtend 64
  let v := regStep l.actualEntry (byteOffset k+4) u 16 value
  change At (a := a) l v (byteOffset k+8) at p2
  have keep2 : Kept origin v := keep1.move (by simp [xreg])
  have slot : HasWord v 14 (a.b.slot .linuxRV) := by
    iterate 2 apply HasWord.regKeep _ (by decide)
    exact h.slot
  have ix : HasWord v 15 (BitVec.ofNat 64 i) := by
    iterate 2 apply HasWord.regKeep _ (by decide)
    exact h.index
  obtain ⟨r2,p3⟩ := one_add e p2 (lhs := 14) (rhs := 15) (dst := 17)
    (byteSite2 k) (byteDecode2 k v (e.controls _ p2.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ slot ix rfl
  let w := regStep l.actualEntry (byteOffset k+8) v 17 dst
  have wd2 : instructionWidth (byteOffset k + 8) = 4 := by cases k <;> rfl
  rw [wd2] at p3
  change At (a := a) l w (byteOffset k+12) at p3
  have keep3 : Kept origin w := keep2.move (by simp [xreg])
  have dest : HasWord w 17 dst := word_set (validReg _ (by decide)) _
  have source : HasWord w 16 value := by
    apply HasWord.regKeep _ (by decide)
    exact word_set (validReg _ (by decide)) _
  have acc := (g.slot_part (i := i) (n := 1) (by have := window_le k wire;omega)
    (by have := window_le k wire;omega)).1
  obtain ⟨r3,p4⟩ := one_store1 e p3 (base := 17) (src := 16)
    (byteSite3 k) (byteDecode3 k w (e.controls _ p3.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ dst dest source 0 rfl
    (by change dst + 0#64 = _;simp) ⟨by decide,by omega,.inr (.inr (.inr acc))⟩ (by omega)
  have wd3 : instructionWidth (byteOffset k + 12) = 4 := by cases k <;> rfl
  have trunc : value.setWidth (8*1) = (window k wire)[i].toBitVec := by simp [value]
  rw [wd3] at p4
  rw [trunc] at p4 r3
  let x := storeStep l.actualEntry (byteOffset k+12) w (a.physical dst) 1 (window k wire)[i].toBitVec
  change At (a := a) l x (byteOffset k+16) at p4
  have keep4 : Kept origin x := keep3.store
  have fu : Filled .linuxRV a.b m (bytes a u) xs ys k wire i :=
    filledReg (a := a) (s := s) h.filled
  have fv : Filled .linuxRV a.b m (bytes a v) xs ys k wire i :=
    filledReg (a := a) (s := u) fu
  have fw : Filled .linuxRV a.b m (bytes a w) xs ys k wire i :=
    filledReg (a := a) (s := v) fv
  have done : Filled .linuxRV a.b m (bytes a x) xs ys k wire (i+1) :=
    fillByte (s := w) e fw hi (byteOffset k+12)
  have j : HasWord x 15 (BitVec.ofNat 64 i) := by
    apply HasWord.storeKeep
    exact ix.regKeep (by decide)
  obtain ⟨r4,p5⟩ := one_addi e p4 (src := 15) (dst := 15)
    (byteSite4 k) (byteDecode4 k x (e.controls _ p4.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ j 1 rfl
  have wd4 : instructionWidth (byteOffset k + 16) = 2 := by cases k <;> rfl
  rw [wd4] at p5
  let y := regStep l.actualEntry (byteOffset k+16) x 15 (BitVec.ofNat 64 i + 1)
  change At (a := a) l y (byteOffset k+18) at p5
  have keep5 : Kept origin y := keep4.move (by simp [xreg])
  have now : HasWord y 15 (BitVec.ofNat 64 i + 1) := word_set (validReg _ (by decide)) _
  have lim : HasWord y 13 (BitVec.ofNat 64 (window k wire).length) := by
    apply HasWord.regKeep _ (by decide)
    apply HasWord.storeKeep
    iterate 3 apply HasWord.regKeep _ (by decide)
    exact h.len
  obtain ⟨r5,p6⟩ := one_bltu e p5 (target := byteOffset k) (lhs := 15) (rhs := 13)
    (byteSite5 k) (byteDecode5 k y (e.controls _ p5.frame).2.2)
    (-18) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) now lim rfl
    (by cases k <;> unfold address <;> rw [BitVec.add_assoc] <;> rfl) (by cases k <;> decide)
  have log1 : reg u .x16 = src := by
    change u.regs.get? .x16 = some src at v0
    simp [reg,v0]
  have log3 : reg w .x17 = dst := by
    change w.regs.get? .x17 = some dst at dest
    simp [reg,dest]
  have steps := r0.path.append (r1.path.append (r2.path.append (r3.path.append (r4.path.append r5.path))))
  have log :
      [observe (address l.actualEntry (byteOffset k)) (byteOffset k) s] ++ (
      [observe (address l.actualEntry (byteOffset k+4)) (byteOffset k+4) u] ++ (
      [observe (address l.actualEntry (byteOffset k+8)) (byteOffset k+8) v] ++ (
      [observe (address l.actualEntry (byteOffset k+12)) (byteOffset k+12) w] ++ (
      [observe (address l.actualEntry (byteOffset k+16)) (byteOffset k+16) x] ++ (
      [observe (address l.actualEntry (byteOffset k+18)) (byteOffset k+18) y]))))) =
      byteLog k a.b cur i := by
    unfold byteLog
    rw [e.located.entry,← show reg u .x16 = relativeAddress cur i from log1,
      ← show reg w .x17 = relativeAddress (a.b.slot .linuxRV) i from log3]
    cases k <;> rfl
  have a0 : HasWord y 10 cur := by
    apply HasWord.regKeep _ (by decide)
    apply HasWord.storeKeep
    iterate 3 apply HasWord.regKeep _ (by decide)
    exact h.src
  have a4 : HasWord y 14 (a.b.slot .linuxRV) := by
    apply HasWord.regKeep _ (by decide)
    apply HasWord.storeKeep
    exact slot.regKeep (by decide)
  have doneY : Filled .linuxRV a.b m (bytes a y) xs ys k wire (i+1) :=
    filledReg (a := a) (s := x) done
  have now' : HasWord y 15 (BitVec.ofNat 64 (i+1)) := by rw [← (nextIndex hi).1];exact now
  suffices ∃ t, Path engine .linuxRV a.b (byteLog k a.b cur i) s t ∧ ByteAt l a k m xs ys origin t cur wire (i+1) by
    obtain ⟨t,run,out⟩ := this
    exact ⟨t,.block run (byteScope k e seg hi),out⟩
  rw [← log]
  refine ⟨_,steps,?_⟩
  exact byteBranch (s := y) (k := k) a0 a4 lim now' keep5 doneY hi p6 rfl

end Quic.FrameAck.RISCV64
