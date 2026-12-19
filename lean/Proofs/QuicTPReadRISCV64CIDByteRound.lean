import Proofs.QuicTPReadRISCV64CIDByteState

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPRead.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 1100000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

theorem stagedReg {origin : RAMMachine} {base value : Address} {off dst : Nat}
    (h : StagedID .linuxRV a.b (bytes a origin) (bytes a s) wire i) :
    StagedID .linuxRV a.b (bytes a origin) (bytes a (regStep base off s dst value)) wire i := by
  rw [show bytes a (regStep base off s dst value) = bytes a s from bytes_mem_congr rfl]
  exact h


theorem cidAdvance (ptr : Address) (i : Nat) :
    relativeAddress ptr i + sign_extend (m := 64) (1 : BitVec 12) = relativeAddress ptr (i+1) := by
  rw [relativeAddress,relativeAddress,BitVec.ofNat_add,BitVec.add_assoc];rfl

theorem cidRemaining (cur : Address) (hi : i < wire.length) (small : wire.length ≤ 20) :
    Quic.HeapFree.RISCV64.Condition.holds .ne (relativeAddress cur (i+1))
      (relativeAddress cur wire.length) = decide (i+1 < wire.length) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,ne_eq]
  constructor
  · intro ne
    by_cases stop : i+1 < wire.length
    · exact stop
    · exact False.elim (ne (by rw [show i+1 = wire.length by omega]))
  · intro lt same
    have eq : BitVec.ofNat 64 (i+1) = BitVec.ofNat 64 wire.length := by
      have sub := congrArg (fun x : Address => x - cur) same
      simp only [relativeAddress,BitVec.add_comm cur,BitVec.add_sub_cancel] at sub
      exact sub
    have nat := congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show i+1 < 2^64 by omega),
      Nat.mod_eq_of_lt (show wire.length < 2^64 by omega)] at nat
    omega

theorem cidBranch {k : Identity} {origin : RAMMachine}
    (src : HasWord s 5 (relativeAddress cur (i+1)))
    (dst : HasWord s 6 (relativeAddress (a.b.slot .linuxRV) (i+1)))
    (lim : HasWord s 24 (relativeAddress cur wire.length))
    (keep : CIDKept origin s) (done : StagedID .linuxRV a.b (bytes a origin) (bytes a s) wire (i+1))
    (hi : i < wire.length)
    (pc : At (a := a) l t (if Quic.HeapFree.RISCV64.Condition.holds .ne (relativeAddress cur (i+1))
      (relativeAddress cur wire.length) then cidByteOffset k else cidByteOffset k + 12 + instructionWidth (cidByteOffset k + 12)))
    (edge : t = if Quic.HeapFree.RISCV64.Condition.holds .ne (relativeAddress cur (i+1))
      (relativeAddress cur wire.length) then jumpStep l.actualEntry (cidByteOffset k+12) s (address l.actualEntry (cidByteOffset k))
      else skipStep l.actualEntry (cidByteOffset k+12) s) :
    CIDByteAt l a k origin t cur wire (i+1) := by
  have w : instructionWidth (cidByteOffset k + 12) = 4 := by cases k <;> rfl
  have pos : At (a := a) l t (cidBytePC k wire (i+1)) := by
    simp only [cidRemaining cur hi done.limit,decide_eq_true_eq,w] at pc
    exact pc
  split at edge
  · subst t; exact ⟨pos,src.jump,dst.jump,lim.jump,keep.jump,done⟩
  · subst t; exact ⟨pos,src.skip,dst.skip,lim.skip,keep.skip,done⟩

theorem cidByteRound {k : Identity} {origin : RAMMachine} (e : Loaded l a)
    (c : Children RAMMachine) (seg : Segment a.b (bytes a origin) cur last wire)
    (hi : i < wire.length) (h : CIDByteAt l a k origin s cur wire i) :
    ∃ t, Route engine .linuxRV a.b c ((cidByteLog k a.b cur i).map Observation.step) s t ∧
      CIDByteAt l a k origin t cur wire (i+1) := by
  have g := e.geometry
  have here := seg.transfer g h.filled.change
  have p0 := h.pc
  rw [cidBytePC,if_pos hi] at p0
  have keep0 : CIDKept origin s := h.kept
  let src := relativeAddress cur i
  let dst := relativeAddress (a.b.slot .linuxRV) i
  obtain ⟨r0,p1⟩ := one_load1 e p0 (src := 5) (dst := 7)
    (cidByteSite0 k) (cidByteDecode0 k s (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h.src 0 rfl src
    (by change src + 0#64 = _;simp)
    ⟨by decide,by omega,.inr (.inl (here.atIndex hi).1)⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have data : mappedBytes (mapping a s) src 1 = wire[i].toBitVec :=
    (readByte a s src).trans (congrArg UInt8.toBitVec (here.atIndex hi).2)
  have wd0 : instructionWidth (cidByteOffset k) = 4 := by cases k <;> rfl
  rw [wd0] at p1
  rw [data] at p1 r0
  let value := wire[i].toBitVec.zeroExtend 64
  let u := regStep l.actualEntry (cidByteOffset k) s 7 value
  change At (a := a) l u (cidByteOffset k+4) at p1
  have keep1 : CIDKept origin u := keep0.move (by simp [xreg])
  have dest : HasWord u 6 dst := h.slot.regKeep (by decide)
  have source : HasWord u 7 value := word_set (validReg _ (by decide)) _
  have small := h.filled.limit
  have acc := (g.slot_part (i := i) (n := 1) (by omega) (by omega)).1
  obtain ⟨r1,p2⟩ := one_store1 e p1 (base := 6) (src := 7)
    (cidByteSite1 k) (cidByteDecode1 k u (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ dst dest source 0 rfl
    (by change dst + 0#64 = _;simp) ⟨by decide,by omega,.inr acc⟩ (by omega)
  have wd1 : instructionWidth (cidByteOffset k + 4) = 4 := by cases k <;> rfl
  have trunc : value.setWidth (8*1) = wire[i].toBitVec := by simp [value]
  rw [wd1] at p2
  rw [trunc] at p2 r1
  let v := storeStep l.actualEntry (cidByteOffset k+4) u (a.physical dst) 1 wire[i].toBitVec
  change At (a := a) l v (cidByteOffset k+8) at p2
  have keep2 : CIDKept origin v := keep1.store
  have fu : StagedID .linuxRV a.b (bytes a origin) (bytes a u) wire i :=
    stagedReg (a := a) (origin := origin) (s := s) h.filled
  have fv : StagedID .linuxRV a.b (bytes a origin) (bytes a v) wire (i+1) :=
    fillCIDByte (s := u) (origin := origin) e fu hi (cidByteOffset k+4)
  have old : HasWord v 5 src := by
    apply HasWord.storeKeep
    exact h.src.regKeep (by decide)
  obtain ⟨r2,p3⟩ := one_addi e p2 (src := 5) (dst := 5)
    (cidByteSite2 k) (cidByteDecode2 k v (e.controls _ p2.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ old 1 rfl
  have wd2 : instructionWidth (cidByteOffset k + 8) = 2 := by cases k <;> rfl
  rw [wd2] at p3
  have inc : src + sign_extend (m := 64) (1 : BitVec 12) = relativeAddress cur (i+1) := cidAdvance _ _
  rw [inc] at p3 r2
  let w := regStep l.actualEntry (cidByteOffset k+8) v 5 (relativeAddress cur (i+1))
  change At (a := a) l w (cidByteOffset k+10) at p3
  have keep3 : CIDKept origin w := keep2.move (by simp [xreg])
  have out : HasWord w 6 dst := by
    apply HasWord.regKeep _ (by decide)
    exact dest.storeKeep
  obtain ⟨r3,p4⟩ := one_addi e p3 (src := 6) (dst := 6)
    (cidByteSite3 k) (cidByteDecode3 k w (e.controls _ p3.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ out 1 rfl
  have wd3 : instructionWidth (cidByteOffset k + 10) = 2 := by cases k <;> rfl
  rw [wd3] at p4
  have inc' : dst + sign_extend (m := 64) (1 : BitVec 12) =
      relativeAddress (a.b.slot .linuxRV) (i+1) := cidAdvance _ _
  rw [inc'] at p4 r3
  let x := regStep l.actualEntry (cidByteOffset k+10) w 6 (relativeAddress (a.b.slot .linuxRV) (i+1))
  change At (a := a) l x (cidByteOffset k+12) at p4
  have keep4 : CIDKept origin x := keep3.move (by simp [xreg])
  have now : HasWord x 5 (relativeAddress cur (i+1)) := by
    apply HasWord.regKeep _ (by decide)
    exact word_set (validReg _ (by decide)) _
  have next : HasWord x 6 (relativeAddress (a.b.slot .linuxRV) (i+1)) := word_set (validReg _ (by decide)) _
  have lim : HasWord x 24 (relativeAddress cur wire.length) := by
    iterate 2 apply HasWord.regKeep _ (by decide)
    apply HasWord.storeKeep
    exact h.finish.regKeep (by decide)
  obtain ⟨r4,p5⟩ := one_branch e p4 (target := cidByteOffset k) (lhs := 5) (rhs := 24)
    (cidByteSite4 k) (cidByteDecode4 k x (e.controls _ p4.frame).2.2)
    .ne (-12) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) now lim rfl
    (by cases k <;> unfold address <;> rw [BitVec.add_assoc] <;> rfl) (by cases k <;> decide)
  have log0 : reg s .x5 = relativeAddress cur i := by
    have val := h.src
    change s.regs.get? .x5 = some (relativeAddress cur i) at val
    simp [reg,val]
  have log1 : reg u .x6 = relativeAddress (a.b.slot .linuxRV) i := by
    change u.regs.get? .x6 = some dst at dest
    simp [reg,dest,dst]
  have steps := r0.path.append (r1.path.append (r2.path.append (r3.path.append r4.path)))
  have log :
      [observe (address l.actualEntry (cidByteOffset k)) (cidByteOffset k) s] ++ (
      [observe (address l.actualEntry (cidByteOffset k+4)) (cidByteOffset k+4) u] ++ (
      [observe (address l.actualEntry (cidByteOffset k+8)) (cidByteOffset k+8) v] ++ (
      [observe (address l.actualEntry (cidByteOffset k+10)) (cidByteOffset k+10) w] ++
      [observe (address l.actualEntry (cidByteOffset k+12)) (cidByteOffset k+12) x]))) =
      cidByteLog k a.b cur i := by
    unfold cidByteLog
    rw [e.located.entry,← log0,← log1]
    cases k <;> rfl
  have fw : StagedID .linuxRV a.b (bytes a origin) (bytes a w) wire (i+1) :=
    stagedReg (a := a) (origin := origin) (s := v) fv
  have done : StagedID .linuxRV a.b (bytes a origin) (bytes a x) wire (i+1) :=
    stagedReg (a := a) (origin := origin) (s := w) fw
  rw [log] at steps
  exact ⟨_,.block steps (cidByteScope k e seg small hi),cidBranch (s := x) (k := k) now next lim keep4 done hi p5 rfl⟩

end Quic.TPRead.RISCV64
