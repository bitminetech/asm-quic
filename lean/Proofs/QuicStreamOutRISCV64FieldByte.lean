import Proofs.QuicStreamOutGateProtect
import Expected.QuicStreamOutRISCV64GateImage
import Proofs.QuicStreamOutRISCV64LoopSites

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {start : Nat} {base : Bytes} {j : Field} {i n : Nat}

open Quic.StreamFrame.Registered (ByteWrite)

theorem readByte (a : Invocation) (s : RAMMachine) (v : Address) :
    mappedBytes (mapping a s) v 1 = (bytes a s v.toNat).toBitVec := by
  simp only [bytes,mappedBytesView,if_pos v.isLt,BitVec.ofNat_toNat]
  rfl

structure Iteration (l : Load .linuxRV) (a : Invocation) (base : Bytes) (start : Nat)
    (j : Field) (t : RAMMachine) (i n : Nat) : Prop where
  active : Active l a t (loopPC j+14) (start + i)
  filled : Copying .linuxRV a.b start j base (bytes a t) i
  remaining : i+n = (j.encoded a.b.q).length
  src : HasWord t 12 (fieldSource .linuxRV a.b j i)
  left : HasWord t 11 (BitVec.ofNat 64 n)

private theorem firstEvents (e : Loaded l a) (start : Nat) (j : Field) (i : Nat)
    (s u v y z : RAMMachine) (src : reg s .x12 = fieldSource .linuxRV a.b j i)
    (dst : reg u .x19 = fieldDest a.b start i) :
    (iterLog a.b start j i).take 5 =
      [observe (address l.actualEntry (loopPC j)) (loopPC j) s,
       observe (address l.actualEntry (loopPC j+4)) (loopPC j+4) u,
       observe (address l.actualEntry (loopPC j+8)) (loopPC j+8) v,
       observe (address l.actualEntry (loopPC j+10)) (loopPC j+10) y,
       observe (address l.actualEntry (loopPC j+12)) (loopPC j+12) z] := by
  unfold iterLog
  rw [e.located.entry,← src,← dst]
  cases j <;> rfl

theorem copyFieldByte (e : Loaded l a) (m : Moving l a base start j s i (n+1)) :
    ∃ t, Path engine .linuxRV a.b ((iterLog a.b start j i).take 5) s t ∧
      Iteration l a base start j t (i+1) n := by
  have g := e.geometry
  have h : At (a := a) l s (loopPC j) := m.active.atSite
  have endAt := m.remaining
  have hit : i < (j.encoded a.b.q).length := by omega
  have dst : HasWord s 19 (fieldDest a.b start i) := m.active.cursor
  have wire := g.fieldWrite m.filled.reach hit
  have read : canRead a.b (fieldSource .linuxRV a.b j i) 1 :=
    ⟨.inl rfl,Nat.mod_one _,.inr (.inr (.inr (g.fieldRead hit)))⟩
  have write : canWrite a.b (fieldDest a.b start i) 1 :=
    ⟨.inl rfl,Nat.mod_one _,.inr (.inr (.inl wire))⟩
  obtain ⟨r0,p1⟩ := one_load1 e h (src := 12) (dst := 13) (by cases j <;> decide +kernel)
    (decodeLoop0 j s (e.controls _ h.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ m.source 0 rfl
    (fieldSource .linuxRV a.b j i) (BitVec.add_zero _) read (.inl (by simp [duringCall,xreg,volatileReg,ScratchRegister]))
  rw [readByte] at r0 p1
  let x := bytes a s (fieldSource .linuxRV a.b j i).toNat
  let u := regStep l.actualEntry (loopPC j) s 13 (x.toBitVec.zeroExtend 64)
  have widen : instructionWidth (loopPC j) = 4 := by cases j <;> rfl
  rw [widen] at p1
  change At (a := a) l u (loopPC j+4) at p1
  have d1 : HasWord u 19 (fieldDest a.b start i) := dst.regKeep (by decide)
  have value : HasWord u 13 (x.toBitVec.zeroExtend 64) := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_store1 e p1 (base := 19) (src := 13) (by cases j <;> decide +kernel)
    (decodeLoop4 j u (e.controls _ p1.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (fieldDest a.b start i) d1 value 0 rfl (BitVec.add_zero _) write write.2.1
  have trunc : (x.toBitVec.zeroExtend 64).setWidth (8*1) = x.toBitVec := by simp
  rw [trunc] at r1 p2
  let v := storeStep l.actualEntry (loopPC j+4) u (a.physical (fieldDest a.b start i)) 1 x.toBitVec
  rw [show instructionWidth (loopPC j+4) = 4 by cases j <;> rfl] at p2
  change At (a := a) l v (loopPC j+8) at p2
  have wrote : ByteWrite (bytes a s) (bytes a v) (fieldDest a.b start i) x :=
    byteWrite e (stage l.actualEntry (loopPC j+4) u) write x.toBitVec
  have filled := m.filled.next g hit wrote
  have kept {d : Nat} {y : Address} (before : HasWord s d y) (ne : xreg d ≠ xreg 13) :
      HasWord v d y := by
    have inU : HasWord u d y := before.regKeep ne
    exact inU.storeKeep
  obtain ⟨r2,p3⟩ := one_addi e p2 (src := 12) (dst := 12) (by cases j <;> decide +kernel)
    (decodeLoop8 j v (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [duringCall,xreg,volatileReg,ScratchRegister]) _ (kept m.source (by decide)) 1 rfl
  let y := regStep l.actualEntry (loopPC j+8) v 12 (fieldSource .linuxRV a.b j i+1)
  rw [show instructionWidth (loopPC j+8) = 2 by cases j <;> rfl] at p3
  change At (a := a) l y (loopPC j+10) at p3
  have src3 : HasWord y 12 (fieldSource .linuxRV a.b j (i+1)) := by
    rw [← sourceNext]; exact word_set (validReg _ (by decide)) _
  have dst3 : HasWord y 19 (fieldDest a.b start i) := (kept dst (by decide)).regKeep (by decide)
  obtain ⟨r3,p4⟩ := one_addi e p3 (src := 19) (dst := 19) (by cases j <;> decide +kernel)
    (decodeLoop10 j y (e.controls _ p3.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [duringCall,xreg,volatileReg,ScratchRegister]) _ dst3 1 rfl
  let z := regStep l.actualEntry (loopPC j+10) y 19 (fieldDest a.b start i+1)
  rw [show instructionWidth (loopPC j+10) = 2 by cases j <;> rfl] at p4
  change At (a := a) l z (loopPC j+12) at p4
  have src4 : HasWord z 12 (fieldSource .linuxRV a.b j (i+1)) := src3.regKeep (by decide)
  have dst4 : HasWord z 19 (fieldDest a.b start (i+1)) := by
    rw [← destNext a.b start i];exact word_set (validReg _ (by decide)) _
  have stable {d : Nat} {q : Address} (before : HasWord s d q) (ne : xreg d ≠ xreg 13)
      (ns : xreg d ≠ xreg 12) (nd : xreg d ≠ xreg 19) : HasWord z d q := by
    have mid : HasWord y d q := (kept before ne).regKeep ns
    exact mid.regKeep nd
  have left : HasWord z 11 (BitVec.ofNat 64 (n+1)) := stable m.count (by decide) (by decide) (by decide)
  obtain ⟨r4,p5⟩ := one_addi e p4 (src := 11) (dst := 11) (by cases j <;> decide +kernel)
    (decodeLoop12 j z (e.controls _ p4.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [duringCall,xreg,volatileReg,ScratchRegister]) _ left (-1#12) rfl
  have sub : BitVec.ofNat 64 (n+1) + sign_extend (m := 64) (-1#12) = BitVec.ofNat 64 n := by
    rw [BitVec.ofNat_add,BitVec.add_assoc]
    exact BitVec.add_zero _
  rw [sub] at r4 p5
  let t := regStep l.actualEntry (loopPC j+12) z 11 (BitVec.ofNat 64 n)
  rw [show instructionWidth (loopPC j+12) = 2 by cases j <;> rfl] at p5
  change At (a := a) l t (loopPC j+14) at p5
  have srcReg : reg s .x12 = fieldSource .linuxRV a.b j i := by
    have regOK : s.regs.get? .x12 = some (fieldSource .linuxRV a.b j i) := m.source
    simp [reg,regOK]
  have dstReg : reg u .x19 = fieldDest a.b start i := by
    have regOK : u.regs.get? .x19 = some (fieldDest a.b start i) := d1
    simp [reg,regOK]
  have log : Path engine .linuxRV a.b ((iterLog a.b start j i).take 5) s t := by
    rw [firstEvents e start j i s u v y z srcReg dstReg]
    exact r0.path.append (r1.path.append (r2.path.append (r3.path.append r4.path)))
  have next : i+1+n = (j.encoded a.b.q).length := by
    rw [Nat.add_assoc,Nat.add_comm 1];exact endAt
  have src5 : HasWord t 12 (fieldSource .linuxRV a.b j (i+1)) := src4.regKeep (by decide)
  have dst5 : HasWord t 19 (fieldDest a.b start (i+1)) := dst4.regKeep (by decide)
  have last : HasWord t 11 (BitVec.ofNat 64 n) :=
    word_set (base := l.actualEntry) (off := loopPC j+12) (s := z) (validReg 11 (by decide)) _
  have through {d : Nat} {q : Address} (before : HasWord s d q) (ne : xreg d ≠ xreg 13)
      (ns : xreg d ≠ xreg 12) (nd : xreg d ≠ xreg 19) (nc : xreg d ≠ xreg 11) :
      HasWord t d q := (stable before ne ns nd).regKeep nc
  have data : Copying .linuxRV a.b start j base (bytes a t) (i+1) := by
    rw [show bytes a t = bytes a v from bytes_mem_congr rfl]
    exact filled
  exact ⟨t,log,⟨p5,
    through m.active.sp (by decide) (by decide) (by decide) (by decide),
    through m.active.arena (by decide) (by decide) (by decide) (by decide),
    through m.active.packet (by decide) (by decide) (by decide) (by decide),
    through m.active.stream (by decide) (by decide) (by decide) (by decide),
    through m.active.connection (by decide) (by decide) (by decide) (by decide),
    dst5,
    through m.active.limit (by decide) (by decide) (by decide) (by decide),
    through m.active.slot (by decide) (by decide) (by decide) (by decide),
    through m.active.report (by decide) (by decide) (by decide) (by decide),
    through m.active.space (by decide) (by decide) (by decide) (by decide),
    through m.active.start (by decide) (by decide) (by decide) (by decide)⟩,data,next,src5,last⟩

end Quic.StreamOut.RISCV64
