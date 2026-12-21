import Proofs.QuicStreamTellRISCV64Moving

noncomputable section
namespace Quic.StreamTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Move} {len i n : Nat}

theorem readByte (a : Invocation) (s : RAMMachine) (v : Address) :
    mappedBytes (mapping a s) v 1 = (bytes a s v.toNat).toBitVec := by
  simp only [bytes,mappedBytesView,if_pos v.isLt,BitVec.ofNat_toNat]
  rfl

structure Iteration (l : Load .linuxRV) (a : Invocation) (m : Bytes) (slots : List (Nat × Address))
    (q : Move) (len : Nat) (t : RAMMachine) (i n : Nat) : Prop where
  active : Active l a t 414
  bank : Installed .linuxRV a.b (copiedBytes q i m) (bytes a t) slots
  remaining : i+n = len
  src : HasWord t 11 (atByte q.src i)
  dst : HasWord t 10 (atByte q.dst i)
  left : HasWord t 12 (BitVec.ofNat 64 n)

private theorem firstEvents (e : Loaded l a) (q : Move) (i : Nat)
    (s u v y z : RAMMachine) (src : reg s .x11 = atByte q.src i)
    (dst : reg u .x10 = atByte q.dst i) :
    (iterLog a.b q i).take 5 =
      [observe (address l.actualEntry (400)) (400) s,
       observe (address l.actualEntry (400+4)) (400+4) u,
       observe (address l.actualEntry (400+8)) (400+8) v,
       observe (address l.actualEntry (400+10)) (400+10) y,
       observe (address l.actualEntry (400+12)) (400+12) z] := by
  unfold iterLog
  rw [e.located.entry,← src,← dst]
  rfl

theorem copyShiftByte (e : Loaded l a) (shift : Shift a.b q len) (loop : Moving l a m slots q len s i (n+1)) :
    ∃ t, Path engine .linuxRV a.b ((iterLog a.b q i).take 5) s t ∧
      Iteration l a m slots q len t (i+1) n := by
  have g := e.geometry
  have h : Active l a s 400 := loop.active
  have endAt := loop.remaining
  have hit : i < len := by omega
  have dst : HasWord s 10 (atByte q.dst i) := loop.dest
  have wire := shift.write g hit
  have read : canRead a.b (atByte q.src i) 1 :=
    ⟨.inl rfl,Nat.mod_one _,.inl (shift.read g hit)⟩
  have write : canWrite a.b (atByte q.dst i) 1 :=
    ⟨.inl rfl,Nat.mod_one _,.inl wire⟩
  obtain ⟨r0,p1⟩ := one_load1 e h.atSite (src := 11) (dst := 5) (by decide +kernel)
    (inst400 s (e.controls _ h.atSite.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ loop.source 0 rfl
    (atByte q.src i) (BitVec.add_zero _) read (.inl (by simp [duringCall,xreg,volatileReg,ScratchRegister]))
  rw [readByte] at r0 p1
  let x := bytes a s (atByte q.src i).toNat
  let u := regStep l.actualEntry (400) s 5 (x.toBitVec.zeroExtend 64)
  have widen : instructionWidth (400) = 4 := by rfl
  rw [widen] at p1
  change At (a := a) l u (400+4) at p1
  have d1 : HasWord u 10 (atByte q.dst i) := dst.regKeep (by decide)
  have value : HasWord u 5 (x.toBitVec.zeroExtend 64) := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_store1 e p1 (base := 10) (src := 5) (by decide +kernel)
    (inst404 u (e.controls _ p1.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (atByte q.dst i) d1 value 0 rfl (BitVec.add_zero _) write write.2.1
  have trunc : (x.toBitVec.zeroExtend 64).setWidth (8*1) = x.toBitVec := by simp
  rw [trunc] at r1 p2
  let v := storeStep l.actualEntry (400+4) u (a.physical (atByte q.dst i)) 1 x.toBitVec
  rw [show instructionWidth (400+4) = 4 by rfl] at p2
  change At (a := a) l v (400+8) at p2
  have wrote : ByteWrite (bytes a s) (bytes a v) (atByte q.dst i) x :=
    byteWrite e (stage l.actualEntry (400+4) u) write x.toBitVec
  have filled := shift.step g hit loop.bank wrote
  have kept {d : Nat} {y : Address} (before : HasWord s d y) (ne : xreg d ≠ xreg 5) :
      HasWord v d y := by
    have inU : HasWord u d y := before.regKeep ne
    exact inU.storeKeep
  obtain ⟨r2,p3⟩ := one_addi e p2 (src := 11) (dst := 11) (by decide +kernel)
    (inst408 v (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [duringCall,xreg,volatileReg,ScratchRegister]) _ (kept loop.source (by decide)) 1 rfl
  let y := regStep l.actualEntry (400+8) v 11 (atByte q.src i+1)
  rw [show instructionWidth (400+8) = 2 by rfl] at p3
  change At (a := a) l y (400+10) at p3
  have src3 : HasWord y 11 (atByte q.src (i+1)) := by
    rw [← atByte_succ]; exact word_set (validReg _ (by decide)) _
  have dst3 : HasWord y 10 (atByte q.dst i) := (kept dst (by decide)).regKeep (by decide)
  obtain ⟨r3,p4⟩ := one_addi e p3 (src := 10) (dst := 10) (by decide +kernel)
    (inst410 y (e.controls _ p3.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [duringCall,xreg,volatileReg,ScratchRegister]) _ dst3 1 rfl
  let z := regStep l.actualEntry (400+10) y 10 (atByte q.dst i+1)
  rw [show instructionWidth (400+10) = 2 by rfl] at p4
  change At (a := a) l z (400+12) at p4
  have src4 : HasWord z 11 (atByte q.src (i+1)) := src3.regKeep (by decide)
  have dst4 : HasWord z 10 (atByte q.dst (i+1)) := by
    rw [← atByte_succ];exact word_set (validReg _ (by decide)) _
  have stable {d : Nat} {q : Address} (before : HasWord s d q) (ne : xreg d ≠ xreg 5)
      (ns : xreg d ≠ xreg 11) (nd : xreg d ≠ xreg 10) : HasWord z d q := by
    have mid : HasWord y d q := (kept before ne).regKeep ns
    exact mid.regKeep nd
  have left : HasWord z 12 (BitVec.ofNat 64 (n+1)) := stable loop.count (by decide) (by decide) (by decide)
  obtain ⟨r4,p5⟩ := one_addi e p4 (src := 12) (dst := 12) (by decide +kernel)
    (inst412 z (e.controls _ p4.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [duringCall,xreg,volatileReg,ScratchRegister]) _ left (-1#12) rfl
  have sub : BitVec.ofNat 64 (n+1) + sign_extend (m := 64) (-1#12) = BitVec.ofNat 64 n := by
    rw [BitVec.ofNat_add,BitVec.add_assoc]
    exact BitVec.add_zero _
  rw [sub] at r4 p5
  let t := regStep l.actualEntry (400+12) z 12 (BitVec.ofNat 64 n)
  rw [show instructionWidth (400+12) = 2 by rfl] at p5
  change At (a := a) l t (400+14) at p5
  have srcReg : reg s .x11 = atByte q.src i := by
    have regOK : s.regs.get? .x11 = some (atByte q.src i) := loop.source
    simp [reg,regOK]
  have dstReg : reg u .x10 = atByte q.dst i := by
    have regOK : u.regs.get? .x10 = some (atByte q.dst i) := d1
    simp [reg,regOK]
  have log : Path engine .linuxRV a.b ((iterLog a.b q i).take 5) s t := by
    rw [firstEvents e q i s u v y z srcReg dstReg]
    exact r0.path.append (r1.path.append (r2.path.append (r3.path.append r4.path)))
  have next : i+1+n = len := by
    rw [Nat.add_assoc,Nat.add_comm 1];exact endAt
  have src5 : HasWord t 11 (atByte q.src (i+1)) := src4.regKeep (by decide)
  have dst5 : HasWord t 10 (atByte q.dst (i+1)) := dst4.regKeep (by decide)
  have last : HasWord t 12 (BitVec.ofNat 64 n) :=
    word_set (base := l.actualEntry) (off := 400+12) (s := z) (validReg 12 (by decide)) _
  have through {d : Nat} {q : Address} (before : HasWord s d q) (ne : xreg d ≠ xreg 5)
      (ns : xreg d ≠ xreg 11) (nd : xreg d ≠ xreg 10) (nc : xreg d ≠ xreg 12) :
      HasWord t d q := (stable before ne ns nd).regKeep nc
  exact ⟨t,log,⟨p5,through h.sp (by decide) (by decide) (by decide) (by decide),
    through h.arena (by decide) (by decide) (by decide) (by decide),
    through h.actions (by decide) (by decide) (by decide) (by decide),
    through h.stream (by decide) (by decide) (by decide) (by decide),
    through h.connection (by decide) (by decide) (by decide) (by decide),
    through h.freed (by decide) (by decide) (by decide) (by decide)⟩,
    filled,next,src5,dst5,last⟩

theorem iterateByte (e : Loaded l a) (shift : Shift a.b q len)
    (loop : Moving l a m slots q len s i (n+1)) :
    ∃ t, Path engine .linuxRV a.b (iterLog a.b q i) s t ∧
      Moving l a m slots q len t (i+1) n := by
  obtain ⟨u,first,h⟩ := copyShiftByte e shift loop
  have br := one_branch e h.active.atSite (lhs := 12) (rhs := 0) (target := 400)
    (by decide +kernel) (inst414 u (e.controls _ h.active.atSite.frame).2.1) .ne (-14)
    _ 0 (.inr (validReg _ (by decide))) (.inl rfl) h.left rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have test : Quic.HeapFree.RISCV64.Condition.ne.holds (BitVec.ofNat 64 n) 0 =
      decide (n ≠ 0) := decide_eq_decide.mpr (not_congr (shift.zero h.remaining))
  have log : (iterLog a.b q i).take 5 ++ [observe (address l.actualEntry 414) 414 u] =
      iterLog a.b q i := by rw [← e.located.entry];rfl
  simp only [test,decide_eq_true_eq] at br
  by_cases zero : n = 0
  · rw [if_neg (fun ne => ne zero),if_neg (fun ne => ne zero)] at br
    have path := first.append br.1.path
    rw [log] at path
    refine ⟨_,path,⟨⟨?_,skip_keeps h.active.sp (by decide) (by decide),
      skip_keeps h.active.arena (by decide) (by decide),
      skip_keeps h.active.actions (by decide) (by decide),
      skip_keeps h.active.stream (by decide) (by decide),
      skip_keeps h.active.connection (by decide) (by decide),
      skip_keeps h.active.freed (by decide) (by decide)⟩,
      h.bank,h.remaining,skip_keeps h.src (by decide) (by decide),skip_keeps h.dst (by decide) (by decide),
      skip_keeps h.left (by decide) (by decide)⟩⟩
    rw [progressPC,if_pos zero]
    exact br.2
  · rw [if_pos zero,if_pos zero] at br
    have path := first.append br.1.path
    rw [log] at path
    refine ⟨_,path,⟨⟨?_,jump_keeps h.active.sp (by decide) (by decide),
      jump_keeps h.active.arena (by decide) (by decide),
      jump_keeps h.active.actions (by decide) (by decide),
      jump_keeps h.active.stream (by decide) (by decide),
      jump_keeps h.active.connection (by decide) (by decide),
      jump_keeps h.active.freed (by decide) (by decide)⟩,
      h.bank,h.remaining,jump_keeps h.src (by decide) (by decide),jump_keeps h.dst (by decide) (by decide),
      jump_keeps h.left (by decide) (by decide)⟩⟩
    rw [progressPC,if_neg zero]
    exact br.2

end Quic.StreamTell.RISCV64
