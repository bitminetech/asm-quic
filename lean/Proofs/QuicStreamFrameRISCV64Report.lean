import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64Errors

noncomputable section
namespace Quic.StreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)

abbrev blockedLog := deferLog

private theorem reg23 {v : Address} (h : HasWord s 23 v) : reg s .x23 = v := by
  change s.regs.get? .x23 = some v at h
  simp [reg,h]

theorem deferExit (e : Loaded l a) (c : Children RAMMachine) (h : ExitAt l a s 374)
    (ptr : HasWord s 23 a.b.report) :
    ∃ t, Route engine .linuxRV a.b c ((deferLog a.b).map Observation.step) s t ∧
      Ready (origin := t) l a t ∧ HasWord t 10 0 ∧ bytes a t = reported a.b (bytes a s) 0 0 := by
  have g := e.geometry
  have al : a.b.report.toNat % 8 = 0 := g.aligned _ (by simp)
  have first : canWrite a.b a.b.report 8 := ⟨by decide,al,.inr (.inr (.inl g.firstCount))⟩
  have last : canWrite a.b (a.b.report+8) 8 :=
    ⟨by decide,by rw [g.reportOffset];omega,.inr (.inr (.inl g.lastCount))⟩
  obtain ⟨r0,p1⟩ := one_store8 e h.pc (base := 23) (src := 0) (by decide +kernel)
    (inst374 s (e.controls _ h.pc.frame).2.2) (.inr (validReg _ (by decide))) (.inl rfl)
    _ 0 a.b.report ptr rfl 0 rfl (by change a.b.report + 0 = _;simp) first al
  let u := storeStep l.actualEntry 374 s (a.physical a.b.report) 8 ((0 : Address).setWidth (8*8))
  change At (a := a) l u 378 s at p1
  have ptr1 : HasWord u 23 a.b.report := ptr.storeKeep
  obtain ⟨r1,p2⟩ := one_store8 e p1 (base := 23) (src := 0) (by decide +kernel)
    (inst378 u (e.controls _ p1.frame).2.2) (.inr (validReg _ (by decide))) (.inl rfl)
    _ 0 (a.b.report+8) ptr1 rfl 8 rfl rfl last last.2.1
  let v := storeStep l.actualEntry 378 u (a.physical (a.b.report+8)) 8 ((0 : Address).setWidth (8*8))
  change At (a := a) l v 382 s at p2
  have m1 : bytes a u = written (bytes a s) a.b.report 0 :=
    slot_store (off := 374) e ⟨first,subvalid g.counts g.firstCount⟩
  have m2 : bytes a v = reported a.b (bytes a s) 0 0 := by
    rw [reported,← m1]
    exact slot_store (off := 378) e ⟨last,subvalid g.counts g.lastCount⟩
  have sp : HasWord v 2 (a.b.fp .linuxRV) := h.sp.storeKeep.storeKeep
  obtain ⟨li,p3⟩ := one_addi e p2 (src := 0) (dst := 10) (by decide +kernel)
    (inst382 v (e.controls _ p2.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
  let w := regStep l.actualEntry 382 v 10 0
  change At (a := a) l w 384 s at p3
  have res : HasWord w 10 0 := word_set (validReg _ (by decide)) _
  have top : HasWord w 2 (a.b.fp .linuxRV) := sp.regKeep (by decide)
  obtain ⟨jmp,done⟩ := one_jal e p3 (dest := 392) (by decide +kernel)
    (inst384 w (e.controls _ p3.frame).2.1) 8 rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  let t := jumpStep l.actualEntry 384 w (address l.actualEntry 392)
  have path0 := r0.path
  have path1 := r1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 374,fetchWidth (address l.actualEntry 374) 374,
    [(.write,reg s .x23,8)]⟩] s u at path0
  change Path engine .linuxRV a.b [⟨address l.actualEntry 378,fetchWidth (address l.actualEntry 378) 378,
    [(.write,reg u .x23+8,8)]⟩] u v at path1
  rw [reg23 ptr] at path0
  rw [reg23 ptr1] at path1
  have path : Path engine .linuxRV a.b (deferLog a.b) s t := by
    rw [deferLog,e.located.entry]
    exact path0.append (path1.append (li.path.append jmp.path))
  exact ⟨t,.block path (deferScope e),⟨done.reset,jump_keeps top (by decide) (by decide),
    h.bank.report g (savedBounds a) m2⟩,jump_keeps res (by decide) (by decide),m2⟩

theorem reportExit (e : Loaded l a) (c : Children RAMMachine) (h : ExitAt l a s 364)
    (ptr : HasWord s 23 a.b.report) {x y : Address}
    (lo : HasWord s 24 x) (hi : HasWord s 22 y) (status : HasWord s 10 0) :
    ∃ t, Route engine .linuxRV a.b c ((reportLog a.b).map Observation.step) s t ∧
      Ready (origin := t) l a t ∧ HasWord t 10 0 ∧ bytes a t = reported a.b (bytes a s) x y := by
  have g := e.geometry
  have al : a.b.report.toNat % 8 = 0 := g.aligned _ (by simp)
  have first : canWrite a.b a.b.report 8 := ⟨by decide,al,.inr (.inr (.inl g.firstCount))⟩
  have last : canWrite a.b (a.b.report+8) 8 :=
    ⟨by decide,by rw [g.reportOffset];omega,.inr (.inr (.inl g.lastCount))⟩
  obtain ⟨r0,p1⟩ := one_store8 e h.pc (base := 23) (src := 24) (by decide +kernel)
    (inst364 s (e.controls _ h.pc.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ x a.b.report ptr lo 0 rfl (by change a.b.report + 0 = _;simp) first al
  let u := storeStep l.actualEntry 364 s (a.physical a.b.report) 8 ((x : Address).setWidth (8*8))
  change At (a := a) l u 368 s at p1
  have ptr1 : HasWord u 23 a.b.report := ptr.storeKeep
  obtain ⟨r1,p2⟩ := one_store8 e p1 (base := 23) (src := 22) (by decide +kernel)
    (inst368 u (e.controls _ p1.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ y (a.b.report+8) ptr1 hi.storeKeep 8 rfl rfl last last.2.1
  let v := storeStep l.actualEntry 368 u (a.physical (a.b.report+8)) 8 ((y : Address).setWidth (8*8))
  change At (a := a) l v 372 s at p2
  have m1 : bytes a u = written (bytes a s) a.b.report x :=
    slot_store (off := 364) e ⟨first,subvalid g.counts g.firstCount⟩
  have m2 : bytes a v = reported a.b (bytes a s) x y := by
    rw [reported,← m1]
    exact slot_store (off := 368) e ⟨last,subvalid g.counts g.lastCount⟩
  have sp : HasWord v 2 (a.b.fp .linuxRV) := h.sp.storeKeep.storeKeep
  have res : HasWord v 10 0 := status.storeKeep.storeKeep
  have top := sp
  obtain ⟨jmp,done⟩ := one_jal e p2 (dest := 392) (by decide +kernel)
    (inst372 v (e.controls _ p2.frame).2.1) 20 rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  let t := jumpStep l.actualEntry 372 v (address l.actualEntry 392)
  have path0 := r0.path
  have path1 := r1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 364,fetchWidth (address l.actualEntry 364) 364,
    [(.write,reg s .x23,8)]⟩] s u at path0
  change Path engine .linuxRV a.b [⟨address l.actualEntry 368,fetchWidth (address l.actualEntry 368) 368,
    [(.write,reg u .x23+8,8)]⟩] u v at path1
  rw [reg23 ptr] at path0
  rw [reg23 ptr1] at path1
  have path : Path engine .linuxRV a.b (reportLog a.b) s t := by
    rw [reportLog,e.located.entry]
    exact path0.append (path1.append jmp.path)
  exact ⟨t,.block path (reportScope e),⟨done.reset,jump_keeps top (by decide) (by decide),
    h.bank.report g (savedBounds a) m2⟩,jump_keeps res (by decide) (by decide),m2⟩

end Quic.StreamFrame.RISCV64
