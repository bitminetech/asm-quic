import Proofs.QuicHpCoreRISCV64Header
noncomputable section
namespace Quic.HpCore.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.HpCore.Registered
open Quic.HkdfExtract (atByte within Stack Delta inside plus)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}




def launchLog (base : Address) (s : RAMMachine) :=
  counterLog base s ++ (headerLog base s ++
    [quiet base 66,quiet base 68,quiet base 70,quiet base 72])

structure Issued (p : Placement) (base : Address) (s t : RAMMachine) : Prop where
  pc : t.regs.get? .PC = some (childPC base)
  ret : t.regs.get? .x1 = some (offset base 76)
  frame : Frame s t (writes p s)
  sp : HasWord t 2 (stack s)
  keyPtr : HasWord t 10 (key s)
  samplePtr : HasWord t 11 (slot s 24)
  input : HasWord t 12 (slot s 14)
  output : HasWord t 13 (slot s 19)
  maskPtr : HasWord t 18 (mask s)
  memory : Local p s t
  saved : Recorded p s t (headerWords p s)

theorem afterCall (h : Local p s t) (x y : Address) : Local p s (called t x y) :=
  ⟨initializedCall h.init,h.slots,h.same⟩

theorem recordedCall {words} (h : Recorded p s t words) (x y : Address) :
    Recorded p s (called t x y) words := h

theorem launch (e : Entry p base s perm) :
    ∃ t, Path base s (launchLog base s) t ∧ Issued p base s t := by
  obtain ⟨u,front,h⟩ := stageSample e
  obtain ⟨v,mid,f⟩ := stageHeader e h
  obtain ⟨p66,a⟩ := f.atPC.addi e f.sp (.inr (valid 2 (by decide))) 11 (valid 11 (by decide)) 192 site66
  have g := f.update a (by decide) (by decide) (by decide)
  obtain ⟨p68,b⟩ := g.atPC.addi e g.sp (.inr (valid 2 (by decide))) 12 (valid 12 (by decide)) 112 site68
  have j := g.update b (by decide) (by decide) (by decide)
  obtain ⟨p70,c⟩ := j.atPC.addi e j.sp (.inr (valid 2 (by decide))) 13 (valid 13 (by decide)) 152 site70
  have l := j.update c (by decide) (by decide) (by decide)
  have dest : offset base 72 + (63624 : BitVec 21).signExtend 64 = childPC base := by
    unfold offset;rw [BitVec.add_assoc];rfl
  obtain ⟨p72,pos,ret,frame⟩ := l.atPC.call e 63624 site72 dest (childAligned e)
  exact ⟨_,front.trans (mid.trans (p66.trans (p68.trans (p70.trans p72)))),pos,ret,frame,
    l.sp.call (by decide),l.keyPtr.call (by decide),
    (carried c (carried b (written a (by decide)) (by decide)) (by decide)).call (by decide),
    (carried c (written b (by decide)) (by decide)).call (by decide),
    (written c (by decide)).call (by decide),l.maskPtr.call (by decide),
    afterCall l.memory _ _,recordedCall l.saved _ _⟩

#print axioms launch

end Quic.HpCore.RISCV64
