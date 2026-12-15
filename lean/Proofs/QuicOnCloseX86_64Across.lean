import Proofs.QuicOnCloseX86_64Skip
import Expected.QuicOnCloseX86_64World
import Proofs.QuicOnCloseSites

namespace Quic.OnClose.X86_64
open X86
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : Cpu} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.X86_64 (MemoryFrame)

set_option linter.unusedSimpArgs false
variable (c)

theorem timerEq : Quic.ConnClose.X86_64.timerBase c.d.close.base = c.d.close.timer := by
  unfold Quic.ConnClose.X86_64.timerBase ConnClose.Linked.Load.base ConnClose.Linked.Load.timer
  rw [c.d.installation]
  rw [BitVec.add_assoc,BitVec.add_comm c.d.close.slide,← BitVec.add_assoc]
  cases os <;> rfl

theorem ptoEq : Quic.CloseTimer.X86_64.ptoBase c.d.close.timer = c.d.close.pto := by
  unfold Quic.CloseTimer.X86_64.ptoBase ConnClose.Linked.Load.timer ConnClose.Linked.Load.pto
  rw [c.d.installation]
  rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.add_comm c.d.close.slide,← BitVec.add_assoc]
  cases os <;> rfl

theorem spEq : c.d.closeSP = c.d.d.b.low+16 := by
  unfold Data.closeSP;rw [show os.profile.stack = 8 by cases os <;> rfl];exact stackArg c

theorem bottom : c.d.closeSP - 48 = c.d.closeStack.base := by
  change c.d.base - BitVec.ofNat 64 os.profile.stack - 48 =
    c.d.base - BitVec.ofNat 64 (48 + os.profile.stack)
  rw [BitVec.ofNat_add];bv_omega

theorem imageAcross {a : Address} {xs : List UInt8}
    (f : Kept c s) (grant : Text c.d a xs.length)
    (src : (List.range xs.length).map (fun i => UInt8.ofBitVec (c.s.mem.read (atByte a i))) = xs) :
    (List.range xs.length).map (fun i => UInt8.ofBitVec (s.mem.read (atByte a i))) = xs := by
  refine Eq.trans ?_ src
  apply List.map_congr_left
  intro i hi
  exact congrArg UInt8.ofBitVec (f _ (grant.protectedByte c.loans i (List.mem_range.mp hi)))

theorem spFacts : 48 ≤ c.d.closeSP.toNat ∧ c.d.closeSP.toNat+8 ≤ 2^64 ∧
    c.d.closeSP.toNat % 16 = 8 := by
  have enough := c.loans.enough
  have fit := c.loans.stack
  have pos := c.loans.baseNat
  have al := c.d.d.valid.aligned.2.2
  have sz : (c.d.d.b.stack os.profile).size = 24 := by cases os <;> rfl
  have width : os.profile.stack = 8 := by cases os <;> rfl
  simp only [Data.stack,sz,closeDepth,width] at enough fit pos al
  rw [spEq,show (c.d.d.b.low+16).toNat = c.d.d.b.low.toNat+16 from disp (n := 16) (by omega)]
  omega

theorem returnCanon : canonical c.d.close.returnPC = true := by
  rw [closeResume]
  exact callerCanon c (member (r := c.d.code) (i := 88)
    (c.loans.text c.d.code (by simp [Data.texts])).1 (by rw [width];decide))

end Quic.OnClose.X86_64
