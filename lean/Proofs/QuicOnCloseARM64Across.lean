import Proofs.QuicOnCloseARM64Skip
import Expected.QuicOnCloseARM64World
import Proofs.QuicOnCloseSites

namespace Quic.OnClose.ARM64
open Arm64
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : State} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.ARM64 (MemoryFrame)
open Quic.Lookup.ARM64 (reg)
set_option linter.unusedSimpArgs false
variable (c)

theorem timerEq : Quic.ConnClose.ARM64.timerBase c.d.close.base = c.d.close.timer := by
  unfold Quic.ConnClose.ARM64.timerBase ConnClose.Linked.Load.base ConnClose.Linked.Load.timer
  rw [c.d.installation]
  rw [BitVec.add_assoc,BitVec.add_comm c.d.close.slide,← BitVec.add_assoc]
  cases os <;> rfl

theorem ptoEq : Quic.CloseTimer.ARM64.ptoBase c.d.close.timer = c.d.close.pto := by
  unfold Quic.CloseTimer.ARM64.ptoBase ConnClose.Linked.Load.timer ConnClose.Linked.Load.pto
  rw [c.d.installation]
  rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.add_comm c.d.close.slide,← BitVec.add_assoc]
  cases os <;> rfl

theorem spEq : c.d.closeSP = c.d.base := by
  cases os <;> exact BitVec.sub_zero _

theorem bottom : c.d.closeSP - 48 = c.d.closeStack.base := by
  change c.d.base - BitVec.ofNat 64 os.profile.stack - 48 =
    c.d.base - BitVec.ofNat 64 (48 + os.profile.stack)
  rw [BitVec.ofNat_add];bv_omega

theorem imageAcross {a : Address} {xs : List (BitVec 32)}
    (f : Kept c s) (grant : Text c.d a (4 * xs.length))
    (src : ∀ i : Fin xs.length, let b := atByte a (4*i.val)
      b.toNat % 4 = 0 ∧ c.s.mem.canExec b 4 = true ∧ c.s.mem.read32 b = xs[i.val]) :
    ∀ i : Fin xs.length, let b := atByte a (4*i.val)
      b.toNat % 4 = 0 ∧ s.mem.canExec b 4 = true ∧ s.mem.read32 b = xs[i.val] := by
  intro i
  obtain ⟨al,ex,word⟩ := src i
  refine ⟨al,(f.executable _ _).trans ex,?_⟩
  rw [← word,f.read32]
  intro j hj
  unfold atByte
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact grant.protectedByte c.loans (4*i.val+j) (by omega)

theorem resumeAlign : c.d.close.returnPC.toNat % 4 = 0 := by
  rw [closeResume]
  have h := (c.code ⟨26,by decide⟩).1
  exact h

end Quic.OnClose.ARM64
