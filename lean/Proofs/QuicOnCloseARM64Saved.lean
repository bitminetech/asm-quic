import Proofs.QuicOnCloseARM64Deliver
import Expected.QuicOnCloseARM64World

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

theorem savedAtCall (yes : c.d.active) {i : Nat} (small : i+8 ≤ 16) :
    (launchClose c t).mem.read64 (atByte c.d.base i) = t.mem.read64 (atByte c.d.base i) := by
  have mem : (written c t).mem = changed c t := by rw [changed,if_neg yes.1];rfl
  exact (untouched c (i := i) (j := 16) small (by decide) (written c t).mem 1).trans
    (savedAgain c mem (by omega))

theorem savedAfter (yes : c.d.active) (f : Closed c (launchClose c t) u) {i : Nat}
    (small : i+8 ≤ 16) :
    u.mem.read64 (atByte c.d.base i) = t.mem.read64 (atByte c.d.base i) := by
  have size : ownSize os.profile = 48 := by cases os <;> rfl
  exact (f.read64 _ (c.loans.savedLocal yes (by omega))).trans (savedAtCall c yes small)

theorem stillLoaded (yes : c.d.active) (r : Passed c s) (f : Closed c s t) :
    HasImage c.d.entry t.mem := by
  intro i
  obtain ⟨al,ex,w⟩ := callerImage r.kept i
  refine ⟨al,(f.executable _ _).trans ex,?_⟩
  rw [← w,f.read32]
  intro j hj
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have bound : i.val < 28 := i.isLt
  have size : c.d.code.size = 112 := by cases os <;> rfl
  have mem : c.d.code ∈ c.d.texts := by simp [Data.texts]
  exact c.loans.noDelta yes mem (member (c.loans.text _ mem).1 (i := 4*i.val+j) (by omega))

theorem registerAtCall (h : Back c t es) (i : BitVec 5) (lo : 18 ≤ i.toNat) (hi : i.toNat < 29) :
    (launchClose c t).regs.read i = c.s.regs.read i := by
  refine Eq.trans ?_ (highRegs c h i lo hi)
  simp [launchClose,forward,reasonArg,errorArg,requestArg,clockArg,slotArg,reasoned,localValue,
    written,marked,flags,gated,compared,lifecycle,found,set,tested,pair,
    State.setPC,State.setPState,State.advancePC,State.writeReg64,State.setMem,RegFile.read,RegFile.write,
    show i ≠ 0#5 by bv_omega,show i ≠ 1#5 by bv_omega,show i ≠ 2#5 by bv_omega,
    show i ≠ 3#5 by bv_omega,show i ≠ 9#5 by bv_omega,show i ≠ 10#5 by bv_omega,
    show i ≠ 11#5 by bv_omega,show i ≠ 30#5 by bv_omega]

end Quic.OnClose.ARM64
