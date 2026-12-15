import Proofs.QuicStreamCloseARM64Return

namespace Quic.StreamClose.ARM64
open Arm64
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : State} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.ARM64 (MemoryFrame spAligned_of_mod)
open Quic.Lookup.ARM64 (reg)
set_option linter.unusedSimpArgs false
variable (c)

def restore (t : State) :=
  let fp := t.writeReg64 (.gpr 29) (reg c.s 29)
  let lr := fp.writeReg64 .lr c.d.ret
  (lr.writeReg64 .sp (c.d.base + 32)).advancePC

def finish (t : State) := (restore c t).setPC c.d.ret
def ending : List Obs := [(c.d.entry+56,some (c.d.base,16),none),(c.d.entry+60,none,none)]

theorem exitRun (h : Back c t es) (r : Returning c t s) :
    Route c s (ending c) (finish c s) ∧ ABI c (finish c s) := by
  have abi : Lookup.ARM64.ABI (invoked c) t := h.run.abi
  have sp : s.sp = c.d.base := r.sp.trans abi.2.2.1
  have f := Returning.kept c r h
  have left := f.readable _ _ (c.read c.d.stack (by simp) _ _
    (c.loans.localRead (i := 0) (n := 8) (by decide)))
  simp [atByte] at left
  have right : s.mem.canRead (c.d.base+8) 8 = true :=
    f.readable _ _ (c.read c.d.stack (by simp) _ _ (c.loans.localRead (i := 8) (by decide)))
  have fp : s.mem.read64 c.d.base = reg c.s 29 := by
    have e := savedAgain c r.changedMem (i := 0) (by decide)
    simp only [atByte,BitVec.add_zero] at e
    exact e.trans (reloaded c h).1
  have lr : s.mem.read64 (c.d.base+8) = c.d.ret :=
    (savedAgain c r.changedMem (i := 8) (by decide)).trans (reloaded c h).2.1
  have a : Route c s [(c.d.entry+56,some (c.d.base,16),none)] (restore c s) := by
    refine tick (i := 14) (op := .ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 32))
      (by decide) r.pc r.live f (by decide +kernel) ?_ ?_ ?_ (fun _ _ bad => by cases bad)
    · change (s.pc,some (s.sp,16),none) = (_ : Obs)
      rw [r.pc,sp]
    · have align : s.spAligned = true := spAligned_of_mod s (sp.symm ▸ stackAligned c)
      change (if !s.spAligned then _ else _) = _
      rw [align]
      change (if !(s.mem.canRead s.sp 8 && s.mem.canRead (s.sp+8) 8) then _ else _) = _
      rw [sp,left,right]
      change ((((s.writeReg64 (.gpr 29) (s.mem.read64 s.sp)).writeReg64 .lr
        (s.mem.read64 (s.sp+8))).writeReg64 .sp (s.sp+32)).advancePC) = _
      rw [sp,fp,lr];rfl
    · intro x w e
      cases e
      left
      simpa [atByte] using c.loans.localRead (i := 0) (n := 16) (by decide)
  have b : Route c (restore c s) [(c.d.entry+60,none,none)] (finish c s) := by
    have pc : (restore c s).pc = c.d.entry+60 := by
      change s.pc+4 = _;rw [r.pc,BitVec.add_assoc];rfl
    exact quiet (i := 15) (op := .ret .lr) (by decide) pc r.live f (by decide +kernel) rfl rfl
  refine ⟨.cons a b,r.live,rfl,c.sp.symm,r.vectors.trans abi.2.2.2.1,?_⟩
  intro i hi
  have same : s.regs.read i = (launch c).regs.read i :=
    (r.regs i hi).trans (abi.2.2.2.2 i hi)
  by_cases link : i = 30#5
  · subst i;exact c.link.symm
  by_cases frame : i = 29#5
  · subst i;rfl
  simp [finish,restore,launch,handleArg,outArg,spill,stateArg,eventArg,baseArg,
    start,set,State.setPC,State.advancePC,State.writeReg64,State.setMem,RegFile.read,RegFile.write,
    link,frame,show i ≠ 0#5 by bv_omega,show i ≠ 1#5 by bv_omega,show i ≠ 2#5 by bv_omega,
    show i ≠ 9#5 by bv_omega] at same ⊢
  exact same

end Quic.StreamClose.ARM64
