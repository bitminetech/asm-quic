import Proofs.QuicOnStreamResetARM64Return

namespace Quic.OnStreamReset.ARM64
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
  (lr.writeReg64 .sp (c.d.base + 48)).advancePC

def finish (t : State) := (restore c t).setPC c.d.ret
def ending : List Obs := [(c.d.entry+64,some (c.d.base,16),none),(c.d.entry+68,none,none)]

theorem exitRun (h : Back c t es) (r : Returning c t s) :
    Route c s (ending c) (finish c s) ∧ ABI c (finish c s) := by
  have abi : Lookup.ARM64.ABI (invoked c) t := h.run.abi
  have sp : s.sp = c.d.base := r.sp.trans abi.2.2.1
  have f := r.kept
  have left := f.readable _ _ (c.read c.d.stack (by simp) _ _
    (c.loans.localRead (i := 0) (n := 8) (by cases os <;> decide)))
  simp [atByte] at left
  have right : s.mem.canRead (c.d.base+8) 8 = true :=
    f.readable _ _ (c.read c.d.stack (by simp) _ _ (c.loans.localRead (i := 8) (by cases os <;> decide)))
  have fp := r.fp
  have lr := r.lr
  have a : Route c s [(c.d.entry+64,some (c.d.base,16),none)] (restore c s) := by
    refine tick (i := 16) (op := .ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 48))
      (by decide) r.pc r.live f (by decide +kernel) ?_ ?_ ?_ (fun _ _ bad => by cases bad)
    · change (s.pc,some (s.sp,16),none) = (_ : Obs)
      rw [r.pc,sp]
    · have align : s.spAligned = true := spAligned_of_mod s (sp.symm ▸ stackAligned c)
      change (if !s.spAligned then _ else _) = _
      rw [align]
      change (if !(s.mem.canRead s.sp 8 && s.mem.canRead (s.sp+8) 8) then _ else _) = _
      rw [sp,left,right]
      change ((((s.writeReg64 (.gpr 29) (s.mem.read64 s.sp)).writeReg64 .lr
        (s.mem.read64 (s.sp+8))).writeReg64 .sp (s.sp+48)).advancePC) = _
      rw [sp,fp,lr];rfl
    · intro x w e
      cases e
      left
      simpa [atByte] using c.loans.localRead (i := 0) (n := 16) (by cases os <;> decide)
  have b : Route c (restore c s) [(c.d.entry+68,none,none)] (finish c s) := by
    have pc : (restore c s).pc = c.d.entry+68 := by
      change s.pc+4 = _;rw [r.pc,BitVec.add_assoc];rfl
    exact quiet (i := 17) (op := .ret .lr) (by decide) pc r.live f (by decide +kernel) rfl rfl
  refine ⟨.cons a b,r.live,rfl,c.sp.symm,r.vectors.trans abi.2.2.2.1,?_⟩
  intro i hi
  by_cases link : i = 30#5
  · subst i;exact c.link.symm
  have same : s.regs.read i = (launch c).regs.read i :=
    (r.regs i hi link).trans (abi.2.2.2.2 i hi)
  by_cases frame : i = 29#5
  · subst i;rfl
  simp [finish,restore,launch,handleArg,outArg,spill,stateArg,eventArg,parked,baseArg,
    start,set,State.setPC,State.advancePC,State.writeReg64,State.setMem,RegFile.read,RegFile.write,
    link,frame,show i ≠ 0#5 by bv_omega,show i ≠ 1#5 by bv_omega,show i ≠ 2#5 by bv_omega,
    show i ≠ 9#5 by bv_omega] at same ⊢
  exact same

end Quic.OnStreamReset.ARM64
