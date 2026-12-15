import Proofs.QuicCheckEventARM64Enter

namespace Quic.CheckEvent.ARM64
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
open Quic.Lookup.ARM64 (header reg)


set_option linter.unusedSimpArgs false

structure Returning (c : Call os) (v : Address) (s : State) : Prop where
  kept : Kept c s
  running : s.status = .Running
  sp : s.sp = c.d.a.sp-16
  vec : s.vregs = c.s.vregs
  saved : ∀ i : BitVec 5, 18 ≤ i.toNat → i.toNat < 29 → s.regs.read i = c.s.regs.read i
  fp : s.mem.read64 (c.d.a.sp-16) = reg c.s 29
  lr : s.mem.read64 (c.d.a.sp-8) = c.d.a.ret
  zero : reg s 0 = 0
  value : s.mem.read64 c.d.a.output = v

variable {v : Address}

open Quic.StreamDropRx.ARM64 (spAligned_of_mod)

def restore (c : Call os) (s : State) :=
  let fp := s.writeReg64 (.gpr 29) (reg c.s 29)
  let lr := fp.writeReg64 .lr c.d.a.ret
  (lr.writeReg64 .sp (base c + 16)).advancePC

def finish (c : Call os) (s : State) := (restore c s).setPC c.d.a.ret

theorem exitRun (h : Returning c v s) (pc : s.pc = atByte c.d.a.entry 292) :
    ∃ t, Route c s [load c.d.a 292 (c.d.a.sp-16) 16,ev c.d.a 296] t ∧ Finished (model os) c t v := by
  have sp : s.sp = base c := h.sp
  have fp : s.mem.read64 (base c) = reg c.s 29 := h.fp
  have lr : s.mem.read64 (base c+8) = c.d.a.ret := by
    rw [show base c+8 = c.d.a.sp-8 by unfold base;bv_omega];exact h.lr
  have left : s.mem.canRead (base c) 8 = true :=
    h.kept.readable _ _ (c.read _ _ (.inr ⟨0,by decide,by decide,by simp [base,atByte]⟩))
  have right : s.mem.canRead (base c+8) 8 = true :=
    h.kept.readable _ _ (c.read _ _ (.inr ⟨8,by decide,by decide,rfl⟩))
  have a : Route c s [load c.d.a 292 (c.d.a.sp-16) 16] (restore c s) := by
    refine tick (i := 73) (op := .ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 16))
      (by decide) pc h.running h.kept rfl ?_ ?_ ?_ (fun _ _ bad => by cases bad)
    · change (s.pc,some (s.sp,16),none) = (_ : Obs)
      rw [pc,h.sp];rfl
    · have al : s.spAligned = true := by
        apply spAligned_of_mod
        rw [h.sp,frameBase c.d]
        have := c.d.stack.1
        have := alignedSP c
        omega
      change (if !s.spAligned then _ else _) = _
      rw [al]
      change (if !(s.mem.canRead s.sp 8 && s.mem.canRead (s.sp+8) 8) then _ else _) = _
      rw [sp,left,right]
      change ((((s.writeReg64 (.gpr 29) (s.mem.read64 s.sp)).writeReg64 .lr
        (s.mem.read64 (s.sp+8))).writeReg64 .sp (s.sp+16)).advancePC) = _
      rw [sp,fp,lr];rfl
    · intro x w e
      cases e
      exact .inr ⟨0,by decide,by decide,by simp [atByte]⟩
  have b : Route c (restore c s) [ev c.d.a 296] (finish c s) := by
    have here : (restore c s).pc = atByte c.d.a.entry 296 := by
      change s.pc+4 = _;rw [pc,atByte,BitVec.add_assoc];rfl
    exact quiet (i := 74) (op := .ret .lr) (by decide) here h.running h.kept rfl rfl rfl
  have height : (finish c s).sp = c.s.sp := by
    change c.d.a.sp-16+16 = _
    rw [c.sp];bv_omega
  have f : Frame c (finish c s) :=
    ⟨fun x a b => h.kept.outside _ (fun bad => bad.elim a b),h.kept.perm⟩
  refine ⟨_,a.append b,⟨h.running,rfl,height,h.vec,?_⟩,f,rfl,
    congrArg some h.zero,h.value⟩
  intro i hi bound
  by_cases link : i = 30#5
  · subst i;exact c.link.symm
  by_cases frame : i = 29#5
  · subst i;rfl
  have same := h.saved i hi (by bv_omega)
  simp [finish,restore,State.setPC,State.advancePC,State.writeReg64,RegFile.read,RegFile.write,
    link,frame] at same ⊢
  exact same

end Quic.CheckEvent.ARM64
