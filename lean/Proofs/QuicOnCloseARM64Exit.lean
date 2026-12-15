import Proofs.QuicOnCloseARM64Forward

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

open Quic.StreamDropRx.ARM64 (MemoryFrame spAligned_of_mod)
open Quic.Lookup.ARM64 (reg)
set_option linter.unusedSimpArgs false
theorem endTick {i : Nat} {op : Instr} {e : Obs} (hi : i < words.length)
    (pc : s.pc = address c.d.entry i) (live : s.status = .Running)
    (f : HasImage c.d.entry s.mem) (decoded : instruction i = op) (obs : observe s op = e)
    (step : (program c.d.entry).evalInst op s = t)
    (rd : ∀ a w, e.2.1 = some (a,w) → access c.d c.d.stack a w)
    (wr : ∀ a w, e.2.2 = some (a,w) → access c.d c.d.frame a w) :
    Route c s [e] t := by
  subst e t op
  refine .one ?_ live ?_ rd wr
  · rw [pc]
    have width : words.length = 28 := rfl
    exact member (r := c.d.code) (i := 4*i) (c.loans.text c.d.code (by simp [Data.texts])).1
      (by rw [codeWidth];omega)
  · rw [pc]
    exact fetchAt f ⟨i,hi⟩

theorem endQuiet {i : Nat} {op : Instr} (hi : i < words.length)
    (pc : s.pc = address c.d.entry i) (live : s.status = .Running)
    (f : HasImage c.d.entry s.mem) (decoded : instruction i = op)
    (idle : observe s op = (s.pc,none,none))
    (step : (program c.d.entry).evalInst op s = t) :
    Route c s [(address c.d.entry i,none,none)] t :=
  endTick hi pc live f decoded (idle.trans (by rw [pc])) step
    (fun _ _ h => by cases h) (fun _ _ h => by cases h)

variable (c)
structure Returning (s : State) : Prop where
  image : HasImage c.d.entry s.mem
  live : s.status = .Running
  pc : s.pc = c.d.entry+104
  sp : s.sp = c.d.base
  can : s.mem.canRead c.d.base 8 = true ∧ s.mem.canRead (c.d.base+8) 8 = true
  fp : s.mem.read64 c.d.base = reg c.s 29
  link : s.mem.read64 (c.d.base+8) = c.d.ret
  vectors : s.vregs = c.s.vregs
  regs : ∀ i : BitVec 5, 18 ≤ i.toNat → i.toNat < 29 → s.regs.read i = c.s.regs.read i
  result : reg s 0 = 0

def restore (t : State) :=
  let fp := t.writeReg64 (.gpr 29) (reg c.s 29)
  let lr := fp.writeReg64 .lr c.d.ret
  (lr.writeReg64 .sp (c.d.base + 48)).advancePC

def finish (t : State) := (restore c t).setPC c.d.ret
def ending : List Obs := [(c.d.entry+104,some (c.d.base,16),none),(c.d.entry+108,none,none)]

theorem exitRun (r : Returning c s) :
    Route c s (ending c) (finish c s) ∧ ABI c (finish c s) := by
  have sp := r.sp
  have f := r.image
  have fp := r.fp
  have lr := r.link
  obtain ⟨left,right⟩ := r.can
  have a : Route c s [(c.d.entry+104,some (c.d.base,16),none)] (restore c s) := by
    refine endTick (i := 26) (op := .ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 48))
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
  have b : Route c (restore c s) [(c.d.entry+108,none,none)] (finish c s) := by
    have pc : (restore c s).pc = c.d.entry+108 := by
      change s.pc+4 = _;rw [r.pc,BitVec.add_assoc];rfl
    exact endQuiet (i := 27) (op := .ret .lr) (by decide) pc r.live f (by decide +kernel) rfl rfl
  refine ⟨.cons a b,r.live,rfl,c.sp.symm,r.vectors,?_⟩
  intro i hi bound
  by_cases link : i = 30#5
  · subst i;exact c.link.symm
  by_cases frame : i = 29#5
  · subst i;rfl
  have same := r.regs i hi (by bv_omega)
  simp [finish,restore,State.setPC,State.advancePC,State.writeReg64,RegFile.read,RegFile.write,
    link,frame] at same ⊢
  exact same

end Quic.OnClose.ARM64
