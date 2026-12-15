import Proofs.QuicConnDeadlineARM64Merge
import Proofs.QuicConnDeadlineGrants
namespace Quic.ConnDeadline.ARM64
open Arm64
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 4800000
variable {os : OS} {s t u : State} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.ARM64 (MemoryFrame)
open Quic.Lookup.ARM64 (reg)


open Quic.StreamDropRx.ARM64 (spAligned_of_mod)
variable (c)
theorem stackRead {i n : Nat} (fit : i+n ≤ 64) (pos : 0 < n := by decide) :
    c.d.readable (atByte c.d.base i) n := by
  have h : c.d.stack.size = 64 := by cases os <;> rfl
  exact .inr (.inr (portion c.loans.stackOk (i := i) (n := n) (by rwa [h]) pos).2)

theorem allow (h : Kept c s) {i : Nat} (fit : i+8 ≤ 64) :
    s.mem.canRead (atByte c.d.base i) 8 = true :=
  h.readable _ _ (c.read _ _ (.inl (stackRead c fit)))

def pair (s : State) (i j : BitVec 5) :=
  ((s.writeReg64 (.gpr i) (reg c.s i)).writeReg64 (.gpr j) (reg c.s j)).advancePC

def unwind (s : State) :=
  (((s.writeReg64 (.gpr 29) (reg c.s 29)).writeReg64 .lr c.d.ret).writeReg64 .sp (c.d.base+64)).advancePC

theorem reload21 (h : Kept c s) (pc : s.pc = c.d.entry+176) (live : s.status = .Running)
    (sp : s.sp = c.d.base) (lo : s.mem.read64 (c.d.base+32) = reg c.s 21)
    (hi : s.mem.read64 (c.d.base+40) = reg c.s 22) :
    Route c s [(c.d.entry+176,some (c.d.base+32,16),none)] (pair c s 21 22) := by
  have left : s.mem.canRead (c.d.base+32) 8 = true := allow c h (i := 32) (by decide)
  have right : s.mem.canRead (c.d.base+40) 8 = true := allow c h (i := 40) (by decide)
  refine tick (i := 44) (op := .ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32))
    (by decide) pc live h (by decide +kernel) ?_ ?_ ?_ (fun _ _ bad => by cases bad)
  · change (s.pc,some (s.sp+32,16),none) = (_ : Obs)
    rw [pc,sp]
  · have align : s.spAligned = true := spAligned_of_mod s (sp.symm ▸ stackAligned c)
    change (if !s.spAligned then _ else _) = _
    rw [align]
    change (if !(s.mem.canRead (s.sp+32) 8 && s.mem.canRead (s.sp+32+8) 8) then _ else _) = _
    have addr : c.d.base+32+8 = c.d.base+40 := by rw [BitVec.add_assoc];rfl
    rw [sp,addr,left,right]
    change (((s.writeReg64 (.gpr 21) (s.mem.read64 (s.sp+32))).writeReg64 (.gpr 22)
      (s.mem.read64 (s.sp+32+8))).advancePC) = _
    rw [sp,addr,lo,hi];rfl
  · intro x w e;cases e
    exact stackRead c (i := 32) (n := 16) (by decide)

theorem reload19 (h : Kept c s) (pc : s.pc = c.d.entry+180) (live : s.status = .Running)
    (sp : s.sp = c.d.base) (lo : s.mem.read64 (c.d.base+16) = reg c.s 19)
    (hi : s.mem.read64 (c.d.base+24) = reg c.s 20) :
    Route c s [(c.d.entry+180,some (c.d.base+16,16),none)] (pair c s 19 20) := by
  have left : s.mem.canRead (c.d.base+16) 8 = true := allow c h (i := 16) (by decide)
  have right : s.mem.canRead (c.d.base+24) 8 = true := allow c h (i := 24) (by decide)
  refine tick (i := 45) (op := .ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16))
    (by decide) pc live h (by decide +kernel) ?_ ?_ ?_ (fun _ _ bad => by cases bad)
  · change (s.pc,some (s.sp+16,16),none) = (_ : Obs)
    rw [pc,sp]
  · have align : s.spAligned = true := spAligned_of_mod s (sp.symm ▸ stackAligned c)
    change (if !s.spAligned then _ else _) = _
    rw [align]
    change (if !(s.mem.canRead (s.sp+16) 8 && s.mem.canRead (s.sp+16+8) 8) then _ else _) = _
    have addr : c.d.base+16+8 = c.d.base+24 := by rw [BitVec.add_assoc];rfl
    rw [sp,addr,left,right]
    change (((s.writeReg64 (.gpr 19) (s.mem.read64 (s.sp+16))).writeReg64 (.gpr 20)
      (s.mem.read64 (s.sp+16+8))).advancePC) = _
    rw [sp,addr,lo,hi];rfl
  · intro x w e;cases e
    exact stackRead c (i := 16) (n := 16) (by decide)

theorem reload29 (h : Kept c s) (pc : s.pc = c.d.entry+184) (live : s.status = .Running)
    (sp : s.sp = c.d.base) (lo : s.mem.read64 c.d.base = reg c.s 29)
    (hi : s.mem.read64 (c.d.base+8) = c.d.ret) :
    Route c s [(c.d.entry+184,some (c.d.base,16),none)] (unwind c s) := by
  have left : s.mem.canRead c.d.base 8 = true := by simpa [atByte] using allow c h (i := 0) (by decide)
  have right : s.mem.canRead (c.d.base+8) 8 = true := allow c h (i := 8) (by decide)
  refine tick (i := 46) (op := .ldp .W64 false (.gpr 29) (.lr) (.PostIndex .sp 64))
    (by decide) pc live h (by decide +kernel) ?_ ?_ ?_ (fun _ _ bad => by cases bad)
  · change (s.pc,some (s.sp,16),none) = (_ : Obs)
    rw [pc,sp]
  · have align : s.spAligned = true := spAligned_of_mod s (sp.symm ▸ stackAligned c)
    change (if !s.spAligned then _ else _) = _
    rw [align]
    change (if !(s.mem.canRead (s.sp) 8 && s.mem.canRead (s.sp+8) 8) then _ else _) = _
    rw [sp,left,right]
    change ((((s.writeReg64 (.gpr 29) (s.mem.read64 (s.sp))).writeReg64 (.lr)
      (s.mem.read64 (s.sp+8))).writeReg64 .sp (s.sp+64)).advancePC) = _
    rw [sp,lo,hi];rfl
  · intro x w e;cases e
    simpa [atByte] using stackRead c (i := 0) (n := 16) (by decide)


theorem exitRun {value : Address} (k : Back c s (c.d.entry+176) value) :
    ∃ t, Route c s (block c.d.toArgs 11) t ∧ ABI c t ∧ Frame c t ∧
      reg t 0 = 0 ∧ t.mem.read64 c.d.wake = value := by
  let a := pair c s 21 22
  let b := pair c a 19 20
  let d := unwind c b
  let t := d.setPC c.d.ret
  have pa : a.pc = c.d.entry+180 := by change s.pc+4 = _;rw [k.pc,BitVec.add_assoc];rfl
  have pb : b.pc = c.d.entry+184 := by change a.pc+4 = _;rw [pa,BitVec.add_assoc];rfl
  have pd : d.pc = c.d.entry+188 := by change b.pc+4 = _;rw [pb,BitVec.add_assoc];rfl
  have fp : b.mem.read64 c.d.base = reg c.s 29 := by simpa using k.saved29
  have x := reload21 c k.mem k.pc k.live k.sp k.saved21 k.saved22
  have y := reload19 c (s := a) k.mem pa k.live k.sp k.saved19 k.saved20
  have z := reload29 c (s := b) k.mem pb k.live k.sp fp k.saved30
  have w : Route c d [(c.d.entry+188,none,none)] t :=
    quiet (i := 47) (op := .ret .lr) (by decide) pd k.live k.mem (by decide +kernel) rfl rfl
  refine ⟨t,.cons x (.cons y (.cons z w)),⟨k.live,rfl,c.sp.symm,k.vector,?_⟩,
    ⟨k.mem.outside,k.mem.perm⟩,k.zero,k.current⟩
  intro i hi
  by_cases link : i = 30#5
  · subst i;exact c.link.symm
  by_cases frame : i = 29#5
  · subst i;rfl
  by_cases h22 : i = 22#5
  · subst i;rfl
  by_cases h21 : i = 21#5
  · subst i;rfl
  by_cases h20 : i = 20#5
  · subst i;rfl
  by_cases h19 : i = 19#5
  · subst i;rfl
  by_cases h18 : i = 18#5
  · subst i;exact k.saved18
  simp [t,d,b,a,unwind,pair,State.setPC,State.advancePC,State.writeReg64,RegFile.read,RegFile.write,
    link,frame,h22,h21,h20,h19]
  exact k.high i (by bv_omega) frame link

end Quic.ConnDeadline.ARM64
