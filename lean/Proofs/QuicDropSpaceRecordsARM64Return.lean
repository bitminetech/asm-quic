import Proofs.QuicDropSpaceRecordsARM64Restore

namespace Quic.DropSpaceRecords.ARM64
open Arm64 Registered
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t : State} {m : Memory} {i : Nat} {d : Bytes}

structure Done (c : Call os) (d : Bytes) (t : State) : Prop where
  memory : Context c d 12 t.mem
  abi : ABI c.s t
  pc : t.pc = c.a.b.ret
  status : reg t 0 = 0
  reserved : t.regs.read 31 = c.s.regs.read 31

theorem ambientBack (s t : State) (stable : ambient t = ambient s) (sp : t.sp = s.sp) :
    Quic.RecordAt.ARM64.ambient t = Quic.RecordAt.ARM64.ambient s := by
  have eq := congrArg (fun u : State => {u with sp := s.sp}) stable
  simpa only [ambient,Quic.RecordAt.ARM64.ambient,sp] using eq

theorem finishReturn (h : Live c d s) (pc : s.pc = addr c.a.b.base 55) :
    ∃ t, Route c.a.b s (restore c.a.b) t ∧ Done c d t := by
  let b := c.a.b
  let s56 := (set s 0 0).setPC (addr b.base 56)
  have e55 : Route b s [.fetch (addr b.base 55)] s56 := by
    refine tick (n := 55) (i := .moveWide .W64 .MOVZ (.gpr 0) 0 0)
      (by decide) h.mem.permits.image h.running pc (by decide +kernel) rfl ?_
    exact advanceEq (s := set s 0 0) (b := b) (n := 55) pc
  have h56 : Live c d s56 := ⟨h.mem,h.sp,h.running,h.fixed,h.x18⟩
  let s57 := (recover c s56 10).setPC (addr b.base 57)
  have e56 := restoreAt h56 56 10 (by decide) (by decide) rfl (by decide +kernel)
  have h57 : Live c d s57 := ⟨h.mem,h.sp,h.running,h.fixed,h.x18⟩
  let s58 := (recover c s57 8).setPC (addr b.base 58)
  have e57 := restoreAt h57 57 8 (by decide) (by decide) rfl (by decide +kernel)
  have h58 : Live c d s58 := ⟨h.mem,h.sp,h.running,h.fixed,h.x18⟩
  let s59 := (recover c s58 6).setPC (addr b.base 59)
  have e58 := restoreAt h58 58 6 (by decide) (by decide) rfl (by decide +kernel)
  have h59 : Live c d s59 := ⟨h.mem,h.sp,h.running,h.fixed,h.x18⟩
  let s60 := (recover c s59 4).setPC (addr b.base 60)
  have e59 := restoreAt h59 59 4 (by decide) (by decide) rfl (by decide +kernel)
  have h60 : Live c d s60 := ⟨h.mem,h.sp,h.running,h.fixed,h.x18⟩
  let s61 := (recover c s60 2).setPC (addr b.base 61)
  have e60 := restoreAt h60 60 2 (by decide) (by decide) rfl (by decide +kernel)
  have h61 : Live c d s61 := ⟨h.mem,h.sp,h.running,h.fixed,h.x18⟩
  have e61 := finalLoad h61 rfl
  let s62 := ((recover c s61 0).writeReg64 .sp c.s.sp).setPC (addr b.base 62)
  let t := s62.setPC (reg c.s 30)
  have e62 : Route b s62 [.fetch (addr b.base 62)] t :=
    tick (s := s62) (n := 62) (i := .ret (.gpr 30)) (by decide)
      h.mem.permits.image h.running rfl (by decide +kernel) rfl rfl
  refine ⟨t,e55.append (e56.append (e57.append (e58.append (e59.append (e60.append (e61.append (e62))))))),h.mem,⟨h.running,ambientBack _ _ h.fixed rfl,?_⟩,c.link,rfl,h.x18.2⟩
  intro r lo hi
  have vals : r = 18#5 ∨ r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 24#5 ∨ r = 25#5 ∨ r = 26#5 ∨ r = 27#5 ∨ r = 28#5 ∨ r = 29#5 ∨ r = 30#5 := by bv_omega
  rcases vals with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h.x18.1
  all_goals rfl

end Quic.DropSpaceRecords.ARM64
