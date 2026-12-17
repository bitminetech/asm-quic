import Proofs.QuicStreamFreeX86Restore
import Proofs.QuicStreamFreeX86Fetch
import Proofs.QuicStreamFreeX86Bound
import Proofs.QuicStreamAdvanceX86Memory
import Proofs.QuicStreamFreeFence

namespace Quic.StreamFree.X86_64

open X86
open Quic.Baseline Quic.StreamFree.Registered
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

variable {m : Bytes}

set_option maxRecDepth 50000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

open Quic.HeapFree.X86_64 (ambient preserved)

/-- The prefix of the spill area already consumed by POP is reflected in
    the corresponding registers. The remaining words still reside in memory. -/
structure Restoring (a : Invocation os) (s u : Cpu) (i pc : Nat) (sp : Address) : Prop where
  ready : At a u pc
  stack : u.regs.rsp = sp
  memory : u.mem = s.mem
  env : ambient u = ambient s
  status : u.regs.rax = 0
  kept : ∀ k < i, u.regs.get ([GPR.r15,.r14,.r13,.r12,.rbp,.rbx][k]!) = (saved a)[k]!

theorem begin_restore (e : Loaded load a) (c : Control a m s) (pc : s.rip = (buffers a).entry + 281)
    (zero : s.regs.rax = 0) :
    ∃ t, Runs a [⟨(buffers a).entry + 281,4,[]⟩] s t ∧
      Restoring a s t 0 285 ((buffers a).sp - 48) := by
  have atPC : At a s 281 := c.atPC pc
  have run := site71 e atPC
  refine ⟨op4883c448 s,?_,⟨⟨?_,c.live,c.frame⟩,?_,rfl,rfl,zero,by intro k h; omega⟩⟩
  · change Runs a [⟨s.rip,4,[]⟩] _ _ at run
    rw [pc] at run
    exact run
  · change s.rip + 4 = _
    rw [pc,BitVec.add_assoc]
    rfl
  · change s.regs.rsp + 72 = _
    rw [c.sp]
    unfold frameBase
    bv_omega

theorem pop_r15 (e : Loaded load a) (c : Control a m s) {u : Cpu}
    (h : Restoring a s u 0 285 ((buffers a).sp - 48)) :
    ∃ t, Runs a [⟨(buffers a).entry + 285, 2, [(.read,(buffers a).sp - 48,8)]⟩] u t ∧
      Restoring a s t 1 287 ((buffers a).sp - 40) := by
  have run := site72 e h.ready
  have read : u.mem.readSize .q u.regs.rsp = (saved a)[0]! := by
    rw [h.memory]
    apply restore_word e c _ (by simp [saved])
    rw [h.stack]
    unfold saveBase frameBase
    bv_omega
  refine ⟨op415f u,?_,⟨⟨?_,h.ready.live,h.ready.frame⟩,?_,h.memory,h.env,h.status,?_⟩⟩
  · change Runs a [⟨u.rip,2,[(.read,u.regs.rsp,8)]⟩] u _ at run
    rw [h.ready.pc,h.stack] at run
    exact run
  · change u.rip + 2 = _
    rw [h.ready.pc,BitVec.add_assoc]
    rfl
  · change u.regs.rsp + 8 = _
    rw [h.stack]
    bv_omega
  · intro k hk
    have cases : k = 0 := by omega
    rcases cases with rfl
    · exact read

theorem pop_r14 (e : Loaded load a) (c : Control a m s) {u : Cpu}
    (h : Restoring a s u 1 287 ((buffers a).sp - 40)) :
    ∃ t, Runs a [⟨(buffers a).entry + 287, 2, [(.read,(buffers a).sp - 40,8)]⟩] u t ∧
      Restoring a s t 2 289 ((buffers a).sp - 32) := by
  have run := site73 e h.ready
  have read : u.mem.readSize .q u.regs.rsp = (saved a)[1]! := by
    rw [h.memory]
    apply restore_word e c _ (by simp [saved])
    rw [h.stack]
    unfold saveBase frameBase
    bv_omega
  refine ⟨op415e u,?_,⟨⟨?_,h.ready.live,h.ready.frame⟩,?_,h.memory,h.env,h.status,?_⟩⟩
  · change Runs a [⟨u.rip,2,[(.read,u.regs.rsp,8)]⟩] u _ at run
    rw [h.ready.pc,h.stack] at run
    exact run
  · change u.rip + 2 = _
    rw [h.ready.pc,BitVec.add_assoc]
    rfl
  · change u.regs.rsp + 8 = _
    rw [h.stack]
    bv_omega
  · intro k hk
    have cases : k = 0 ∨ k = 1 := by omega
    rcases cases with rfl | rfl
    · exact h.kept 0 (by decide)
    · exact read

theorem pop_r13 (e : Loaded load a) (c : Control a m s) {u : Cpu}
    (h : Restoring a s u 2 289 ((buffers a).sp - 32)) :
    ∃ t, Runs a [⟨(buffers a).entry + 289, 2, [(.read,(buffers a).sp - 32,8)]⟩] u t ∧
      Restoring a s t 3 291 ((buffers a).sp - 24) := by
  have run := site74 e h.ready
  have read : u.mem.readSize .q u.regs.rsp = (saved a)[2]! := by
    rw [h.memory]
    apply restore_word e c _ (by simp [saved])
    rw [h.stack]
    unfold saveBase frameBase
    bv_omega
  refine ⟨op415d u,?_,⟨⟨?_,h.ready.live,h.ready.frame⟩,?_,h.memory,h.env,h.status,?_⟩⟩
  · change Runs a [⟨u.rip,2,[(.read,u.regs.rsp,8)]⟩] u _ at run
    rw [h.ready.pc,h.stack] at run
    exact run
  · change u.rip + 2 = _
    rw [h.ready.pc,BitVec.add_assoc]
    rfl
  · change u.regs.rsp + 8 = _
    rw [h.stack]
    bv_omega
  · intro k hk
    have cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases cases with rfl | rfl | rfl
    · exact h.kept 0 (by decide)
    · exact h.kept 1 (by decide)
    · exact read

theorem pop_r12 (e : Loaded load a) (c : Control a m s) {u : Cpu}
    (h : Restoring a s u 3 291 ((buffers a).sp - 24)) :
    ∃ t, Runs a [⟨(buffers a).entry + 291, 2, [(.read,(buffers a).sp - 24,8)]⟩] u t ∧
      Restoring a s t 4 293 ((buffers a).sp - 16) := by
  have run := site75 e h.ready
  have read : u.mem.readSize .q u.regs.rsp = (saved a)[3]! := by
    rw [h.memory]
    apply restore_word e c _ (by simp [saved])
    rw [h.stack]
    unfold saveBase frameBase
    bv_omega
  refine ⟨op415c u,?_,⟨⟨?_,h.ready.live,h.ready.frame⟩,?_,h.memory,h.env,h.status,?_⟩⟩
  · change Runs a [⟨u.rip,2,[(.read,u.regs.rsp,8)]⟩] u _ at run
    rw [h.ready.pc,h.stack] at run
    exact run
  · change u.rip + 2 = _
    rw [h.ready.pc,BitVec.add_assoc]
    rfl
  · change u.regs.rsp + 8 = _
    rw [h.stack]
    bv_omega
  · intro k hk
    have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases cases with rfl | rfl | rfl | rfl
    · exact h.kept 0 (by decide)
    · exact h.kept 1 (by decide)
    · exact h.kept 2 (by decide)
    · exact read

theorem pop_rbp (e : Loaded load a) (c : Control a m s) {u : Cpu}
    (h : Restoring a s u 4 293 ((buffers a).sp - 16)) :
    ∃ t, Runs a [⟨(buffers a).entry + 293, 1, [(.read,(buffers a).sp - 16,8)]⟩] u t ∧
      Restoring a s t 5 294 ((buffers a).sp - 8) := by
  have run := site76 e h.ready
  have read : u.mem.readSize .q u.regs.rsp = (saved a)[4]! := by
    rw [h.memory]
    apply restore_word e c _ (by simp [saved])
    rw [h.stack]
    unfold saveBase frameBase
    bv_omega
  refine ⟨op5d u,?_,⟨⟨?_,h.ready.live,h.ready.frame⟩,?_,h.memory,h.env,h.status,?_⟩⟩
  · change Runs a [⟨u.rip,1,[(.read,u.regs.rsp,8)]⟩] u _ at run
    rw [h.ready.pc,h.stack] at run
    exact run
  · change u.rip + 1 = _
    rw [h.ready.pc,BitVec.add_assoc]
    rfl
  · change u.regs.rsp + 8 = _
    rw [h.stack]
    bv_omega
  · intro k hk
    have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · exact h.kept 0 (by decide)
    · exact h.kept 1 (by decide)
    · exact h.kept 2 (by decide)
    · exact h.kept 3 (by decide)
    · exact read

theorem pop_rbx (e : Loaded load a) (c : Control a m s) {u : Cpu}
    (h : Restoring a s u 5 294 ((buffers a).sp - 8)) :
    ∃ t, Runs a [⟨(buffers a).entry + 294, 1, [(.read,(buffers a).sp - 8,8)]⟩] u t ∧
      Restoring a s t 6 295 ((buffers a).sp) := by
  have run := site77 e h.ready
  have read : u.mem.readSize .q u.regs.rsp = (saved a)[5]! := by
    rw [h.memory]
    apply restore_word e c _ (by simp [saved])
    rw [h.stack]
    unfold saveBase frameBase
    bv_omega
  refine ⟨op5b u,?_,⟨⟨?_,h.ready.live,h.ready.frame⟩,?_,h.memory,h.env,h.status,?_⟩⟩
  · change Runs a [⟨u.rip,1,[(.read,u.regs.rsp,8)]⟩] u _ at run
    rw [h.ready.pc,h.stack] at run
    exact run
  · change u.rip + 1 = _
    rw [h.ready.pc,BitVec.add_assoc]
    rfl
  · change u.regs.rsp + 8 = _
    rw [h.stack]
    bv_omega
  · intro k hk
    have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h.kept 0 (by decide)
    · exact h.kept 1 (by decide)
    · exact h.kept 2 (by decide)
    · exact h.kept 3 (by decide)
    · exact h.kept 4 (by decide)
    · exact read

theorem finish_restore (e : Loaded load a) (c : Control a m s) {u : Cpu}
    (h : Restoring a s u 6 295 (buffers a).sp) :
    ∃ t, Runs a [⟨(buffers a).entry + 295,1,[(.read,(buffers a).sp,8)]⟩] u t ∧ Done a m t := by
  have ret : u.mem.readSize .q u.regs.rsp = (buffers a).ret := by
    rw [h.stack]
    exact caller_return e h.ready.frame
  have run := site78 e h.ready (by rw [ret,e.returning]; exact e.canonicalReturn)
  have regs : ∀ j, preserved j → (opc3 u).regs.get j = a.initial.regs.get j := by
    intro j keep
    rcases keep with rfl|rfl|rfl|rfl|rfl|rfl
    · exact h.kept 5 (by decide)
    · exact h.kept 4 (by decide)
    · exact h.kept 3 (by decide)
    · exact h.kept 2 (by decide)
    · exact h.kept 1 (by decide)
    · exact h.kept 0 (by decide)
  change Runs a [⟨u.rip,1,[(.read,u.regs.rsp,8)]⟩] u _ at run
  rw [h.ready.pc,h.stack] at run
  have result : Done a m (opc3 u) := by
    exact restored e c h.memory (h.ready.live.trans c.live.symm) ret h.status
      (congrArg (· + 8) h.stack) h.env regs
  exact ⟨opc3 u,run,result⟩

theorem restore_exit (e : Loaded load a) (c : Control a m s) (pc : s.rip = (buffers a).entry + 281)
    (zero : s.regs.rax = 0) :
    ∃ t, Runs a ((epilogue (buffers a) a.input.layout).drop 2) s t ∧ Done a m t := by
  obtain ⟨u72,r71,h72⟩ := begin_restore e c pc zero
  obtain ⟨u73,r72,h73⟩ := pop_r15 e c h72
  obtain ⟨u74,r73,h74⟩ := pop_r14 e c h73
  obtain ⟨u75,r74,h75⟩ := pop_r13 e c h74
  obtain ⟨u76,r75,h76⟩ := pop_r12 e c h75
  obtain ⟨u77,r76,h77⟩ := pop_rbp e c h76
  obtain ⟨u78,r77,h78⟩ := pop_rbx e c h77
  obtain ⟨u79,r78,h79⟩ := finish_restore e c h78
  exact ⟨u79,(((((((r71.append r72).append r73).append r74).append r75).append r76).append r77).append r78),h79⟩

theorem clear_exit (e : Loaded load a) (c : Control a m s) (pc : s.rip = position (buffers a) .unlinked) :
    ∃ t, Runs a (epilogue (buffers a) a.input.layout) s t ∧
      Done a ((clear a.input.layout).apply m) t := by
  obtain ⟨u,run,ctl,next,status⟩ := clear_used e c pc
  obtain ⟨t,finish,done⟩ := restore_exit e ctl next status
  have full := run.append finish
  rw [List.take_append_drop] at full
  exact ⟨t,full,done⟩

end Quic.StreamFree.X86_64
