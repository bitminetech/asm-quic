import Proofs.QuicDerIntGetX86_64Trace

set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

namespace Quic.DerIntGet.X86_64
open X86
open Quic.Baseline (Address)
open Quic.Put24.Contract (Load)

def finalMem (p : Public) (m : Mem) : Mem :=
  match path p with
  | .needNext | .needMagnitude => m
  | .accepted _ => writtenMem p m 32
  | _ => nextMem p m 0

structure Witness (os : OS) (l : Load os.profile) (g t : Guest) : Prop where
  run : (registered os).run l g (traceX86 (key (os := os) l g.cpu)) t
  live : t.cpu.ms = none
  stack : t.cpu.regs.rsp = g.cpu.regs.rsp + 8
  frame : Frame g.cpu t.cpu
  status : t.cpu.regs.rax.toNat = (plannedResult (key (os := os) l g.cpu)).1
  mem : t.cpu.mem = finalMem (key (os := os) l g.cpu) g.cpu.mem

theorem witness {os : OS} {l : Load os.profile} {g : Guest} (h : Loaded os l g) :
    ∃ t, Witness os l g t := by
  let p := key (os := os) l g.cpu
  let s := along p.entry (prefixSites (path p)) g.cpu
  have inv : PrefixResult p g.cpu s := verifyPrefix h
  have canonicalWord : canonical (g.cpu.mem.readSize .q g.cpu.regs.rsp) = true := by
    rw [h.returnWord]
    exact h.canonicalReturn
  obtain ⟨pre, mem, stk, live⟩ := planExec _ _ _ _ inv.plan h.live h.imageLoaded
    (codeCanonical h) canonicalWord
  have stackWidth : os.profile.stack = 8 := by cases os <;> rfl
  have frame := inv.plan.frame
  have geometry : Geometry os.profile 215 p g.extents := h.geometry
  have ret (e : Access) (he : e ∈ traceX86 p) : e.pc ≠ p.continuation := by
    obtain ⟨⟨i, hi, eq⟩, _, _⟩ := traceSafe geometry stackWidth e he
    rw [eq]
    intro ec
    apply geometry.returnOutside
    rw [← ec]
    exact contains_of_index p.entry geometry.codeValid (offsetWithin i hi)
  have build {t : Cpu} (run : Executes p.entry (traceX86 p) g.cpu t)
      (endPC : t.rip = p.continuation) (alive : t.ms = none) (fr : Frame g.cpu t)
      (stk : t.regs.rsp = p.stack + 8) (status : t.regs.rax.toNat = (plannedResult p).1) (cells : t.mem = finalMem p g.cpu.mem) :
      ∃ t, Witness os l g t :=
    ⟨{g with cpu := t}, ⟨run, endPC, ret, rfl⟩, alive, stk, fr, status, cells⟩
  cases eq : path p with
  | accepted sign =>
    have atSetup : path p = .accepted sign := eq
    obtain ⟨cap, mag, pos, _, zh, ch, endBound⟩ := path_accept p sign eq
    have nextFit := Nat.le_trans cap h.geometry.declaredNext
    have magFit := Nat.le_trans mag h.geometry.declaredMagnitude
    have inputFit : p.copyOffset + p.copyCount ≤ g.extents.input :=
      by rw [ch]; exact Nat.le_trans endBound h.geometry.declaredInput
    obtain ⟨a, setupRun, setupFrame, atZero, init⟩ := setup h p rfl sign atSetup inv mem stk live
    obtain ⟨b, zeros, zeroFrame, atCopy, zeroEnd⟩ :=
      zeroLoop h nextFit magFit p.zeroCount 0 a (Nat.zero_add _) init atZero
    have copyInit : CopyState p g.cpu.mem 0 b :=
      ⟨by simpa [pos] using zeroEnd.pc, by simpa using zeroEnd.dest,
        by simpa using zeroEnd.width, by simpa using zeroEnd.source, zeroEnd.stack,
        by simpa using zeroEnd.mem⟩
    obtain ⟨c, copies, copyFrame, atFinish, copyEnd⟩ :=
      copyLoop h nextFit magFit zh inputFit p.copyCount 0 b (Nat.zero_add _) copyInit atCopy
    have mem' : c.mem = writtenMem p g.cpu.mem 32 := by
      have q : c.mem = writtenMem p g.cpu.mem (p.zeroCount+p.copyCount) := copyEnd.mem
      rwa [zh] at q
    have img : HasImage p.entry c.mem := by
      rw [mem']
      exact (writeOutputFrame h nextFit 32 magFit).image h
    have pc : c.rip = instructionSite p.entry 55 := by simpa using copyEnd.pc
    have target : c.mem.readSize .q c.regs.rsp = p.continuation := by
      have stack : c.regs.rsp = g.cpu.regs.rsp := copyEnd.stack
      rw [mem', stack]
      exact (writeOutputFrame h nextFit 32 magFit).stack h
    obtain ⟨t, finished, finishFrame, alive, endPC, final, finalStack, stat⟩ :=
      finish p c 55 (.inl rfl) pc copyEnd.stack target img atFinish (codeCanonical h) h.canonicalReturn
    refine build ?_ endPC alive (frame.trans (setupFrame.trans (zeroFrame.trans (copyFrame.trans finishFrame)))) finalStack ?_ ?_
    · unfold traceX86
      rw [eq]
      rw [eq] at pre
      exact join pre (join (join (join setupRun zeros) copies) finished)
    · simp [plannedResult, eq, stat]
    · simpa [finalMem, eq] using final.trans mem'
  | needNext | needMagnitude =>
    have pc : s.rip = instructionSite p.entry 60 := by simpa [eq, StopPC] using inv.pc
    have target : s.mem.readSize .q s.regs.rsp = p.continuation := by
      rw [mem, stk]
      exact h.returnWord
    have img : HasImage p.entry s.mem := by rw [mem]; exact h.imageLoaded
    obtain ⟨t, finished, finishFrame, alive, endPC, final, finalStack, stat⟩ :=
      finish p s 60 (.inr (.inr rfl)) pc stk target img live (codeCanonical h) h.canonicalReturn
    refine build ?_ endPC alive (frame.trans finishFrame) finalStack ?_ ?_
    · unfold traceX86
      rw [eq]
      rw [eq] at pre
      exact join pre finished
    · simp [plannedResult, eq, stat]
    · simpa [finalMem, eq] using final.trans mem
  | _ =>
    have cap := path_next p (by simp [eq, Path.writesNext])
    have nextFit := Nat.le_trans cap h.geometry.declaredNext
    have pc : s.rip = instructionSite p.entry 57 := by simpa [eq, StopPC] using inv.pc
    obtain ⟨t, rejected, rejectFrame, alive, endPC, final, finalStack, stat⟩ :=
      reject h p rfl nextFit pc inv.next stk mem live
    refine build ?_ endPC alive (frame.trans rejectFrame) finalStack ?_ ?_
    · unfold traceX86
      rw [eq]
      rw [eq] at pre
      exact join pre rejected
    · simp [plannedResult, eq, stat]
    · simpa [finalMem, eq] using final

theorem allRuns {os : OS} {l : Load os.profile} {g t : Guest} {es : List Access}
    (h : Loaded os l g) (run : (registered os).run l g es t) :
    es = traceX86 (key (os := os) l g.cpu) ∧ Witness os l g t := by
  obtain ⟨u, wu⟩ := witness h
  obtain ⟨events, state⟩ := Executes.unique run.1 wu.run.1 run.2.1 wu.run.2.1 run.2.2.1 wu.run.2.2.1
  have eq : t = u := run.2.2.2.trans (by rw [state]; exact wu.run.2.2.2.symm)
  exact ⟨events, eq.symm ▸ wu⟩

end Quic.DerIntGet.X86_64
