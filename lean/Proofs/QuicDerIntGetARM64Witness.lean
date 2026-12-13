import Proofs.QuicDerIntGetARM64Trace

set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

namespace Quic.DerIntGet.ARM64
open Arm64
open Quic.Baseline (Address)
open Quic.Put24.Contract (Load)

def finalMem (p : Public) (m : Memory) : Memory :=
  match path p with
  | .needNext | .needMagnitude => m
  | .accepted _ => writtenMem p m 32
  | _ => nextMem p m 0

structure Witness (os : OS) (l : Load os.profile) (g t : Guest) : Prop where
  run : (registered os).run l g (traceArm (key (os := os) l g.state)) t
  live : t.state.status = .Running
  frame : Frame g.state t.state
  status : (r64 t.state .x0).toNat = (plannedResult (key (os := os) l g.state)).1
  mem : t.state.mem = finalMem (key (os := os) l g.state) g.state.mem

theorem witness {os : OS} {l : Load os.profile} {g : Guest} (h : Loaded os l g) :
    ∃ t, Witness os l g t := by
  let p := key (os := os) l g.state
  let s := along p.entry (prefixSites (path p)) g.state
  have inv : PrefixResult p g.state s := verifyPrefix h
  obtain ⟨pre, mem, live⟩ := planExec _ _ _ _ inv.plan h.live h.imageLoaded
  have frame := inv.plan.frame
  have geometry : Geometry os.profile 256 p g.extents := h.geometry
  have ret (e : Access) (he : e ∈ traceArm p) : e.pc ≠ p.continuation := by
    obtain ⟨⟨i, hi, eq⟩, _, _⟩ := traceSafe geometry e he
    rw [eq]
    intro ec
    apply geometry.returnOutside
    rw [← ec]
    exact contains_of_index p.entry geometry.codeValid (by omega : 4*i < 256)
  have build {t : State} (run : Executes p.entry (traceArm p) g.state t)
      (endPC : t.pc = p.continuation) (alive : t.status = .Running) (fr : Frame g.state t)
      (status : (r64 t .x0).toNat = (plannedResult p).1) (cells : t.mem = finalMem p g.state.mem) :
      ∃ t, Witness os l g t :=
    ⟨⟨t, g.extents⟩, ⟨run, endPC, ret, rfl⟩, alive, fr, status, cells⟩
  cases eq : path p with
  | accepted sign =>
    have atSetup : path p = .accepted sign := eq
    obtain ⟨cap, mag, pos, _, zh, ch, endBound⟩ := path_accept p sign eq
    have nextFit := Nat.le_trans cap h.geometry.declaredNext
    have magFit := Nat.le_trans mag h.geometry.declaredMagnitude
    have inputFit : p.copyOffset + p.copyCount ≤ g.extents.input :=
      by rw [ch]; exact Nat.le_trans endBound h.geometry.declaredInput
    obtain ⟨a, setupRun, setupFrame, atZero, init⟩ := setup h p rfl sign atSetup inv mem live
    obtain ⟨b, zeros, zeroFrame, atCopy, zeroEnd⟩ :=
      zeroLoop h nextFit magFit p.zeroCount 0 a (Nat.zero_add _) init atZero
    have copyInit : CopyState p g.state.mem 0 b :=
      ⟨by simpa [pos] using zeroEnd.pc, by simpa using zeroEnd.dest,
        by simpa using zeroEnd.width, by simpa using zeroEnd.source, zeroEnd.link,
        by simpa using zeroEnd.mem⟩
    obtain ⟨c, copies, copyFrame, atFinish, copyEnd⟩ :=
      copyLoop h nextFit magFit zh inputFit p.copyCount 0 b (Nat.zero_add _) copyInit atCopy
    have mem' : c.mem = writtenMem p g.state.mem 32 := by
      have q : c.mem = writtenMem p g.state.mem (p.zeroCount+p.copyCount) := copyEnd.mem
      rwa [zh] at q
    have img : HasImage p.entry c.mem := by
      rw [mem']
      exact (writeOutputFrame h nextFit 32 magFit).image h
    have pc : c.pc = site p.entry 57 := by simpa using copyEnd.pc
    obtain ⟨t, finished, finishFrame, alive, endPC, final, stat⟩ :=
      finish p c 57 (.inl rfl) pc copyEnd.link img atFinish
    refine build ?_ endPC alive (frame.trans (setupFrame.trans (zeroFrame.trans (copyFrame.trans finishFrame)))) ?_ ?_
    · unfold traceArm
      rw [eq]
      rw [eq] at pre
      exact join pre (join (join (join setupRun zeros) copies) finished)
    · simp [plannedResult, eq, stat]
    · simpa [finalMem, eq] using final.trans mem'
  | needNext | needMagnitude =>
    have pc : s.pc = site p.entry 62 := by simpa [eq, StopPC] using inv.pc
    have img : HasImage p.entry s.mem := by rw [mem]; exact h.imageLoaded
    obtain ⟨t, finished, finishFrame, alive, endPC, final, stat⟩ :=
      finish p s 62 (.inr rfl) pc inv.link img live
    refine build ?_ endPC alive (frame.trans finishFrame) ?_ ?_
    · unfold traceArm
      rw [eq]
      rw [eq] at pre
      exact join pre finished
    · simp [plannedResult, eq, stat]
    · simpa [finalMem, eq] using final.trans mem
  | _ =>
    have cap := path_next p (by simp [eq, Path.writesNext])
    have nextFit := Nat.le_trans cap h.geometry.declaredNext
    have pc : s.pc = site p.entry 59 := by simpa [eq, StopPC] using inv.pc
    obtain ⟨t, rejected, rejectFrame, alive, endPC, final, stat⟩ :=
      reject h p rfl nextFit pc inv.next inv.link mem live
    refine build ?_ endPC alive (frame.trans rejectFrame) ?_ ?_
    · unfold traceArm
      rw [eq]
      rw [eq] at pre
      exact join pre rejected
    · simp [plannedResult, eq, stat]
    · simpa [finalMem, eq] using final

theorem allRuns {os : OS} {l : Load os.profile} {g t : Guest} {es : List Access}
    (h : Loaded os l g) (run : (registered os).run l g es t) :
    es = traceArm (key (os := os) l g.state) ∧ Witness os l g t := by
  obtain ⟨u, wu⟩ := witness h
  obtain ⟨events, state⟩ := Executes.unique run.1 wu.run.1 run.2.1 wu.run.2.1 run.2.2.1 wu.run.2.2.1
  have eq : t = u := by
    cases t
    cases u
    cases state
    have ext := run.2.2.2.trans wu.run.2.2.2.symm
    cases ext
    rfl
  exact ⟨events, eq.symm ▸ wu⟩

end Quic.DerIntGet.ARM64
