import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64HistoryWords
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}

structure ScanReady (a : Invocation os) (s : State) : Prop extends Initialized a s 220 where
  history : getLocal (buffers a) s.mem 16 = historyPtr (buffers a) a.input.ring
  remaining : getLocal (buffers a) s.mem 24 = BitVec.ofNat 64 a.input.x.history.length

def saveHistory (a : Invocation os) (before : Memory) :=
  let p := buffers a
  putLocal p (putLocal p before 16 (historyPtr p a.input.ring)) 24 (BitVec.ofNat 64 a.input.x.history.length)

theorem history_effect (e : Loaded l a) (h : HistoryWords a s) :
    Spills (buffers a) a.initial (saveHistory a s.mem) ∧
    MemoryFrame ((buffers a).stackWrite os.profile).Contains s.mem (saveHistory a s.mem) ∧
    Seeds a (saveHistory a s.mem) ∧
    getLocal (buffers a) (saveHistory a s.mem) 16 = historyPtr (buffers a) a.input.ring ∧
    getLocal (buffers a) (saveHistory a s.mem) 24 = BitVec.ofNat 64 a.input.x.history.length := by
  have g := e.geometry
  dsimp only [saveHistory]
  refine ⟨(h.saved.put g 16 (by decide) _).put g 24 (by decide) _,
    (local_frame g _ 16 (by decide) _).trans (local_frame g _ 24 (by decide) _),⟨?_,?_,?_⟩,?_,?_⟩
  · rw [local_keep g _ 24 32 (by decide) (by decide) (by decide),
        local_keep g _ 16 32 (by decide) (by decide) (by decide)]
    exact h.seeds.first
  · rw [local_keep g _ 24 40 (by decide) (by decide) (by decide),
        local_keep g _ 16 40 (by decide) (by decide) (by decide)]
    exact h.seeds.last
  · rw [local_keep g _ 24 48 (by decide) (by decide) (by decide),
        local_keep g _ 16 48 (by decide) (by decide) (by decide)]
    exact h.seeds.span
  · rw [local_keep g _ 24 16 (by decide) (by decide) (by decide),local_written g _ 16 (by decide)]
  · rw [local_written g _ 24 (by decide)]

def saveTrace (p : Buffers) : List Event := [⟨p.entry+216,4,[(.write,frame p+128,16)]⟩]

theorem saveHistory_run (e : Loaded l a) (h : HistoryWords a s) :
    ∃ t, Steps (buffers a).entry (saveTrace (buffers a)) s t ∧ ScanReady a t := by
  let p := buffers a
  let t : State := {s with mem := (s.mem.write64 (s.sp+128) (reg s 9)).write64 (s.sp+128+8) (reg s 10),pc := s.pc+4}
  have image := h.toControl.image e
  have g := e.geometry
  have align : s.spAligned = true := by
    apply spAligned_of_mod
    rw [h.sp]
    have aligned := g.frame_align (initial_align e)
    rw [frame_base] at aligned;exact aligned
  have pair : Grant s 54 := by
    refine ⟨align,?_,?_⟩
    · change s.mem.canWrite (s.sp+128) 8 = true
      rw [h.sp,h.writes.writeable]
      exact e.writable _ _ (.inr (stack_room g 128 8 (by decide) (by decide)))
    · change s.mem.canWrite (s.sp+128+8) 8 = true
      rw [h.sp,h.writes.writeable,BitVec.add_assoc]
      exact e.writable _ _ (.inr (stack_room g 136 8 (by decide) (by decide)))
  have path := scalarStep (s := s) ⟨54,by decide⟩ image h.running h.pc pair (.stop t)
  obtain ⟨saved,stack,seeds,history,remaining⟩ := history_effect e h
  have mem : t.mem = saveHistory a s.mem := by
    change (s.mem.write64 (s.sp+128) (reg s 9)).write64 (s.sp+128+8) (reg s 10) = _
    simp only [h.sp,h.history,h.count,saveHistory,putLocal,localWord,slot,p,BitVec.add_assoc]
    <;> rfl
  rw [← mem] at saved stack seeds history remaining
  have keep : View p (arena a t) (arena a s) :=
    keep_state stack e.geometry.stateValid fun _ st hit => e.geometry.stateApart _ st (stack_in hit)
  have next : Control a t := ⟨h.running,h.sp,h.fixed,saved,h.writes.trans (stack.weaken fun _ => Or.inr)⟩
  have pct : t.pc = p.entry + 220 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  refine ⟨t,?_,⟨⟨next,pct,h.base,h.index,h.connPtr,h.ptr,keep.trans h.view,h.number⟩,
    h.delay,h.cutoff,h.latest,h.cursor,seeds⟩,history,remaining⟩
  simpa only [saveTrace,observe,h.sp] using path

end Quic.DetectLoss.Machine.ARM64
