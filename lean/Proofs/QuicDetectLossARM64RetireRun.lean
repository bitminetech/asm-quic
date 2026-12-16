import Proofs.QuicDetectLossRetireLink
import Proofs.QuicDetectLossRetireInput
import Expected.QuicDetectLossARM64RetireEnv
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64RetireAdvance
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


variable {i off : Nat} {item : Expected.Slot}


variable {d : Children l}

def retireBack (p : Buffers) : List Event := [⟨p.entry+536,4,[]⟩]

theorem retire_back (e : Loaded l a) (h : Scanning a s i 536) :
    ∃ t, Steps (buffers a).entry (retireBack (buffers a)) s t ∧ Scanning a t i 220 := by
  let p := buffers a
  let t : State := {s with pc := p.entry + 220}
  have branch : scalar s 134 = t := by
    change State.setPC s (s.pc + (-316#64)) = _
    rw [h.pc,BitVec.add_assoc];rfl
  have path := scalarStep (s := s) ⟨134,by decide⟩ (h.toControl.image e) h.running h.pc trivial (.stop (scalar s 134))
  rw [branch] at path
  have trace : Steps p.entry (retireBack p) s t := by simpa only [retireBack,observe] using path
  exact ⟨t,trace,⟨⟨h.running,h.sp,⟨h.fixed.1,h.fixed.2⟩,h.saved,h.writes⟩,rfl,h.bound,h.progress,
    h.base,
    h.index,
    h.connPtr,
    h.ptr,
    h.number,
    h.delay,
    h.cutoff,
    h.latest,
    h.cursor,
    h.first,
    h.last,
    h.span,
    h.history,
    h.remaining⟩⟩

def RetireWitness (a : Invocation os) (d : Children l) (s : State)
    (log : RecordGone.ARM64.History) (t : State) :=
  ∃ b, RetireContext a d s b ∧ ∃ z : RecordGone.ARM64.Deployment (d.load .retire) b,
    RecordGone.ARM64.Completed b z log t

theorem retire_run (e : Loaded l a)
    (valid : a.input.x.space ≤ 2) (store : Storage a.input) (lost : retireSlot a.input.x item = true)
    (z : SpaceEnv a d) (code : RetireImage a d) (y : RetireEnv a d)
    (h : Tracking a s i item 508 (prefixCursor a.input.x (i+1))) :
    ∃ u v t log, Steps (buffers a).entry (retireSetup (buffers a)) s u ∧ RetireStart a u i item ∧
      RetireRun y u log v ∧ Steps (buffers a).entry (retireBack (buffers a)) v t ∧
      Scanning a t (i+1) 220 ∧ log.count ≤ 160 + 6 * (2240 + 2448 * (buffers a).extent) ∧
      RetireWitness a d u log v := by
  obtain ⟨u,start,hu⟩ := retire_start e h
  obtain ⟨log,v,call,b,ctx,done⟩ := hu.execute e valid store lost z code y
  obtain ⟨hv,bound⟩ := hu.advance e valid lost ctx done
  obtain ⟨t,back,ht⟩ := retire_back e hv
  exact ⟨u,v,t,log,start,hu,call,back,ht,bound,b,ctx,_,done⟩

end Quic.DetectLoss.Machine.ARM64
