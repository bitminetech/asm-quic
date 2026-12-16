import Proofs.QuicDetectLossRetireLink
import Proofs.QuicDetectLossRetireInput
import Expected.QuicDetectLossX86RetireEnv
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86RetireAdvance
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


variable {i off : Nat} {item : Expected.Slot}


variable {d : Children l}

def retireBack (p : Buffers) : List Event := [⟨addr p.entry 631,5,[]⟩]

theorem retire_back (e : Loaded l a) (targets : Targets (buffers a)) (h : Scanning a s i 631) :
    ∃ t, Steps (buffers a).entry (retireBack (buffers a)) s t ∧ Scanning a t i 291 := by
  let p := buffers a
  let t : Cpu := {s with rip := addr p.entry 291}
  have image := h.toControl.image e
  have code := canonical_code e
  have path : Steps p.entry (retireBack p) s t :=
    scalarStep (s := s) 631 (by decide) image h.pc h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (fun h => False.elim ((by decide : 631 ≠ 708) h)) (.stop t)
  exact ⟨t,path,⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,rfl,h.bound,h.progress,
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

def RetireWitness (a : Invocation os) (d : Children l) (s : Cpu)
    (log : RecordGone.X86_64.History) (t : Cpu) :=
  ∃ b, RetireContext a d s b ∧ ∃ z : RecordGone.X86_64.Deployment (d.load .retire) b,
    RecordGone.X86_64.Completed b z log t

theorem retire_run (e : Loaded l a) (targets : Targets (buffers a))
    (valid : a.input.x.space ≤ 2) (store : Storage a.input) (lost : retireSlot a.input.x item = true)
    (code : RetireImage a d) (y : RetireEnv a d)
    (h : Tracking a s i item 590 (prefixCursor a.input.x (i+1))) :
    ∃ u v t log, Steps (buffers a).entry (retireSetup (buffers a)) s u ∧ RetireStart a u i item ∧
      RetireRun y u log v ∧ Steps (buffers a).entry (retireBack (buffers a)) v t ∧
      Scanning a t (i+1) 291 ∧ log.count ≤ 160 + 6 * (2240 + 2448 * (buffers a).extent) ∧
      RetireWitness a d u log v := by
  obtain ⟨u,start,hu⟩ := retire_start e targets h
  obtain ⟨log,v,call,b,ctx,done⟩ := hu.execute e valid store lost code y
  obtain ⟨hv,bound⟩ := hu.advance e valid lost ctx done
  obtain ⟨t,back,ht⟩ := retire_back e targets hv
  exact ⟨u,v,t,log,start,hu,call,back,ht,bound,b,ctx,_,done⟩

end Quic.DetectLoss.Machine.X86_64
