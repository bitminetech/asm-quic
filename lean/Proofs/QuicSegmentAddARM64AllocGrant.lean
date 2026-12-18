import Proofs.QuicSegmentAddARM64Return
import Proofs.QuicSegmentAddHandoff

namespace Quic.SegmentAdd.ARM64

open Arm64
open Quic.Baseline Quic.SegmentAdd.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 650000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

open Quic.StreamFree.Registered (subinside)
open Quic.HeapAlloc.Registered (offset_in)

structure AllocReady (a : Invocation os) (s : State) : Prop where
  frame : Framed a s
  sp : s.sp = frameBase a.b
  live : s.status = .Running
  pc : s.pc = a.b.alloc
  link : reg s 30 = a.b.entry + 176
  state : reg s 0 = a.b.state
  request : reg s 1 = a.b.request os.profile
  output : reg s 2 = a.b.output os.profile

def allocInvocation (a : Invocation os) (s : State) : Quic.HeapAlloc.ARM64.Invocation :=
  ⟨s,a.b.extent⟩

theorem alloc_args (e : Loaded load a) (k : AllocReady a s) :
    Quic.HeapAlloc.ARM64.buffers a.calls.alloc.actualEntry (allocInvocation a s) =
      a.b.allocBuffers os.profile := by
  rw [← e.located.alloc]
  simp only [Quic.HeapAlloc.ARM64.buffers,allocInvocation,k.state,k.request,k.output,
    k.sp,k.link]
  cases os <;> change _ = (⟨_,_,_,_,frameBase a.b - 0,a.b.entry + 176,a.b.extent⟩ : HeapAlloc.Registered.Buffers) <;> rw [show frameBase a.b - 0 = frameBase a.b by bv_omega] <;> rfl

theorem alloc_entry (e : Loaded load a) (k : AllocReady a s) {u : Bytes} {g : Gap}
    (staged : Staged os.profile a.b (bytes s.mem) u g) :
    Quic.HeapAlloc.ARM64.LoadedEntry a.calls.alloc (allocInvocation a s) := by
  have args := alloc_args e k
  have heap := staged.actual
  have code := Framed.text e k.frame
  have image : readsImage s.mem.read8 a.b.entry (fetchImage os.profile) := by
    exact code.linked
  have link := e.geometry.allocationLinked e.link e.located e.incoming.1 image
  have width : os.profile.stack = 0 := by cases os <;> rfl
  refine ⟨k.pc.trans e.located.alloc,k.live,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [← e.located.alloc]; exact code.alloc
  · rw [args]; exact link
  · rw [args,show Quic.HeapAlloc.ARM64.image.length = allocatorSize os.profile by cases os <;> rfl,
      ← width]
    exact e.geometry.allocGeo
  · rw [args]; exact heap
  · change s.sp.toNat % 16 = 0
    rw [k.sp,frame_eq _ os]; exact e.geometry.fp_aligned
  · rw [args]
    intro v w ok
    apply k.frame.read e
    rcases ok with ram | rq
    · exact .inr (.inr (.inl ram))
    · exact .inr (.inr (.inr (Geometry.inStack (subinside e.geometry.request.1 rq))))
  · rw [args]
    intro v w ok
    apply k.frame.write e
    exact .inr (ok.imp id (subinside e.geometry.output.1))

end Quic.SegmentAdd.ARM64
