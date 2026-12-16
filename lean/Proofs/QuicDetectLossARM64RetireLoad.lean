import Proofs.QuicRecordGoneARM64Memory
import Proofs.QuicDetectLossRetireLink
import Proofs.QuicDetectLossRetireInput
import Expected.QuicDetectLossARM64RetireEnv
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64RetireCreate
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

theorem RetireStart.wrapper (h : RetireStart a s i item) (e : Loaded l a) (z : SpaceEnv a d) :
    readsImage s.mem.read8 (buffers a).entry (fetchImage os.profile) := by
  let p := buffers a
  intro i hi
  rw [h.writes.outside _ (e.geometry.protect_code (address_inside _ e.geometry.codeValid hi))]
  exact z.wrapper i hi

theorem RetireStart.retireImage (h : RetireStart a s i item) (z : RetireImage a d) :
    RecordGone.ARM64.HasImage (d.load .retire).actualEntry s.mem := by
  apply RecordGone.ARM64.keep_image h.writes z.image
  intro j hj
  have pos : j < ((retireBuffers (buffers a) d).code os.profile).size := by
    cases os <;> exact hj
  have here := address_inside _ z.installed.valid pos
  rintro (state|stack)
  · exact z.installed.arena _ state here
  · exact z.installed.stack _ (stack_in stack) here

theorem RetireStart.loaded (h : RetireStart a s i item) (e : Loaded l a)
    (z : SpaceEnv a d) (code : RetireImage a d)
    {b : RecordGone.ARM64.Invocation os} (ctx : RetireContext a d s b) :
    RecordGone.ARM64.Loaded (d.load .retire) b := by
  have bound := bound_calls e d
  have g := e.geometry
  have loan := retireLoan g
  have geo := bound.retire_geometry g (initial_align e) code.installed
  have incoming := bound.retire_incoming g (h.wrapper e z)
  have align := g.child_align (initial_align e)
  rw [child_sp] at align
  refine ⟨ctx.caller,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [ctx.initial,destination bound];exact h.pc
  · rw [ctx.initial];exact h.running
  · rw [ctx.storage,ctx.initial];exact incoming
  · rw [ctx.initial]
    change reg s 30 = continuation (d.load .retire)
    rw [continuation_eq bound];exact h.link
  · rw [ctx.initial];exact h.retireImage code
  · rw [ctx.storage];exact geo
  · rw [ctx.initial,h.sp];cases os <;> exact align
  · rw [ctx.storage,ctx.initial]
    intro v n hit
    apply h.writes.readable
    apply e.readable
    rcases hit with data|arg|st
    · exact .inl data
    · exact .inr (.inr (g.stack_read (loan.insideArg arg)))
    · exact .inr (.inr (g.stack_read (loan.insideStack st)))
  · rw [ctx.storage,ctx.initial]
    intro v n hit
    rw [h.writes.writeable]
    exact e.writable v n (hit.imp_right (fun st => loan.insideWrite st))

end Quic.DetectLoss.Machine.ARM64
