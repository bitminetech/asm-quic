import Proofs.QuicRecordGoneX86Memory
import Proofs.QuicDetectLossRetireLink
import Proofs.QuicDetectLossRetireInput
import Expected.QuicDetectLossX86RetireEnv
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86RetireCreate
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

theorem RetireStart.wrapper (h : RetireStart a s i item) (e : Loaded l a) :
    readsImage s.mem.read (buffers a).entry (fetchImage os.profile) := by
  let p := buffers a
  apply h.writes.image
  · have same : fetchImage os.profile = x86Image := by cases os <;> rfl
    rw [same]
    simpa only [buffers,e.caller] using e.wrapperImage
  intro i hi
  exact e.geometry.protect_code (address_inside _ e.geometry.codeValid hi)

theorem RetireStart.retireImage (h : RetireStart a s i item) (z : RetireImage a d) :
    readsImage s.mem.read (d.load .retire).actualEntry RecordGone.Registered.x86Image := by
  apply h.writes.image z.image
  intro j hj
  have pos : j < ((retireBuffers (buffers a) d).code os.profile).size := by
    cases os <;> exact hj
  have here := address_inside _ z.installed.valid pos
  rintro (state|stack)
  · exact z.installed.arena _ state here
  · exact z.installed.stack _ (stack_in stack) here

theorem RetireStart.loaded (h : RetireStart a s i item) (e : Loaded l a)
    (code : RetireImage a d)
    {b : RecordGone.X86_64.Invocation os} (ctx : RetireContext a d s b) :
    RecordGone.X86_64.Loaded (d.load .retire) b := by
  have bound := bound_calls e d
  have g := e.geometry
  have loan := retireLoan g
  have geo := bound.retire_geometry g (initial_align e) code.installed
  have incoming := bound.retire_incoming g (h.wrapper e)
  have align := g.child_align (initial_align e)
  rw [child_sp] at align
  refine ⟨ctx.caller,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [ctx.initial,destination bound];exact h.pc
  · rw [ctx.initial];exact h.running
  · rw [ctx.storage,ctx.initial];exact incoming
  · rw [ctx.storage];rfl
  · rw [ctx.initial];exact h.retireImage code
  · rw [ctx.storage];exact geo
  · rw [ctx.initial,h.sp];cases os <;> exact align
  · rw [ctx.initial];exact (congrArg Prod.fst h.fixed).trans e.directionClear
  · rw [ctx.storage,ctx.executable];exact code.executable
  · exact (e.codeExecutable _ (bound.within .retire)).2
  · rw [ctx.storage,ctx.readable]
    intro v hit
    apply e.readable
    rcases hit with data|arg|st
    · exact .inl data
    · exact .inr (.inr (stack_in (loan.arg_mem arg)))
    · exact .inr (.inr (stack_in (loan.stack_mem st)))
  · rw [ctx.storage,ctx.writable]
    intro v hit
    apply e.writable
    refine hit.imp_right fun st => loan.stack_mem ⟨st.1,?_⟩
    exact Nat.lt_of_lt_of_le st.2 (Nat.add_le_add_left (Nat.le_add_right _ _) _)

end Quic.DetectLoss.Machine.X86_64
