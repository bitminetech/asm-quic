import Expected.QuicDiscardSpaceARM64RecordEnv
import Proofs.QuicDiscardSpaceARM64RecordCode
import Proofs.QuicDiscardSpaceGeometry

namespace Quic.DiscardSpace.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}



variable {d : Children l}

def recordLoad {os : OS} (l : Load os.profile) : Load (recordOS os).profile := by
  cases os <;> exact l

theorem record_sp (p : Buffers) (d : Children l) :
    (recordBuffers p d).sp = frame p := by
  change p.frameBase os.profile - BitVec.ofNat 64 os.profile.stack = frame p;rw [show os.profile.stack = 0 by cases os <;> rfl];exact BitVec.sub_zero _ |>.trans (by cases os <;> rfl)

def RecordsStart.call (h : RecordsStart a s) (e : Loaded l a) (z : RecordEnv a d)
    (live : repeated a = false) : DropSpaceRecords.ARM64.Call (recordOS os) := by
  let p := buffers a
  let b := recordBuffers p d
  have g := e.geometry
  have valid := record_valid g d a.input live (fun v => a.initial.mem.canExec v 1 = true)
  have link : b.ret = linkPC p .records := continuation_eq (bound_calls e d) _
  have entry : b.base = childEntry p .records := destination (bound_calls e d) _
  have sp : s.sp = b.sp := h.sp.trans (record_sp p d).symm
  refine ⟨recordInput p d (arena a a.initial) (requestBytes (bytes a.initial.mem) p),s,
    recordLoan p d (fun v => a.initial.mem.canExec v 1 = true),recordLayout p d a.input,recordLoad (d.load .records),?_,?_,
    h.permits e z,?_,h.input e,h.state,h.request,?_,h.pc.trans entry.symm,
    h.running,sp,record_align e,?_⟩
  · rw [record_profile];exact valid
  · cases os <;> exact h.placed e z.text
  · dsimp only [recordInput,recordBuffers]
    have node := h.node e
    unfold req at node
    exact node
  · exact h.link.trans link.symm

  · intro r hr
    obtain ⟨ok,st,stack,rest⟩ := z.areas r hr
    refine ⟨ok,st,?_,rest⟩
    intro v hit inside
    change (Quic.DropSpaceRecords.ARM64.stack (recordBuffers p d)).Contains v at inside
    rw [record_stack_eq] at inside
    exact stack v hit (stack_in (in_record_stack g d inside))

end Quic.DiscardSpace.Machine.ARM64
