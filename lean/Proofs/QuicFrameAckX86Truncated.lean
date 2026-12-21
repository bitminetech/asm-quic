import Proofs.QuicFrameAckX86Publish
import Proofs.QuicFrameAckX86ResultSites
import Proofs.QuicFrameAckX86RestoreFrame
import Proofs.QuicFrameAckOutput

namespace Quic.FrameAck.X86_64

open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.TPRead.Registered (readsImage)
open Quic.StreamFree.Registered (wordAt submem subvalid)
open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamAdvance.X86_64 (MemoryFrame)

set_option maxRecDepth 40000
set_option maxHeartbeats 7000000


open Quic.HeapFree.Registered (Event)


variable {os : OS} {l : Load os.profile} {a : Invocation os} {s : Cpu}


def truncLog (b : Buffers) : List Event :=
  [⟨b.entry+747,2,[]⟩,⟨b.entry+749,5,[]⟩]

theorem truncScope (e : Loaded l a) : Scoped os.profile a.b (truncLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 747) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 749) (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem truncated (e : Loaded l a) (h : AtResult a s 747) (c : Children Cpu) :
    ∃ t, Route engine os.profile a.b c
      ((truncLog a.b ++ (resultLog os a.b ++ restoreLog os.profile a.b)).map Observation.step) s t ∧
      restores a t ∧ t.regs.rax = 0 ∧
      bytes t.mem = finishBytes a.b (bytes s.mem) 0 7 := by
  let u1 := inst747 s
  have r0 := at_inst747 e h.frame h.live h.pc
  change Path engine os.profile a.b [⟨s.rip,2,[]⟩] s u1 at r0
  rw [h.pc] at r0
  have p1 : u1.rip = a.b.entry+749 := by
    change s.rip+2 = _
    rw [h.pc,BitVec.add_assoc];rfl
  let u2 := inst749 u1
  have r1 := at_inst749 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u1.rip,5,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+754 := by
    change u1.rip+5 = _
    rw [p1,BitVec.add_assoc];rfl
  have ready : AtResult a u2 754 := ⟨h.frame,p2,h.sp,h.live,h.ambient,h.bank⟩
  obtain ⟨t,tail,abi,status,out⟩ := publish e ready (next := 0) (err := 7) rfl rfl c
  have path : Path engine os.profile a.b (truncLog a.b) s u2 := r0.append r1
  rw [List.map_append]
  exact ⟨t,(Route.block path (truncScope e)).append tail,abi,status,out⟩

end Quic.FrameAck.X86_64
