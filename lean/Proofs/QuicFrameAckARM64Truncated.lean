import Proofs.QuicFrameAckARM64Publish
import Proofs.QuicFrameAckARM64ResultSites
import Proofs.QuicFrameAckARM64RestoreFrame
import Proofs.QuicFrameAckOutput

namespace Quic.FrameAck.ARM64

open Arm64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.TPRead.Registered (readsImage)
open Quic.StreamFree.Registered (wordAt submem subvalid)
open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamAdvance.ARM64 (MemoryFrame)

set_option maxRecDepth 40000
set_option maxHeartbeats 7000000


open Quic.HeapFree.Registered (Event)


variable {os : OS} {l : Load os.profile} {a : Invocation os} {s : Arm64.State}


def truncLog (b : Buffers) : List Event :=
  [⟨b.entry+616,4,[]⟩,⟨b.entry+620,4,[]⟩]

theorem truncScope (e : Loaded l a) : Scoped os.profile a.b (truncLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 616) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 620) (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem truncated (e : Loaded l a) (h : AtResult a s 616) (c : Children Arm64.State) :
    ∃ t, Route engine os.profile a.b c
      ((truncLog a.b ++ (resultLog os a.b ++ restoreLog os.profile a.b)).map Observation.step) s t ∧
      restores a t ∧ reg t 0 = 0 ∧
      bytes t.mem = finishBytes a.b (bytes s.mem) 0 7 := by
  let u1 := inst616 s
  have r0 := at_inst616 e h.frame h.live h.pc
  change Path engine os.profile a.b [⟨a.b.entry+616,4,[]⟩] s u1 at r0
  have p1 : u1.pc = a.b.entry+620 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  let u2 := inst620 u1
  have r1 := at_inst620 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+620,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+624 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have ready : AtResult a u2 624 := ⟨h.frame,p2,h.sp,h.live,h.ambient,h.bank⟩
  obtain ⟨t,tail,abi,status,out⟩ := publish e ready (next := 0) (err := 7) rfl rfl c
  have path : Path engine os.profile a.b (truncLog a.b) s u2 := r0.append r1
  rw [List.map_append]
  exact ⟨t,(Route.block path (truncScope e)).append tail,abi,status,out⟩

end Quic.FrameAck.ARM64
