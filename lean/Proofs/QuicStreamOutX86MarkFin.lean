import Proofs.QuicStreamOutUpdate
import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutX86Prefix
import Proofs.QuicStreamOutX86ChargeSites

namespace Quic.StreamOut.X86_64
open X86
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


variable {tag : Address} {ans : StreamFrame.Result}

def publishFinLog (b : Buffers) : List Event :=
    [⟨b.entry+1334,5,[(.read,b.stream+48,8),(.write,b.stream+48,8)]⟩]

theorem publishFinScope (e : Loaded l a) : Scoped os.profile a.b (publishFinLog a.b) := by
  have g := e.geometry
  have rd : reads os.profile a.b (a.b.stream+48) 8 := .inl g.flagRange.1
  have wr := flagWrite os.profile a.b
  refine Scoped.cons (g.observed (d := 1334) (by rw [size os];decide) (by decide) ?_) .empty
  intro op mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact rd
  · exact wr

theorem publishFin (e : Loaded l a) (src : DataAt a s 1334 q) :
    ∃ t, Path engine os.profile a.b (publishFinLog a.b) s t ∧
      DataAt a t 1339 (markFin q) := by
  have g := e.geometry
  have value := src.flags e
  unfold guardWord at value
  have wr := flagWrite os.profile a.b
  obtain ⟨h,m,bank,data⟩ := src
  let u := inst1334 s
  have p0 : s.rip = a.b.entry+1334 := h.pc
  have path := at_inst1334 e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at path
  change Path engine os.profile a.b [⟨s.rip,5,[(.read,s.regs.rbp+48,8),(.write,s.regs.rbp+48,8)]⟩] s u at path
  rw [p0,h.stream] at path
  have pc : u.rip = a.b.entry+1339 := by
    change s.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have store : u.mem = s.mem.writeSize .q (a.b.stream+48) ((markFin q).flags.toBitVec) := by
    change s.mem.writeSize .q (s.regs.rbp+48) (s.mem.readSize .q (s.regs.rbp+48) ||| 32) = _
    rw [h.stream,value];rfl
  obtain ⟨frame,mem⟩ := store_at e h.frame wr store
  exact ⟨u,path,⟨frame,pc,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,flagStore a.b (markFin q).flags m,
    bank.writeState g g.flagRange.1 mem,data.setFlags g (markFin q).flags⟩

end Quic.StreamOut.X86_64
