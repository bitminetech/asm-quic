import Proofs.QuicFramesOutX86InlineStart
import Proofs.QuicFramesOutCryptoPlan

namespace Quic.FramesOut.X86_64
open X86
open Quic.Baseline Quic.FramesOut.Registered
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
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.X86_64 (read_word)
variable {n : Nat}

variable {q : Quic.FramesOut.State}


open Quic.StreamFrame.Registered (ByteWrite Placed)
open Quic.StreamRead (address)
variable {i : Nat} {base : Bytes}

def inlineFinishLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+954,3,[]⟩]

theorem inlineFinishScope (e : Loaded l a) : Scoped os.profile a.b (inlineFinishLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 954)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


def slowLog (p : Profile) (b : Buffers) (q : Quic.FramesOut.State) :=
  inlineStartLog p b ++ byteLog b q 0 (sendCount b q) ++ inlineFinishLog p b

theorem slowCost (b : Buffers) (q : Quic.FramesOut.State) (p : Profile) :
    (slowLog p b q).length ≤ 7*sendCount b q + 8 := by
  have start : (inlineStartLog p b).length ≤ 4 := Nat.le_of_ble_eq_true rfl
  have last : (inlineFinishLog p b).length = 1 := rfl
  have := byteLogCost b q 0 (sendCount b q)
  simp only [slowLog,List.length_append]
  omega

theorem slowSame {q' : Quic.FramesOut.State} (same : Same q q') (b : Buffers) (p : Profile) :
    slowLog p b q = slowLog p b q' := by
  unfold slowLog
  rw [byteLogSame same,sendCountSame same]

theorem slowCopy (e : Loaded l a) (before : Pointers a s 949 q)
    (go : emitCrypto a.b q = true) :
    ∃ t, Path engine os.profile a.b (slowLog os.profile a.b q) s t ∧
      Scoped os.profile a.b (slowLog os.profile a.b q) ∧ PayloadDone a t q := by
  obtain ⟨u,setup,start⟩ := startInline e before go
  obtain ⟨m,bank,view⟩ := before.state
  have room := payloadRoomOf go
  have enough : a.b.start + (headerState a.b q).app.wire.length + (payloadBytes a.b q (bytes a.initial.mem)).length ≤ 1184 := by
    rw [headerLength,room.length];exact room.fit
  obtain ⟨v,run,h,wrote,dst⟩ := inlineWalk e start
  have scope := byteLogScope e room start.remaining
  have state := bank.extendView (u := (bytes v.mem)) e.geometry view enough (by rw [headerLength];exact wrote)
  have covered := (inlineStartScope e).append scope
  have last := at_inst954 e h.frame h.live h.pc
  change Path engine os.profile a.b [⟨v.rip,3,[]⟩] v (inst954 v) at last
  rw [h.pc] at last
  have pc : (inst954 v).rip = a.b.entry+957 := by
    change v.rip+3 = _
    rw [h.pc,BitVec.add_assoc];rfl
  exact ⟨_,(setup.append run).append last,covered.append (inlineFinishScope e),⟨h.frame,pc,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,dst,state⟩

end Quic.FramesOut.X86_64
