import Proofs.QuicFramesOutARM64InlineStart
import Proofs.QuicFramesOutCryptoPlan

namespace Quic.FramesOut.ARM64
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.ARM64 (read_word)
open Arm64 (ConditionHolds AddWithCarry64)
variable {n : Nat}

variable {q : Quic.FramesOut.State}


open Quic.StreamFrame.Registered (ByteWrite Placed)
open Quic.StreamRead (address)
variable {i : Nat} {base : Bytes}


def slowLog (p : Profile) (b : Buffers) (q : Quic.FramesOut.State) :=
  inlineStartLog p b ++ chunkLog b q 0 (sendCount b q % 8) (sendCount b q / 8)

theorem slowCost (b : Buffers) (q : Quic.FramesOut.State) (p : Profile) :
    (slowLog p b q).length ≤ 7*sendCount b q + 8 := by
  have start : (inlineStartLog p b).length ≤ 4 := Nat.le_of_ble_eq_true rfl
  have := chunkCost b q 0 (sendCount b q % 8) (sendCount b q / 8)
  simp only [slowLog,List.length_append]
  omega

theorem slowSame {q' : Quic.FramesOut.State} (same : Same q q') (b : Buffers) (p : Profile) :
    slowLog p b q = slowLog p b q' := by
  unfold slowLog
  rw [chunkLogSame same,sendCountSame same]

theorem slowCopy (e : Loaded l a) (before : Pointers a s 856 q)
    (go : emitCrypto a.b q = true) :
    ∃ t, Path engine os.profile a.b (slowLog os.profile a.b q) s t ∧
      Scoped os.profile a.b (slowLog os.profile a.b q) ∧ PayloadDone a t q := by
  obtain ⟨u,setup,start⟩ := startInline e before go
  obtain ⟨m,bank,view⟩ := before.state
  have room := payloadRoomOf go
  have enough : a.b.start + (headerState a.b q).app.wire.length + (payloadBytes a.b q (bytes a.initial.mem)).length ≤ 1184 := by
    rw [headerLength,room.length];exact room.fit
  obtain ⟨v,run,scope,h,wrote,dst⟩ := chunkWalk e start (tail := sendCount a.b q % 8)
    (j := sendCount a.b q / 8) (by omega) (by omega)
  have state := bank.drop.drop.extendView (u := (bytes v.mem)) e.geometry view enough (by rw [headerLength];exact wrote)
  have covered := (inlineStartScope e).append scope
  exact ⟨v,setup.append run,covered,h,dst,state⟩

end Quic.FramesOut.ARM64
