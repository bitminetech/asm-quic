import Proofs.QuicPacketBuildARM64InlineIter

namespace Quic.PacketBuild.ARM64
open Quic.Baseline Quic.PacketBuild.Registered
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

variable {q : Transfer}


open Quic.StreamFrame.Registered (ByteWrite Placed)
open Quic.StreamRead (address)
variable {i : Nat} {base : Bytes}


variable (j : MoveSite)

theorem inlineLoop (e : Loaded l a) (m : Inline a q base s (nextMove j n) i n) :
    ∃ t, Path engine os.profile a.b (byteLog j a.b q i n) s t ∧
      Active a t (j.off+20) a.b.cursor ∧
      reg t 26 = a.b.sprec ∧
      Placed base (bytes t.mem) (q.dst a.b) (q.data base) ∧
      reg t 0 = (q.endAt a.b) := by
  induction n generalizing i s with
  | zero => 
    have done : i = q.count := m.remaining
    refine ⟨s,.nil _,m.active,m.sprec,m.filled.complete done,?_⟩
    unfold Transfer.endAt
    rw [← done,← atByte_add]
    exact m.dst
  | succ n ih =>
    obtain ⟨u,path,step⟩ := inlineByte j e m
    obtain ⟨t,rest,last⟩ := ih step
    exact ⟨t,path.append rest,last⟩

theorem inlineWalk (e : Loaded l a) (m : Inline a q base s (j.off+0) i n) :
    ∃ t, Path engine os.profile a.b (gateLog j a.b ++ byteLog j a.b q i n) s t ∧
      Active a t (j.off+20) a.b.cursor ∧
      reg t 26 = a.b.sprec ∧
      Placed base (bytes t.mem) (q.dst a.b) (q.data base) ∧
      reg t 0 = (q.endAt a.b) := by
  obtain ⟨u,path,step⟩ := inlineGate j e m
  obtain ⟨t,rest,last⟩ := inlineLoop j e step
  exact ⟨t,path.append rest,last⟩

end Quic.PacketBuild.ARM64
