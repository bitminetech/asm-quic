import Proofs.QuicPacketBuildARM64Source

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

open Quic.StreamFrame.Registered (ByteWrite)

def longLog (b : Buffers) :=
  destLog b ++ sourceSetupLog b

theorem longScope (e : Loaded l a) : Scoped os.profile a.b (longLog a.b) :=
  (destScope e).append (sourceSetupScope e)

theorem longCost {b : Buffers} (g : Geometry os.profile b) : (longLog b).length ≤ 217 := by
  rw [longLog,List.length_append]
  have := destCost g
  have : (sourceSetupLog b).length = 5 := rfl
  omega

theorem longPath (e : Loaded l a) (c : HeaderStart a s 140) (long : a.b.space ≠ 2) :
    ∃ t, Path engine os.profile a.b (longLog a.b) s t ∧ LongHead a t := by
  obtain ⟨u,head,step⟩ := destPath e c long
  obtain ⟨t,tail,result⟩ := sourceSetup e step
  exact ⟨t,head.append tail,result⟩

end Quic.PacketBuild.ARM64
