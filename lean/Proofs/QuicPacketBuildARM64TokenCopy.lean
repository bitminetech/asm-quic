import Proofs.QuicPacketBuildARM64TokenSetup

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

def tokenBackLog (b : Buffers) : List Event :=
  [⟨b.entry+372,4,[]⟩]

theorem tokenBackScope (e : Loaded l a) : Scoped os.profile a.b (tokenBackLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 372)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def tokenCopyLog (b : Buffers) :=
  tokenTestLog b ++ if retryCount b = 0 then [] else
    tokenSetupLog b ++ copyLog .token b (tokenMove b) ++ tokenBackLog b

theorem tokenCopyScope (e : Loaded l a) (ok : retryCount a.b ≤ retryBudget a.b) :
    Scoped os.profile a.b (tokenCopyLog a.b) := by
  refine (tokenTestScope e).append ?_
  split
  · exact .empty
  · exact ((tokenSetupScope e).append (copyScope (j := .token) e (e.geometry.tokenRoom ok))).append
      (tokenBackScope e)

theorem tokenCopyCost (b : Buffers) (ok : retryCount b ≤ retryBudget b) :
    (tokenCopyLog b).length ≤ 8140 := by
  have h := copyCost .token b (tokenMove b)
  have eq : (tokenMove b).count = retryCount b := rfl
  have : (tokenTestLog b).length = 2 := rfl
  have : (tokenSetupLog b).length = 3 := rfl
  have : (tokenBackLog b).length = 1 := rfl
  unfold retryBudget at ok
  unfold tokenCopyLog
  split <;> simp only [List.length_append,List.length_nil] <;> omega

theorem tokenCopy (e : Loaded l a) (c : Sized a s) (ok : retryCount a.b ≤ retryBudget a.b) :
    ∃ t, Path engine os.profile a.b (tokenCopyLog a.b) s t ∧
      LengthReady a t (initialBytes a.b (bytes a.initial.mem)) := by
  obtain ⟨u,test,branch⟩ := tokenTest e c
  unfold tokenCopyLog
  by_cases z : retryCount a.b = 0
  · rw [if_pos z,List.append_nil]
    rw [if_pos z] at branch
    exact ⟨_,test,branch⟩
  rw [if_neg z] at branch
  rw [if_neg z]
  have g := e.geometry
  obtain ⟨w,setup,ready⟩ := tokenSetup e branch
  obtain ⟨v,copy,h,sprec,put,dst⟩ := copyRun e ready (g.tokenRoom ok) (sizedBytes_size _ _).symm
  rw [initialEnd a.b (bytes a.initial.mem)] at dst
  have back : Path engine os.profile a.b (tokenBackLog a.b) v (inst372 v) :=
    at_inst372 e h.frame h.live h.pc
  refine ⟨_,test.append ((setup.append copy).append back),⟨h.frame,?_,h.sp,h.arena,h.packet,h.connection,h.cursor,h.output,h.space,h.live,h.vectors,h.platform⟩,sprec,put,dst⟩
  change v.pc+4 = _
  rw [h.pc,BitVec.add_assoc];rfl

end Quic.PacketBuild.ARM64
