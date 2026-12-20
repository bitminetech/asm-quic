import Proofs.QuicFramesOutARM64ErrorLoad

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

open Quic.StreamFrame.Registered (ByteWrite Placed)

theorem dataRoom (a : Invocation os) : putRoom os.profile (dataSlots a) := by
  cases os <;> simp [putRoom,dataSlots,saved,bodyStart,Quic.HeapAlloc.ARM64.OS.profile]

noncomputable def errorTrace (α : Type) (p : Profile) (b : Buffers) :
    List (Observation (Sum PutLog α)) :=
  ((tagLog b ++ errorLoadLog b ++ stageErrorLog p b).map Observation.step) ++
  ([.step (callEvent b .closeValue)] ++
    [.nested .varint (.inl (putLog p b (resume b .closeValue) .error))])

theorem throughError (e : Loaded l a) (z : PutImage a) (rest : Children Arm64.State)
    (h : Opened a s (choicePc a.b)) (normal : regular a.b) (fit : a.b.start+0 < 1184) :
    ∃ t m, Route engine os.profile a.b (varintChildren a rest) (errorTrace rest.Log os.profile a.b) s t ∧
      PutResult a m 1 (putSaved os.profile (a.b.atByte 1) (dataSlots a)) .error t ∧
      Placed (bytes a.initial.mem) m (a.b.atByte 0) [closeTag a.b] := by
  obtain ⟨u,m,tag,allowed,go,bank,wire⟩ := writeTag e h normal fit
  obtain ⟨v,read,next,keep,dest,num⟩ := errorLoad e go bank fit wire
  obtain ⟨w,stage,grant⟩ := stageError e next keep (dataRoom a) dest num
  obtain ⟨t,run,out⟩ := throughPut e z rest grant
  have same : fieldLog rest.Log os.profile a.b a.calls .error =
      ([Observation.step (callEvent a.b .closeValue)] ++
       [.nested .varint (.inl (putLog os.profile a.b (resume a.b .closeValue) .error))]) := by
    rw [fieldLog,← putLink e];rfl
  rw [same] at run
  refine ⟨t,m,?_,out,wire⟩
  rw [errorTrace,List.map_append,List.map_append]
  exact .append (.append (.append (.block tag allowed) (.block read (errorLoadScope e)))
    (.block stage (stageErrorScope e))) run

end Quic.FramesOut.ARM64
