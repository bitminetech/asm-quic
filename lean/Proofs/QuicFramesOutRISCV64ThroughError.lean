import Proofs.QuicFramesOutRISCV64ErrorLoad

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
variable {n : Nat}

open Quic.StreamFrame.Registered (ByteWrite Placed)

theorem dataRoom (a : Invocation) : putRoom .linuxRV (dataSlots a) := by
  simp [putRoom,dataSlots,saved,bodyStart]

noncomputable def errorTrace (α : Type) (b : Buffers) :
    List (Observation (Sum PutLog α)) :=
  ((tagLog b ++ errorLoadLog b ++ stageErrorLog .linuxRV b).map Observation.step) ++
  ([.step (callEvent b .closeValue)] ++
    [.nested .varint (.inl (putLog .linuxRV b (resume b .closeValue) .error))])

theorem throughError (e : Loaded l a) (z : PutImage a) (rest : Children RAMMachine)
    (h : Opened l a s (choicePc a.b)) (normal : regular a.b) (fit : a.b.start+0 < 1184) :
    ∃ t m, Route engine .linuxRV a.b (varintChildren a z rest) (errorTrace rest.Log a.b) s t ∧
      PutResult l a m 0 (putSaved .linuxRV (a.b.atByte 1) (dataSlots a)) .error t ∧
      Placed (bytes a a.initial) m (a.b.atByte 0) [closeTag a.b] := by
  obtain ⟨u,m,tag,allowed,go,bank,wire⟩ := writeTag e h normal fit
  obtain ⟨v,read,next,keep,dest,num⟩ := errorLoad e go bank fit wire
  obtain ⟨w,stage,grant⟩ := stageError e next keep (dataRoom a) dest num
  obtain ⟨t,run,out⟩ := throughPut e z rest grant
  have same : fieldLog rest.Log a.b a.calls .error =
      ([Observation.step (callEvent a.b .closeValue)] ++
       [.nested .varint (.inl (putLog .linuxRV a.b (resume a.b .closeValue) .error))]) := by
    rw [fieldLog,← putLink e];rfl
  rw [same] at run
  refine ⟨t,m,?_,out,wire⟩
  rw [errorTrace,List.map_append,List.map_append]
  exact .append (.append (.append (.block tag allowed) (.block read (errorLoadScope e)))
    (.block stage (stageErrorScope e))) run

end Quic.FramesOut.RISCV64
