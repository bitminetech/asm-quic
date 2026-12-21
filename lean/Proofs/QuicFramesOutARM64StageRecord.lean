import Proofs.QuicFramesOutARM64PointRef
import Proofs.QuicFramesOutARM64PackRef
import Proofs.QuicFramesOutARM64SentWrite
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


open Quic.StreamFree.Registered (written)
variable {t : Arm64.State}

def stageRecordLog (p : Profile) (b : Buffers) :=
  (((commitCursorLog p b ++ sentWriteLog p b) ++ packRefLog p b) ++
    storeRefLog p b) ++ pointRefLog p b

theorem stageRecordScope (e : Loaded l a) :
    Scoped os.profile a.b (stageRecordLog os.profile a.b) :=
  ((((commitCursorScope e).append (sentWriteScope e)).append (packRefScope e)).append
    (storeRefScope e)).append (pointRefScope e)

theorem stageRecord (e : Loaded l a) (before : PayloadDone a s q)
    (go : emitCrypto a.b q = true) :
    ∃ t m, Path engine os.profile a.b (stageRecordLog os.profile a.b) s t ∧
      BeforeRecord a m (payloadEnd a.b q) (refWord a.b q) t ∧
      DataView os.profile a.b (bytes a.initial.mem) m (incremented a.b q (bytes a.initial.mem)) ∧
      RecordData a.b m q.app.gate.referenceCount := by
  obtain ⟨m,bank,view⟩ := before.state
  obtain ⟨u,r0,h0,mem⟩ := commitCursor e before
  rw [← mem] at bank
  obtain ⟨v,r1,h1,left,right,newBank⟩ := sentWrite (q := q) e h0 bank
  obtain ⟨w,r2,h2,same,one,value⟩ := packRef (q := q) e h1 left right
  rw [← same] at newBank
  obtain ⟨y,r3,h3,refBank⟩ := storeRef e h2 newBank one value
  obtain ⟨t,r4,ready⟩ := pointRef e h3 refBank
  have next := cryptoStep (q := q) view e.geometry
  exact ⟨t,_,(((r0.append r1).append r2).append r3).append r4,ready,next,
    next.used,recordRoom go⟩

end Quic.FramesOut.ARM64
