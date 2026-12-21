import Proofs.QuicFramesOutRISCV64PointRef
import Proofs.QuicFramesOutRISCV64PackRef
import Proofs.QuicFramesOutRISCV64SentWrite
import Proofs.QuicFramesOutRISCV64MoveUtil
import Proofs.QuicFramesOutCryptoPlan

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

open Quic.HeapFree.RISCV64 (Condition)

variable {q : Quic.FramesOut.State}


open Quic.StreamFree.Registered (written)
variable {t : RAMMachine}

def stageRecordLog (b : Buffers) :=
  (((commitCursorLog b ++ sentWriteLog b) ++ packRefLog b) ++
    storeRefLog b) ++ pointRefLog b

theorem stageRecordScope (e : Loaded l a) :
    Scoped .linuxRV a.b (stageRecordLog a.b) :=
  ((((commitCursorScope e).append (sentWriteScope e)).append (packRefScope e)).append
    (storeRefScope e)).append (pointRefScope e)

theorem stageRecord (e : Loaded l a) (before : PayloadDone l a s q)
    (go : emitCrypto a.b q = true) :
    ∃ t m, Path engine .linuxRV a.b (stageRecordLog a.b) s t ∧
      BeforeRecord l a m (payloadEnd a.b q) (refWord a.b q) t ∧
      DataView .linuxRV a.b (bytes a a.initial) m (incremented a.b q (bytes a a.initial)) ∧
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

end Quic.FramesOut.RISCV64
