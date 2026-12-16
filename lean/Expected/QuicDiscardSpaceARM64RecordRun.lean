import Expected.QuicDiscardSpaceARM64RecordEnv
import Expected.QuicDiscardSpaceSites
import Expected.QuicSpaceARM64

namespace Quic.DiscardSpace.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

abbrev RecordEvent := DropSpaceRecords.ARM64.Event

def recordRaw {os : OS} {l : Load os.profile} (a : Invocation os) (d : Children l) (s t : State) : Prop :=
  SetLossTimer.RFC9002.First (SetLossTimer.RFC9002.ARM64.advance) (fun u => u.pc = (recordBuffers (buffers a) d).ret) s t

def RecordRun {os : OS} {l : Load os.profile} (a : Invocation os) (d : Children l) (s : State) (es : List RecordEvent) (t : State) : Prop :=
  recordRaw a d s t ∧
    DropSpaceRecords.ARM64.Route (recordBuffers (buffers a) d) s es t

end Quic.DiscardSpace.Machine.ARM64
