import Expected.QuicDiscardSpaceX86RecordEnv
import Expected.QuicDiscardSpaceSites
import Expected.QuicSpaceX86

namespace Quic.DiscardSpace.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

abbrev RecordEvent := DropSpaceRecords.X86_64.Access

def recordRaw {os : OS} {l : Load os.profile} (a : Invocation os) (d : Children l) (s t : Cpu) : Prop :=
  SetLossTimer.RFC9002.First (DropSpaceRecords.X86_64.advance (recordBuffers (buffers a) d).base) (fun u => u.rip = (recordBuffers (buffers a) d).ret) s t

def RecordRun {os : OS} {l : Load os.profile} (a : Invocation os) (d : Children l) (s : Cpu) (es : List RecordEvent) (t : Cpu) : Prop :=
  recordRaw a d s t ∧
    DropSpaceRecords.X86_64.Route (recordBuffers (buffers a) d).base s es t

end Quic.DiscardSpace.Machine.X86_64
