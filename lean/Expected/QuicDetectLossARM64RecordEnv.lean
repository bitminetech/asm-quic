import Expected.QuicDetectLossARM64Invocation
import Expected.QuicDetectLossSites
import Expected.QuicRecordAtARM64Baseline
import Expected.QuicDetectLossKids

namespace Quic.DetectLoss.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

def recordCode {os : OS} (l : Load os.profile) : Region := ⟨l.actualEntry,48⟩

structure RecordEnv {os : OS} {l : Load os.profile} (a : Invocation os) (d : Children l) : Prop where
  valid : (recordCode (d.load .record)).Valid
  state : (buffers a).ram.Disjoint (recordCode (d.load .record))
  stack : ((buffers a).stackRead os.profile).Disjoint (recordCode (d.load .record))
  separate : ((buffers a).code os.profile).Disjoint (recordCode (d.load .record))
  child : RecordAt.ARM64.HasImage (d.load .record).actualEntry a.initial.mem
  window : a.initial.mem.canExec (d.load .record).actualCall 4 = true
  resume : a.initial.mem.canExec ((d.load .record).actualCall+4) 4 = true
  wrapper : readsImage a.initial.mem.read8 (buffers a).entry (fetchImage os.profile)

end Quic.DetectLoss.Machine.ARM64
