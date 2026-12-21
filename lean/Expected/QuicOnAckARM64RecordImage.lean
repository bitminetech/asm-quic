import Expected.QuicOnAckARM64Platform
import Expected.QuicRecordAtARM64Baseline

namespace Quic.OnAck.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnAck.Registered
open Quic.TPRead.Registered (readsImage)

def recordText (b : Buffers) : Region := ⟨b.child .recordAt,48⟩

structure RecordImage {os : OS} (a : Invocation os) : Prop where
  valid : (recordText a.b).Valid
  fixed : ∀ v, (recordText a.b).Contains v → untouched os.profile a.b v
  child : RecordAt.ARM64.HasImage (a.b.child .recordAt) a.initial.mem

def recordOS : OS → RecordAt.ARM64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def recordLoad {os : OS} (l : Load os.profile) : Load (recordOS os).profile := by
  cases os <;> exact l

def recordRaw (b : Buffers) (s t : Arm64.State) : Prop :=
  RecordAt.ARM64.CountedSteps (RecordAt.ARM64.program (b.child .recordAt)) 12 s t

end Quic.OnAck.ARM64
