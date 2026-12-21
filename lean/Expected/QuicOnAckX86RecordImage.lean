import Expected.QuicOnAckX86Platform
import Expected.QuicRecordAtX86Baseline

namespace Quic.OnAck.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnAck.Registered
open Quic.TPRead.Registered (readsImage)

def recordText (b : Buffers) : Region := ⟨b.child .recordAt,41⟩

structure RecordImage {os : OS} (a : Invocation os) : Prop where
  valid : (recordText a.b).Valid
  fixed : ∀ v, (recordText a.b).Contains v → untouched os.profile a.b v
  child : readsImage a.initial.mem.read (a.b.child .recordAt) RecordAt.X86_64.byteImage
  executable : ∀ v, (recordText a.b).Contains v → a.executable v ∧ canonical v = true

def recordOS : OS → RecordAt.X86_64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def recordLoad {os : OS} (l : Load os.profile) : Load (recordOS os).profile := by
  cases os <;> exact l

def recordRaw (b : Buffers) (s t : Cpu) : Prop :=
  RecordAt.X86_64.runFetched (b.child .recordAt) s 10 = some t

end Quic.OnAck.X86_64
