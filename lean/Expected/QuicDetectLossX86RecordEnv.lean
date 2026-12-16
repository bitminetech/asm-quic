import Expected.QuicDetectLossX86Invocation
import Expected.QuicDetectLossSites
import Expected.QuicRecordAtX86Baseline
import Expected.QuicDetectLossKids

namespace Quic.DetectLoss.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

def recordCode {os : OS} (l : Load os.profile) : Region := ⟨l.actualEntry,41⟩

structure RecordEnv {os : OS} {l : Load os.profile} (a : Invocation os) (d : Children l) : Prop where
  valid : (recordCode (d.load .record)).Valid
  state : (buffers a).ram.Disjoint (recordCode (d.load .record))
  stack : ((buffers a).stackRead os.profile).Disjoint (recordCode (d.load .record))
  separate : ((buffers a).code os.profile).Disjoint (recordCode (d.load .record))
  child : readsImage a.initial.mem.read (d.load .record).actualEntry RecordAt.X86_64.byteImage
  window : ∀ i < 10, a.executable ((d.load .record).actualCall + BitVec.ofNat 64 i)
  executable : ∀ v, (recordCode (d.load .record)).Contains v → a.executable v ∧ canonical v = true

end Quic.DetectLoss.Machine.X86_64
