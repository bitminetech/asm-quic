import Expected.QuicDiscardSpaceRecordImage
import Expected.QuicDropSpaceRecordsX86Baseline
import Expected.QuicDiscardSpaceX86Invocation
import Expected.QuicDiscardSpaceSites
import Expected.QuicSpaceX86

namespace Quic.DiscardSpace.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

def recordOS : OS → RecordAt.X86_64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

theorem record_profile (os : OS) : (recordOS os).profile = os.profile := by
  cases os <;> rfl

structure RecordEnv {os : OS} {l : Load os.profile} (a : Invocation os) (d : Children l) : Prop where
  text : RecordImage (buffers a) d a.initial.mem.read a.executable

  image : DropSpaceRecords.X86_64.Code (recordBuffers (buffers a) d) a.initial.mem
  outside : DropSpaceRecords.X86_64.Outside (recordBuffers (buffers a) d)
  areas : let b := recordBuffers (buffers a) d
          ∀ r ∈ [DropSpaceRecords.X86_64.caller b,
                 DropSpaceRecords.X86_64.recordCode b,
                 DropSpaceRecords.X86_64.spaceCode b,
                 DropSpaceRecords.X86_64.tidyCode b],
            r.Valid ∧ r.Disjoint (buffers a).ram ∧ r.Disjoint ((buffers a).stackRead os.profile) ∧
            DropSpaceRecords.X86_64.Canon r ∧
            ∀ i < r.size, a.executable (addr r.base i)

end Quic.DiscardSpace.Machine.X86_64
