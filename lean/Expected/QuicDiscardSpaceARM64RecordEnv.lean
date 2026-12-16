import Expected.QuicDiscardSpaceRecordImage
import Expected.QuicDropSpaceRecordsARM64Baseline
import Expected.QuicDiscardSpaceARM64Invocation
import Expected.QuicDiscardSpaceSites
import Expected.QuicSpaceARM64

namespace Quic.DiscardSpace.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

def recordOS : OS → DropSpaceRecords.ARM64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

theorem record_profile (os : OS) : (recordOS os).profile = os.profile := by
  cases os <;> rfl

structure RecordEnv {os : OS} {l : Load os.profile} (a : Invocation os) (d : Children l) : Prop where
  text : RecordImage (buffers a) d a.initial.mem.read8 (fun v => a.initial.mem.canExec v 1 = true)

  body : let b := recordBuffers (buffers a) d
         DropSpaceRecords.ARM64.ImageAt b.base a.initial.mem DropSpaceRecords.ARM64.body
  record : RecordAt.ARM64.HasImage ((d.load .records).actualEntry-720) a.initial.mem
  space : Space.ARM64.HasImage ((d.load .records).actualEntry-2816) a.initial.mem
  tidy : RingTidy.ARM64.HasImage ((d.load .records).actualEntry-80) a.initial.mem
  areas : let b := recordBuffers (buffers a) d
          ∀ r ∈ [DropSpaceRecords.ARM64.caller b,
                 DropSpaceRecords.ARM64.lookupText b,
                 DropSpaceRecords.ARM64.spaceText b,
                 DropSpaceRecords.ARM64.tidyText b],
            r.Valid ∧ r.Disjoint (buffers a).ram ∧ r.Disjoint ((buffers a).stackRead os.profile) ∧
            r.size ≤ (b.ret-r.base).toNat

end Quic.DiscardSpace.Machine.ARM64
