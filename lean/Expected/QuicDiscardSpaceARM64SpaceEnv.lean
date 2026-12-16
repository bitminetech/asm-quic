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

def spaceCode {os : OS} (l : Load os.profile) : Region := ⟨l.actualEntry,28⟩

structure SpaceEnv {os : OS} {l : Load os.profile} (a : Invocation os) (d : Children l) : Prop where
  valid : (spaceCode (d.load .space)).Valid
  state : (buffers a).ram.Disjoint (spaceCode (d.load .space))
  stack : ((buffers a).stackRead os.profile).Disjoint (spaceCode (d.load .space))
  separate : ((buffers a).code os.profile).Disjoint (spaceCode (d.load .space))
  child : Space.ARM64.HasImage (d.load .space).actualEntry a.initial.mem
  window : a.initial.mem.canExec (d.load .space).actualCall 8 = true
  wrapper : readsImage a.initial.mem.read8 (buffers a).entry (fetchImage os.profile)

end Quic.DiscardSpace.Machine.ARM64
