import Expected.QuicRefAckedARM64Entry
import Expected.QuicRefAckedSites
import Expected.QuicRefStreamARM64

namespace Quic.RefAcked.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RefAcked.Registered

def findCode {os : OS} (l : Load os.profile) : Region := ⟨l.actualEntry,84⟩

structure FindEnv {os : OS} {l : Load os.profile} (a : Invocation os) (d : Children l) : Prop where
  valid : (findCode (d.load .find)).Valid
  state : (buffers a).ram.Disjoint (findCode (d.load .find))
  stack : ((buffers a).stackRead os.profile).Disjoint (findCode (d.load .find))
  separate : ((buffers a).code os.profile).Disjoint (findCode (d.load .find))
  child : RefStream.ARM64.HasImage (d.load .find).actualEntry a.initial.mem
  wrapper : readsImage a.initial.mem.read8 (buffers a).entry (image os.profile)

end Quic.RefAcked.ARM64
