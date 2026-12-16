import Expected.QuicRefAckedX86Entry
import Expected.QuicRefAckedSites
import Expected.QuicRefStreamX86

namespace Quic.RefAcked.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefAcked.Registered

def findCode {os : OS} (l : Load os.profile) : Region := ⟨l.actualEntry,63⟩

structure FindEnv {os : OS} {l : Load os.profile} (a : Invocation os) (d : Children l) : Prop where
  valid : (findCode (d.load .find)).Valid
  state : (buffers a).ram.Disjoint (findCode (d.load .find))
  stack : ((buffers a).stackRead os.profile).Disjoint (findCode (d.load .find))
  separate : ((buffers a).code os.profile).Disjoint (findCode (d.load .find))
  child : readsImage a.initial.mem.read (d.load .find).actualEntry (RefStream.Registered.image os.profile)
  executable : ∀ v, (findCode (d.load .find)).Contains v → a.executable v ∧ canonical v = true

end Quic.RefAcked.X86_64
