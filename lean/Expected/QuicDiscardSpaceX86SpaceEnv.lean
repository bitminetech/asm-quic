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

def spaceCode {os : OS} (l : Load os.profile) : Region := ⟨l.actualEntry,22⟩

structure SpaceEnv {os : OS} {l : Load os.profile} (a : Invocation os) (d : Children l) : Prop where
  valid : (spaceCode (d.load .space)).Valid
  state : (buffers a).ram.Disjoint (spaceCode (d.load .space))
  stack : ((buffers a).stackRead os.profile).Disjoint (spaceCode (d.load .space))
  separate : ((buffers a).code os.profile).Disjoint (spaceCode (d.load .space))
  child : readsImage a.initial.mem.read (d.load .space).actualEntry (Space.Registered.image os.profile)
  window : ∀ i < 10, a.executable ((d.load .space).actualCall + BitVec.ofNat 64 i)
  executable : ∀ v, (spaceCode (d.load .space)).Contains v → a.executable v ∧ canonical v = true

end Quic.DiscardSpace.Machine.X86_64
