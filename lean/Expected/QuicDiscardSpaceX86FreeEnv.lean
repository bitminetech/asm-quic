import Expected.QuicDiscardSpaceFree
import Expected.QuicDiscardSpaceX86Invocation
import Expected.QuicDiscardSpaceSites
import Expected.QuicHeapFreeX86

namespace Quic.DiscardSpace.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

def freeOS : OS → HeapFree.X86_64.OS
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

def freeLoad {os : OS} (l : Load os.profile) : Load (freeOS os).profile := by
  cases os <;> exact l

structure FreeEnv {os : OS} {l : Load os.profile} (a : Invocation os) (d : Children l) : Prop where
  text : FreeText (buffers a) d HeapFree.X86_64.image.length

  image : ∀ k : BufferKind, HeapFree.X86_64.HasImage (d.load k.site).actualEntry a.initial.mem
  executable : ∀ k : BufferKind, ∀ i < HeapFree.X86_64.image.length,
    a.executable (addr (d.load k.site).actualEntry i)
  canonicalPC : ∀ k : BufferKind, ∀ i ∈ HeapFree.X86_64.sites,
    canonical (addr (d.load k.site).actualEntry i) = true
end Quic.DiscardSpace.Machine.X86_64
