import Expected.QuicConfirmFree
import Expected.QuicConfirmX86Invocation
import Expected.QuicConfirmSites
import Expected.QuicHeapFreeX86

namespace Quic.Confirm.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.Confirm.Registered

def freeOS : OS → HeapFree.X86_64.OS
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

def freeLoad {os : OS} (l : Load os.profile) : Load (freeOS os).profile := by
  cases os <;> exact l

structure FreeEnv {os : OS} {l : Load os.profile} (a : Invocation os) (d : Children l) : Prop where
  text : FreeText (buffers a) d HeapFree.X86_64.image.length

  image : HeapFree.X86_64.HasImage (d.load Site.tls).actualEntry a.initial.mem
  executable : ∀ i < HeapFree.X86_64.image.length,
    a.executable (addr (d.load Site.tls).actualEntry i)
  canonicalPC : ∀ i ∈ HeapFree.X86_64.sites,
    canonical (addr (d.load Site.tls).actualEntry i) = true
end Quic.Confirm.Machine.X86_64
