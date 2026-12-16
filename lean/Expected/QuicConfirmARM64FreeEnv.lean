import Expected.QuicConfirmFree
import Expected.QuicConfirmARM64Invocation
import Expected.QuicConfirmSites
import Expected.QuicHeapFreeARM64

namespace Quic.Confirm.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.Confirm.Registered

def freeOS : OS → HeapFree.ARM64.OS
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

def freeLoad {os : OS} (l : Load os.profile) : Load (freeOS os).profile := by
  cases os <;> exact l

structure FreeEnv {os : OS} {l : Load os.profile} (a : Invocation os) (d : Children l) : Prop where
  text : FreeText (buffers a) d HeapFree.ARM64.image.length

  image : HeapFree.ARM64.HasImage (d.load Site.tls).actualEntry a.initial.mem
  wrapper : readsImage a.initial.mem.read8 (buffers a).entry (fetchImage os.profile)
end Quic.Confirm.Machine.ARM64
