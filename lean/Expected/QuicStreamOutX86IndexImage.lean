import Expected.QuicStreamOutIndexCall
import Expected.QuicStreamOutX86Platform
import Expected.QuicStreamIndexX86

namespace Quic.StreamOut.X86_64

open X86
open Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open Quic.StreamOut.Registered

structure IndexImage {os : OS} (a : Invocation os) : Prop where
  region : IndexRegion os.profile a.b
  canonical : canonical (a.b.child .index) = true
  executable : ∀ i < 23, a.executable (a.b.child .index + BitVec.ofNat 64 i)
  code : StreamIndex.X86_64.memoryImage (a.b.child .index) a.initial.mem =
    StreamIndex.Registered.image os.profile

def indexGrant (os : OS) (a : Invocation os) (s : Cpu) : Prop :=
  match os, a with
  | .linux, a => Nonempty (StreamIndex.X86_64.Entry .linux (a.calls (indexSite .linuxX86)) s)
  | .windows, a => Nonempty (StreamIndex.X86_64.Entry .windows (a.calls (indexSite .windowsX86)) s)
  | .macos, a => Nonempty (StreamIndex.X86_64.Entry .macos (a.calls (indexSite .macosX86)) s)

def indexRun {os : OS} (a : Invocation os) (s : Cpu) (log : List StreamIndex.Registered.TraceEvent)
    (t : Cpu) : Prop :=
  log.length = 7 ∧ StreamIndex.X86_64.Fetched (a.calls (indexSite os.profile)).actualEntry s log t

def indexChild {os : OS} (a : Invocation os) (rest : Children Cpu) : Children Cpu :=
  withIndex rest (indexRun a) (indexGrant os a)

end Quic.StreamOut.X86_64
