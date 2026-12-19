import Expected.QuicOnLossTimerX86Platform
import Expected.QuicRingTidyX86Trace
namespace Quic.OnLossTimer.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.OnLossTimer.Registered

def tidyCode (b : Buffers) : Region := ⟨b.child .tidy,66⟩

structure TidyEnv {os : OS} (a : Invocation os) : Prop where
  valid : (tidyCode a.b).Valid
  state : a.b.arena.Disjoint (tidyCode a.b)
  stack : (a.b.stack os.profile).Disjoint (tidyCode a.b)
  separate : (a.b.code os.profile).Disjoint (tidyCode a.b)
  image : ∀ m : Mem, (∀ v, (tidyCode a.b).Contains v → m.read v = a.initial.mem.read v) →
    RingTidy.X86_64.memoryImage (a.b.child .tidy) m = RingTidy.X86_64.byteImage
  executable : ∀ v, (tidyCode a.b).Contains v → a.executable v ∧ canonical v = true

end Quic.OnLossTimer.X86_64
