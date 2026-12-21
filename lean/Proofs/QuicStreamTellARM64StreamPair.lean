import Proofs.QuicStreamTellARM64StreamRun

namespace Quic.StreamTell.ARM64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.StreamTell.Registered
open Quic.Handle.Registered (TraceEvent)
open Arm64

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {a : Invocation os} {l inner : Load os.profile} {s t u : Arm64.State}
  {i : Fin 5} {out : Quic.Baseline.Address} {es : StreamLog}

theorem streamTotal (start : StreamHandle.ARM64.Entry (handleOS os) (handleLoad (a.calls (streamSite os.profile i))) (handleLoad inner) s)
    (args : StreamHandle.ARM64.argument s 0 = a.b.arena ∧ StreamHandle.ARM64.argument s 1 = a.b.stream ∧
    StreamHandle.ARM64.argument s 2 = out ∧ s.sp = childSP os.profile a.b) :
    ∃ es t, StreamRun a inner i out s t es := by
  obtain ⟨t,run⟩ := (StreamHandle.ARM64.complete _ _ _ _ start).1
  exact ⟨_,t,⟨start⟩,run,args⟩

theorem StreamRun.pair {other : Invocation os} {u v : Arm64.State} {fs : StreamLog}
    (one : StreamRun a inner i out s t es) (two : StreamRun other inner i out u v fs)
    (same : a.b = other.b) (links : a.calls = other.calls) : es = fs := by
  have matched := (StreamHandle.ARM64.equal (handleOS os)).publicControlAndAddresses
  obtain ⟨e⟩ := one.entry
  obtain ⟨f⟩ := two.entry
  rw [matched.1 _ _ _ _ _ e one.ran,matched.1 _ _ _ _ _ f two.ran,links]
  apply matched.2
  obtain ⟨x0,x1,x2,sp⟩ := one.args
  obtain ⟨y0,y1,y2,sp'⟩ := two.args
  simp only [StreamHandle.ARM64.PublicInputs,x0,x1,x2,sp,y0,y1,y2,sp',same]

end Quic.StreamTell.ARM64
