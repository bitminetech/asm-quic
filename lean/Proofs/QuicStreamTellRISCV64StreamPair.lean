import Proofs.QuicStreamTellRISCV64StreamRun

noncomputable section
namespace Quic.StreamTell.RISCV64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.StreamTell.Registered
open Quic.Handle.Registered (TraceEvent)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {a : Invocation} {l inner : Load .linuxRV} {s t u : RAMMachine}
  {i : Fin 5} {out : Quic.Baseline.Address} {es : StreamLog}

theorem streamTotal (start : StreamHandle.RISCV64.Entry (a.calls (streamSite .linuxRV i)) inner (streamCall a i out s)) :
    ∃ es t, StreamRun a inner i out s t es := by
  obtain ⟨call,⟨t,run⟩,_⟩ := StreamHandle.RISCV64.complete _ _ _ start
  exact ⟨_,t,start,call,run⟩

theorem StreamRun.pair {other : Invocation} {u v : RAMMachine} {fs : StreamLog}
    (one : StreamRun a inner i out s t es) (two : StreamRun other inner i out u v fs)
    (same : a.b = other.b) (_links : a.calls = other.calls) : es = fs := by
  have matched := StreamHandle.RISCV64.linux_equal.publicControlAndAddresses
  obtain ⟨e,call,run⟩ := one
  obtain ⟨f,call',run'⟩ := two
  rw [matched.1 _ _ _ e call _ _ run,matched.1 _ _ _ f call' _ _ run']
  apply matched.2
  simp only [StreamHandle.RISCV64.PublicInputs,streamCall,same]

end Quic.StreamTell.RISCV64
