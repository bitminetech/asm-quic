import Proofs.QuicConnTellRISCV64LookupRun
import Expected.QuicConnTellRISCV64LookupCall
import Proofs.QuicStreamAtRV

noncomputable section
namespace Quic.ConnTell.RISCV64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.ConnTell.Registered
open Quic.StreamAt.Registered (TraceEvent)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000



variable {l : Load .linuxRV} {s t u : RAMMachine}


variable {a : Invocation} {es : StreamAtLog}

theorem lookupNested {ctx : StreamAt.RISCV64.Context} (e : Loaded l a) (rest : Children RAMMachine)
    (atCall : engine.pc s = some (a.b.child .streamAt))
    (call : StreamAtCall (a.calls (lookupSite .linuxRV)) ctx s es t)
    (key : StreamAt.RISCV64.registered.publicKey (a.calls (lookupSite .linuxRV)) ⟨ctx,s⟩ = lookupKey .linuxRV a.b a.calls) :
    Route engine .linuxRV a.b (lookupChildren a rest) [.nested .streamAt (.inl es)] s t := by
  have usedStreamAt : used .linuxRV .streamAt := by
    exact List.mem_map.mpr ⟨callSite (lookupSite .linuxRV),List.get_mem _ _,lookupSiteKind _⟩
  have raw : lookupRaw (a.calls (lookupSite .linuxRV)) s t := call.ran.2.1
  exact .call .streamAt usedStreamAt atCall raw ⟨ctx,call,key⟩ (fun _ second => lookupUnique raw second)

theorem lookupPaired {b : Invocation} {ctx ctx₂ : StreamAt.RISCV64.Context} {s' t' : RAMMachine} {es' : StreamAtLog}
    (left : StreamAtCall (a.calls (lookupSite .linuxRV)) ctx s es t)
    (right : StreamAtCall (b.calls (lookupSite .linuxRV)) ctx₂ s' es' t')
    (same : a.b = b.b) (links : a.calls = b.calls)
    (one : StreamAt.RISCV64.registered.publicKey (a.calls (lookupSite .linuxRV)) ⟨ctx,s⟩ = lookupKey .linuxRV a.b a.calls)
    (two : StreamAt.RISCV64.registered.publicKey (b.calls (lookupSite .linuxRV)) ⟨ctx₂,s'⟩ = lookupKey .linuxRV b.b b.calls) :
    es = es' := by
  rw [← links] at right two
  rw [← same] at two
  exact left.paired right StreamAt.RISCV64.linux_equal (one.trans two.symm)

end Quic.ConnTell.RISCV64
