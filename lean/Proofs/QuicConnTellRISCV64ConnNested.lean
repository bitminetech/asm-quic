import Proofs.QuicConnTellRISCV64ConnRun
import Expected.QuicConnTellRISCV64ConnCall
import Proofs.QuicConnHandleRV

noncomputable section
namespace Quic.ConnTell.RISCV64
variable {closing : Bool}
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.ConnTell.Registered
open Quic.ConnHandle.Registered (TraceEvent)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000



variable {l : Load .linuxRV} {s t u : RAMMachine}


variable {a : Invocation} {output : Quic.Baseline.Address} {es : ConnHandleLog}

theorem connNested {ctx : ConnHandle.RISCV64.Context} (e : Loaded l a) (rest : Children RAMMachine)
    (atCall : engine.pc s = some (a.b.child .connHandle))
    (call : ConnHandleCall (a.calls (connSite .linuxRV closing)) ctx s es t)
    (key : ConnHandle.RISCV64.registered.publicKey (a.calls (connSite .linuxRV closing)) ⟨ctx,s⟩ = connKey .linuxRV closing a.b a.calls output) :
    Route engine .linuxRV a.b (connChildren a rest) [.nested .connHandle (.inl es)] s t := by
  have usedConnHandle : used .linuxRV .connHandle := by
    exact List.mem_map.mpr ⟨callSite (connSite .linuxRV closing),List.get_mem _ _,connSiteKind _ closing⟩
  have raw : connRaw (a.calls (connSite .linuxRV closing)) s t := call.ran.2.1
  have raw' : connRaw (a.calls (connSite .linuxRV false)) s t := by
    exact raw
  exact .call .connHandle usedConnHandle atCall raw' ⟨closing,output,ctx,call,key⟩ (fun _ second => connUnique raw' second)

theorem connPaired {b : Invocation} {ctx ctx₂ : ConnHandle.RISCV64.Context} {s' t' : RAMMachine} {es' : ConnHandleLog}
    (left : ConnHandleCall (a.calls (connSite .linuxRV closing)) ctx s es t)
    (right : ConnHandleCall (b.calls (connSite .linuxRV closing)) ctx₂ s' es' t')
    (same : a.b = b.b) (links : a.calls = b.calls)
    (one : ConnHandle.RISCV64.registered.publicKey (a.calls (connSite .linuxRV closing)) ⟨ctx,s⟩ = connKey .linuxRV closing a.b a.calls output)
    (two : ConnHandle.RISCV64.registered.publicKey (b.calls (connSite .linuxRV closing)) ⟨ctx₂,s'⟩ = connKey .linuxRV closing b.b b.calls output) :
    es = es' := by
  rw [← links] at right two
  rw [← same] at two
  exact left.paired right ConnHandle.RISCV64.linux_equal (one.trans two.symm)

end Quic.ConnTell.RISCV64
