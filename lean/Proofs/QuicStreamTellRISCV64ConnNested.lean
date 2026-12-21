import Proofs.QuicStreamTellRISCV64ConnRun
import Expected.QuicStreamTellRISCV64ConnCall
import Proofs.QuicConnHandleRV

noncomputable section
namespace Quic.StreamTell.RISCV64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.StreamTell.Registered
open Quic.ConnHandle.Registered (TraceEvent)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000



variable {l : Load .linuxRV} {s t u : RAMMachine}


variable {a : Invocation} {output : Quic.Baseline.Address} {es : ConnHandleLog}

theorem connNested {ctx : ConnHandle.RISCV64.Context} (_e : Loaded l a) (rest : Children RAMMachine)
    (atCall : engine.pc s = some (a.b.child .connHandle))
    (call : ConnHandleCall (a.calls (connSite .linuxRV)) ctx s es t)
    (key : ConnHandle.RISCV64.registered.publicKey (a.calls (connSite .linuxRV)) ⟨ctx,s⟩ = connKey .linuxRV a.b a.calls output) :
    Route engine .linuxRV a.b (connChildren a rest) [.nested .connHandle (.inl es)] s t := by
  have usedConnHandle : used .linuxRV .connHandle := by
    exact List.mem_map.mpr ⟨callSite (connSite .linuxRV),List.get_mem _ _,connSiteKind _⟩
  have raw : connRaw (a.calls (connSite .linuxRV)) s t := call.ran.2.1
  exact .call .connHandle usedConnHandle atCall raw ⟨output,ctx,call,key⟩ (fun _ second => connUnique raw second)

theorem connPaired {b : Invocation} {ctx ctx₂ : ConnHandle.RISCV64.Context} {s' t' : RAMMachine} {es' : ConnHandleLog}
    (left : ConnHandleCall (a.calls (connSite .linuxRV)) ctx s es t)
    (right : ConnHandleCall (b.calls (connSite .linuxRV)) ctx₂ s' es' t')
    (same : a.b = b.b) (links : a.calls = b.calls)
    (one : ConnHandle.RISCV64.registered.publicKey (a.calls (connSite .linuxRV)) ⟨ctx,s⟩ = connKey .linuxRV a.b a.calls output)
    (two : ConnHandle.RISCV64.registered.publicKey (b.calls (connSite .linuxRV)) ⟨ctx₂,s'⟩ = connKey .linuxRV b.b b.calls output) :
    es = es' := by
  rw [← links] at right two
  rw [← same] at two
  exact left.paired right ConnHandle.RISCV64.linux_equal (one.trans two.symm)

end Quic.StreamTell.RISCV64
