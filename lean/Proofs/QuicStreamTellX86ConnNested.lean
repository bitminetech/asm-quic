import Proofs.QuicStreamTellX86ConnRun
import Expected.QuicStreamTellX86ConnCall
import Proofs.QuicConnHandleX86

namespace Quic.StreamTell.X86_64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.StreamTell.Registered
open Quic.ConnHandle.Registered (TraceEvent)
open X86

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {s t u : Cpu}


variable {a : Invocation os} {output : Quic.Baseline.Address} {es : ConnHandleLog}

theorem connNested (_e : Loaded l a) (rest : Children Cpu)
    (atCall : engine.pc s = some (a.b.child .connHandle))
    (call : ConnHandleCall (a.calls (connSite os.profile)) s es t)
    (key : (ConnHandle.X86_64.registered (connOS os)).publicKey (connLoad (a.calls (connSite os.profile))) s = connKey os.profile a.b a.calls output) :
    Route engine os.profile a.b (connChildren a rest) [.nested .connHandle (.inl es)] s t := by
  have usedConnHandle : used os.profile .connHandle := by
    exact List.mem_map.mpr ⟨callSite (connSite os.profile),List.get_mem _ _,connSiteKind _⟩
  have raw : connRaw (a.calls (connSite os.profile)) s t := by cases os <;> exact ⟨es,call.ran⟩
  exact .call .connHandle usedConnHandle atCall raw ⟨output,call,key⟩ (fun _ second => connUnique raw second)

theorem connPaired {b : Invocation os} {s' t' : Cpu} {es' : ConnHandleLog}
    (left : ConnHandleCall (a.calls (connSite os.profile)) s es t)
    (right : ConnHandleCall (b.calls (connSite os.profile)) s' es' t')
    (same : a.b = b.b) (links : a.calls = b.calls)
    (one : (ConnHandle.X86_64.registered (connOS os)).publicKey (connLoad (a.calls (connSite os.profile))) s = connKey os.profile a.b a.calls output)
    (two : (ConnHandle.X86_64.registered (connOS os)).publicKey (connLoad (b.calls (connSite os.profile))) s' = connKey os.profile b.b b.calls output) :
    es = es' := by
  rw [← links] at right two
  rw [← same] at two
  exact left.paired right (connEqual os) (one.trans two.symm)

end Quic.StreamTell.X86_64
