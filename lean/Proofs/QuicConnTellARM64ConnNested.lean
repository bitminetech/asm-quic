import Proofs.QuicConnTellARM64ConnRun
import Expected.QuicConnTellARM64ConnCall
import Proofs.QuicConnHandleARM64

namespace Quic.ConnTell.ARM64
variable {closing : Bool}
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.ConnTell.Registered
open Quic.ConnHandle.Registered (TraceEvent)
open Arm64

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {s t u : Arm64.State}


variable {a : Invocation os} {output : Quic.Baseline.Address} {es : ConnHandleLog}

theorem connNested (e : Loaded l a) (rest : Children Arm64.State)
    (atCall : engine.pc s = some (a.b.child .connHandle))
    (call : ConnHandleCall (a.calls (connSite os.profile closing)) s es t)
    (key : (ConnHandle.ARM64.registered (connOS os)).publicKey (connLoad (a.calls (connSite os.profile closing))) s = connKey os.profile closing a.b a.calls output) :
    Route engine os.profile a.b (connChildren a rest) [.nested .connHandle (.inl es)] s t := by
  have usedConnHandle : used os.profile .connHandle := by
    exact List.mem_map.mpr ⟨callSite (connSite os.profile closing),List.get_mem _ _,connSiteKind _ closing⟩
  have raw : connRaw (a.calls (connSite os.profile closing)) s t := by cases os <;> exact ⟨es,call.ran⟩
  have raw' : connRaw (a.calls (connSite os.profile false)) s t := by
    have same (c : Bool) : (a.calls (connSite os.profile c)).actualEntry = a.b.child .connHandle := by
      have hit := e.located.child (connSite os.profile c)
      rw [connSiteKind] at hit
      exact hit.symm
    unfold connRaw at *
    rw [same,← same closing]
    exact raw
  exact .call .connHandle usedConnHandle atCall raw' ⟨closing,output,call,key⟩ (fun _ second => connUnique raw' second)

theorem connPaired {b : Invocation os} {s' t' : Arm64.State} {es' : ConnHandleLog}
    (left : ConnHandleCall (a.calls (connSite os.profile closing)) s es t)
    (right : ConnHandleCall (b.calls (connSite os.profile closing)) s' es' t')
    (same : a.b = b.b) (links : a.calls = b.calls)
    (one : (ConnHandle.ARM64.registered (connOS os)).publicKey (connLoad (a.calls (connSite os.profile closing))) s = connKey os.profile closing a.b a.calls output)
    (two : (ConnHandle.ARM64.registered (connOS os)).publicKey (connLoad (b.calls (connSite os.profile closing))) s' = connKey os.profile closing b.b b.calls output) :
    es = es' := by
  rw [← links] at right two
  rw [← same] at two
  exact left.paired right (connEqual os) (one.trans two.symm)

end Quic.ConnTell.ARM64
