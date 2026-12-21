import Proofs.QuicConnTellARM64LookupRun
import Expected.QuicConnTellARM64LookupCall
import Proofs.QuicStreamAtARM64

namespace Quic.ConnTell.ARM64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.ConnTell.Registered
open Quic.StreamAt.Registered (TraceEvent)
open Arm64

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {s t u : Arm64.State}


variable {a : Invocation os} {es : StreamAtLog}

theorem lookupNested (e : Loaded l a) (rest : Children Arm64.State)
    (atCall : engine.pc s = some (a.b.child .streamAt))
    (call : StreamAtCall (a.calls (lookupSite os.profile)) s es t)
    (key : (StreamAt.ARM64.registered (lookupOS os)).publicKey (lookupLoad (a.calls (lookupSite os.profile))) s = lookupKey os.profile a.b a.calls) :
    Route engine os.profile a.b (lookupChildren a rest) [.nested .streamAt (.inl es)] s t := by
  have usedStreamAt : used os.profile .streamAt := by
    exact List.mem_map.mpr ⟨callSite (lookupSite os.profile),List.get_mem _ _,lookupSiteKind _⟩
  have raw : lookupRaw (a.calls (lookupSite os.profile)) s t := by cases os <;> exact ⟨es,call.ran⟩
  exact .call .streamAt usedStreamAt atCall raw ⟨call,key⟩ (fun _ second => lookupUnique raw second)

theorem lookupPaired {b : Invocation os} {s' t' : Arm64.State} {es' : StreamAtLog}
    (left : StreamAtCall (a.calls (lookupSite os.profile)) s es t)
    (right : StreamAtCall (b.calls (lookupSite os.profile)) s' es' t')
    (same : a.b = b.b) (links : a.calls = b.calls)
    (one : (StreamAt.ARM64.registered (lookupOS os)).publicKey (lookupLoad (a.calls (lookupSite os.profile))) s = lookupKey os.profile a.b a.calls)
    (two : (StreamAt.ARM64.registered (lookupOS os)).publicKey (lookupLoad (b.calls (lookupSite os.profile))) s' = lookupKey os.profile b.b b.calls) :
    es = es' := by
  rw [← links] at right two
  rw [← same] at two
  exact left.paired right (lookupEqual os) (one.trans two.symm)

end Quic.ConnTell.ARM64
