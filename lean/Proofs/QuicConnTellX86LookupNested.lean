import Proofs.QuicConnTellX86LookupRun
import Expected.QuicConnTellX86LookupCall
import Proofs.QuicStreamAtX86

namespace Quic.ConnTell.X86_64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.ConnTell.Registered
open Quic.StreamAt.Registered (TraceEvent)
open X86

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {s t u : Cpu}


variable {a : Invocation os} {es : StreamAtLog}

theorem lookupNested (e : Loaded l a) (rest : Children Cpu)
    (atCall : engine.pc s = some (a.b.child .streamAt))
    (call : StreamAtCall (a.calls (lookupSite os.profile)) s es t)
    (key : (StreamAt.X86_64.registered (lookupOS os)).publicKey (lookupLoad (a.calls (lookupSite os.profile))) s = lookupKey os.profile a.b a.calls) :
    Route engine os.profile a.b (lookupChildren a rest) [.nested .streamAt (.inl es)] s t := by
  have usedStreamAt : used os.profile .streamAt := by
    exact List.mem_map.mpr ⟨callSite (lookupSite os.profile),List.get_mem _ _,lookupSiteKind _⟩
  have raw : lookupRaw (a.calls (lookupSite os.profile)) s t := by cases os <;> exact ⟨es,call.ran⟩
  exact .call .streamAt usedStreamAt atCall raw ⟨call,key⟩ (fun _ second => lookupUnique raw second)

theorem lookupPaired {b : Invocation os} {s' t' : Cpu} {es' : StreamAtLog}
    (left : StreamAtCall (a.calls (lookupSite os.profile)) s es t)
    (right : StreamAtCall (b.calls (lookupSite os.profile)) s' es' t')
    (same : a.b = b.b) (links : a.calls = b.calls)
    (one : (StreamAt.X86_64.registered (lookupOS os)).publicKey (lookupLoad (a.calls (lookupSite os.profile))) s = lookupKey os.profile a.b a.calls)
    (two : (StreamAt.X86_64.registered (lookupOS os)).publicKey (lookupLoad (b.calls (lookupSite os.profile))) s' = lookupKey os.profile b.b b.calls) :
    es = es' := by
  rw [← links] at right two
  rw [← same] at two
  exact left.paired right (lookupEqual os) (one.trans two.symm)

end Quic.ConnTell.X86_64
