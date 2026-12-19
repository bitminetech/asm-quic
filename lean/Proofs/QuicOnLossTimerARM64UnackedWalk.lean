import Proofs.QuicOnLossTimerARM64Rewind
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.ARM64

open Arm64
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}


abbrev UnackedEvents := List CryptoUnacked.Access
variable {c : Children State} {pack : UnackedEvents → c.Log} {r : SentRing}

structure SupportsUnacked (a : Invocation os) (c : Children State)
    (pack : UnackedEvents → c.Log) : Prop where
  raw : ∀ s t, c.run .unacked s t ↔
    unackedRaw (a.b.child .unacked) (a.b.resume os.profile 8) s t
  witnessed : ∀ q r s t log, UnackedLog a q r s log t → c.witness .unacked s t (pack log)

def UnackedEventsFor (a : Invocation os) (q : Space) (r : SentRing) (es : UnackedEvents) : Prop :=
  ∃ s t, UnackedLog a q r s es t

theorem UnackedEventsFor.unique {es fs} (h : UnackedEventsFor a q r es)
    (k : UnackedEventsFor a q r fs) : es = fs := by
  obtain ⟨_,_,l⟩ := h
  obtain ⟨_,_,w⟩ := k
  exact l.same w

def unackedPath (pack : UnackedEvents → c.Log) (a : Invocation os) (q : Space) (es : UnackedEvents) :=
  ((unackedSendLog a.b).map Observation.step ++ [.nested .unacked (pack es)]) ++
    (rewindLog os a.b q).map Observation.step

theorem callUnacked (e : Loaded load a) (z : UnackedEnv a) (links : SupportsUnacked a c pack)
    (input : SentInput a.b (original a) q r) (nonapp : q ≠ .application)
    (h : Pending a q 436 (posted a.b (original a) q) s) :
    ∃ es t, UnackedEventsFor a q r es ∧ Walk a c (unackedPath (c := c) pack a q es) s t ∧
      Updated a t 468 (rewound a.b (original a) q r) := by
  obtain ⟨u,ru,start,held⟩ := unackedSend e h
  obtain ⟨es,v,report,raw,ev⟩ := start.evidence e z input nonapp
  obtain ⟨t,rt,ret⟩ := rewind e (ev.back e start held) nonapp
  have pc : engine.pc u = some (a.b.child .unacked) := congrArg some start.pc
  have call : Walk a c [.nested .unacked (pack es)] u v :=
    .call .unacked pc ((links.raw _ _).mpr raw) (links.witnessed _ _ _ _ _ report)
      (fun _ other => unacked_unique raw ((links.raw _ _).mp other))
  exact ⟨es,t,⟨u,v,report⟩,((tracked ru (unackedSendScope e)).append call).append
    (tracked rt (rewindScope e q)),ret⟩

end Quic.OnLossTimer.ARM64
