import Proofs.QuicConnTellARM64Include
import Proofs.QuicConnTellScript

namespace Quic.ConnTell.ARM64
open Quic.Baseline Quic.ConnTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

open Arm64
variable {s : Arm64.State}


variable {z : VisitLinks os.profile} {t u : Arm64.State} {es fs : Trace} {j : NoticeSite}
    {n d : Nat} {α β : Script} {other : Invocation os}

def Seen (a : Invocation os) (z : VisitLinks os.profile) : Script → Trace → Prop
  | .steps events, log => log = events.map Observation.step
  | .query site, log => ∃ h, CheckedRoom a site h ∧
      log = decisionLog a site (noticeBody a (walkChildren a z)) h
  | .notify site count key, log => ∃ h, observedHandle a site (actionRecord a.b count) h ∧
      log = publishLog a (walkChildren a z) site count key h
  | .traversal q c xs tx top, log => ∃ h, WalkSeen a z tx q c [] xs top h ∧
      log = injectLog fromWalk h
  | .seq left right, log => ∃ l r, Seen a z left l ∧ Seen a z right r ∧ log = l ++ r

theorem publishSame (z : VisitLinks os.profile) (j : NoticeSite) (count key : Nat) (h : ConnHandleLog)
    (same : a.b = other.b) (links : a.calls = other.calls) :
    (publishLog a (walkChildren a z) j count key h : Trace) =
      publishLog other (walkChildren other z) j count key h := by
  cases j <;>
    simp only [publishLog,allocated,handled,filled,allocateLog,appendLog,actionTrace,connLog,
      openingLog,copyLog,copyEvents,payload,same,links] <;> rfl

theorem Seen.pair (left : Seen a z α es) (right : Seen other z α fs)
    (same : a.b = other.b) (links : a.calls = other.calls) : es = fs := by
  induction α generalizing es fs with
  | steps events =>
    rw [Seen] at left right
    exact left.trans right.symm
  | query j =>
    rw [Seen] at left right
    obtain ⟨_,l,rfl⟩ := left
    obtain ⟨_,r,rfl⟩ := right
    rw [l.same r same links]
    simp only [decisionLog,queryLog,same] <;> rfl
  | notify j count key =>
    rw [Seen] at left right
    obtain ⟨_,l,rfl⟩ := left
    obtain ⟨_,r,rfl⟩ := right
    rw [same] at l
    rw [l.same r same links]
    exact publishSame _ _ _ _ _ same links
  | traversal q c xs tx top =>
    rw [Seen] at left right
    obtain ⟨_,l,rfl⟩ := left
    obtain ⟨_,r,rfl⟩ := right
    rw [l.pair r same links]
  | seq l r ih jh =>
    rw [Seen] at left right
    obtain ⟨_,_,a₁,b₁,rfl⟩ := left
    obtain ⟨_,_,a₂,b₂,rfl⟩ := right
    rw [ih a₁ a₂,jh b₁ b₂]

def Segment (a : Invocation os) (z : VisitLinks os.profile) (α : Script) (n : Nat) (s t : Arm64.State) :=
  ∃ es : Trace, Route engine os.profile a.b (allCalls a z) es s t ∧ Seen a z α es ∧ cost weight es ≤ n

theorem Segment.append (first : Segment a z α n s u) (second : Segment a z β d u t) :
    Segment a z (.seq α β) (n+d) s t := by
  obtain ⟨es,h,l,w⟩ := first
  obtain ⟨fs,k,r,v⟩ := second
  refine ⟨es++fs,h.append k,?_,boundAppend w v⟩
  rw [Seen]
  exact ⟨es,fs,l,r,rfl⟩

theorem Segment.weaken (first : Segment a z α n s t) (h : n ≤ d) :
    Segment a z α d s t := by
  obtain ⟨es,r,l,w⟩ := first
  exact ⟨es,r,l,Nat.le_trans w h⟩

theorem Segment.steps {events : List Event} (run : Path engine os.profile a.b events s t)
    (scope : Scoped os.profile a.b events) (len : events.length ≤ n) :
    Segment a z (.steps events) n s t := by
  refine ⟨events.map Observation.step,.block run scope,?_,?_⟩
  · rw [Seen]
  · rw [costSteps];exact len

end Quic.ConnTell.ARM64
