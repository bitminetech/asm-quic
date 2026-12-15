import Proofs.QuicStreamCloseARM64Exit

namespace Quic.StreamClose.ARM64
open Arm64
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : State} {es : List Obs} {c : Call os}

open Quic.Lookup.ARM64 (reg)
set_option linter.unusedSimpArgs false
variable (c)

def events (xs : List Obs) := ((setup c.d ++ xs) ++ (testTrace c ++ conditional c)) ++ ending c

theorem traceEq (xs : List Obs) : events c xs = recorded (model os) c.d xs := by
  change events c xs = trace c.d.entry c.d.base c.d.d.b.state c.d.d.v.answer xs
  simp only [events,setup,testTrace,conditional,changesTrace,ending,trace,List.append_assoc,
    Data.flagAddr]

theorem bound (h : Back c t es) : (events c es).length ≤ limit os.profile := by
  have small : es.length ≤ Lookup.limit os.profile .stream := h.run.bound
  have n : (Linked.offsets os.profile).length = 16 := by cases os <;> rfl
  simp only [limit,n,events,setup,testTrace,conditional,changesTrace,ending,List.length_append,
    List.length_cons,List.length_nil]
  split <;> simp only [List.length_cons,List.length_nil] <;> omega

theorem total (os : OS) : Total (model os) := by
  intro arg
  let c : Call os := arg
  obtain ⟨t,xs,h⟩ := entered (ready c)
  obtain ⟨s,r⟩ := returning c h
  obtain ⟨path,abi⟩ := exitRun c h r
  have whole : Route c c.s (events c xs) (finish c s) :=
    .append (.append (.append (setupRun c) h.path) r.path) path
  refine ⟨finish c s,events c xs,⟨whole.first,abi.2.1⟩,whole,⟨xs,h.nested,traceEq c xs⟩,
    bound c h,abi,?_,?_,?_⟩
  · exact ⟨(Returning.kept c r h).outside,(Returning.kept c r h).perm⟩
  · change some (reg s 0) = some status
    rw [r.result]
    exact h.run.result.1
  · exact output c (s := s) r.changedMem

theorem equal (os : OS) : Quic.Baseline.Equal (requirements (model os)) :=
  baseline _ (Lookup.ARM64.equal os .stream) (total os)

end Quic.StreamClose.ARM64
