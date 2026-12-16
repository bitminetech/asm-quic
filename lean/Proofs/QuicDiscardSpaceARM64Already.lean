import Proofs.QuicDiscardSpaceARM64ExitFrame
import Proofs.QuicDiscardSpaceGeometry

namespace Quic.DiscardSpace.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 1900000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}



def beforeSpace (p : Buffers) :=
  firstTrace p ++ (locateTrace p ++ (spaceSetup p ++ [callEvent p .space]))

def afterSpace (a : Invocation os) :=
  pointTrace (buffers a) ++ testTrace (buffers a) (pn a)

theorem through_test (e : Loaded l a)
    {d : Children l} (z : SpaceEnv a d) :
    ∃ u v t, Steps (buffers a).entry (beforeSpace (buffers a)) a.initial u ∧ SpaceStart a u ∧
      SpaceRun (d.load .space) u (pnTrace a) v ∧
      Steps (buffers a).entry (afterSpace a) v t ∧
      Pointed a t (if repeated a then 188 else 76) := by
  obtain ⟨b,firstPath,begun⟩ := boot e
  obtain ⟨s,loc,path⟩ := locate_run e begun
  obtain ⟨u,call,entered⟩ := space_start e path
  obtain ⟨es,v,run⟩ := entered.total e z
  obtain ⟨ev,events,_,_⟩ := run.evidence e entered
  subst es
  obtain ⟨m,point,found⟩ := point_run e (ev.found e entered)
  obtain ⟨t,test,checked⟩ := test_run e found
  exact ⟨u,v,t,firstPath.append (loc.append call),entered,run,point.append test,checked⟩

theorem already_run (e : Loaded l a)
    {d : Children l} (z : SpaceEnv a d) (was : repeated a = true) :
    ∃ u v t, Steps (buffers a).entry (beforeSpace (buffers a)) a.initial u ∧ SpaceStart a u ∧
      SpaceRun (d.load .space) u (pnTrace a) v ∧
      Steps (buffers a).entry (afterSpace a ++ returnTrace (buffers a)) v t ∧ Returned a t ∧
      Result (buffers a).extent (arena a a.initial) (requestBytes (bytes a.initial.mem) (buffers a)) (arena a t) ∧
      View (buffers a) (arena a t) (arena a a.initial) := by
  obtain ⟨u,v,w,firstPath,entered,child,rest,h⟩ := through_test e z
  rw [if_pos was] at h
  obtain ⟨t,ret,done,same⟩ := return_run e h.toControl h.pc h.success
  have view : View (buffers a) (arena a t) (arena a a.initial) := by
    unfold arena
    rw [same]
    exact h.view
  exact ⟨u,v,t,firstPath,entered,child,rest.append ret,done,.already was view,view⟩

end Quic.DiscardSpace.Machine.ARM64
