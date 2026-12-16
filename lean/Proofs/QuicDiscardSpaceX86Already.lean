import Proofs.QuicDiscardSpaceX86ExitFrame
import Proofs.QuicDiscardSpaceGeometry

namespace Quic.DiscardSpace.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)



def beforeSpace (p : Buffers) :=
  firstTrace p ++ (locateTrace p ++ (spaceSetup p ++ [callEvent p .space]))

def afterSpace (a : Invocation os) :=
  pointTrace (buffers a) ++ testTrace (buffers a) (pn a)

theorem through_test (e : Loaded l a) (targets : ∀ k, canonical (childEntry (buffers a) k) = true)
    {d : Children l} (z : SpaceEnv a d) :
    ∃ u v t, Steps (buffers a).entry (beforeSpace (buffers a)) a.initial u ∧ SpaceStart a u ∧
      SpaceRun (d.load .space) u (pnTrace a) v ∧
      Steps (buffers a).entry (afterSpace a) v t ∧
      Pointed a t (if repeated a then 243 else 62) := by
  obtain ⟨b,firstPath,begun⟩ := boot e
  obtain ⟨s,loc,path⟩ := locate_run e begun
  obtain ⟨u,call,entered⟩ := space_start e targets path
  obtain ⟨es,v,run⟩ := entered.total e z
  obtain ⟨ev,events,_,_⟩ := run.evidence e entered
  subst es
  obtain ⟨m,point,found⟩ := point_run e (ev.found e entered)
  obtain ⟨t,test,checked⟩ := test_run e found
  exact ⟨u,v,t,firstPath.append (loc.append call),entered,run,point.append test,checked⟩

theorem already_run (e : Loaded l a) (targets : ∀ k, canonical (childEntry (buffers a) k) = true)
    {d : Children l} (z : SpaceEnv a d) (was : repeated a = true) :
    ∃ u v t, Steps (buffers a).entry (beforeSpace (buffers a)) a.initial u ∧ SpaceStart a u ∧
      SpaceRun (d.load .space) u (pnTrace a) v ∧
      Steps (buffers a).entry (afterSpace a ++ returnTrace (buffers a)) v t ∧ Returned a t ∧
      Result (buffers a).extent (arena a a.initial) (requestBytes (bytes a.initial.mem) (buffers a)) (arena a t) ∧
      View (buffers a) (arena a t) (arena a a.initial) := by
  obtain ⟨u,v,w,firstPath,entered,child,rest,h⟩ := through_test e targets z
  rw [if_pos was] at h
  obtain ⟨t,ret,done,same⟩ := return_run e h.toControl h.pc h.success
  have view : View (buffers a) (arena a t) (arena a a.initial) := by
    unfold arena
    rw [same]
    exact h.view
  exact ⟨u,v,t,firstPath,entered,child,rest.append ret,done,.already was view,view⟩

end Quic.DiscardSpace.Machine.X86_64
