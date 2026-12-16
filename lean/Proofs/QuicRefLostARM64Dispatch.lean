import Proofs.QuicRefLostAction
import Proofs.QuicRefLostARM64Route
import Proofs.QuicRefLostGeometry

namespace Quic.RefLost.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 410000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}



def openTrace (p : Buffers) (ref : Address) (k : UInt8) :=
  firstTrace p ++ locateTrace p ++ [tagEvent p ref] ++ trail2 p k

private theorem prefix_route {u : State} {initial rest : List Event} {b : Address}
    {r dest : Route} (eq : r = dest)
    (start : Steps b initial s u)
    (later : ∃ t, Steps b rest u t ∧ Landed a t r) :
    ∃ t, Steps b (initial ++ rest) s t ∧ Landed a t dest := by
  subst dest
  obtain ⟨t,path,h⟩ := later
  exact ⟨t,start.append path,h⟩

theorem dispatch {dest : Route} (eq : route2 (tag a) = dest) (e : Loaded l a) :
    ∃ t, Steps (buffers a).entry (openTrace (buffers a) (frameRef a) (tag a)) a.initial t ∧
      Landed a t dest := by
  obtain ⟨s,r0,f⟩ := boot e
  obtain ⟨u,r1,g⟩ := locate_run e f
  obtain ⟨v,r2,j⟩ := read_tag e g
  exact prefix_route eq ((r0.append r1).append r2)
    (route2_run e ⟨j.toGate,j.pc,j.value⟩)

theorem ignore_run (e : Loaded l a)
    (skip : route (tag a) = .ignore) :
    let p := buffers a
    ∃ t, Steps p.entry (openTrace p (frameRef a) (tag a) ++ returnTrace p) a.initial t ∧
      Returned a t ∧ View p (arena a t) (update (arena a a.initial) (req a)) := by
  obtain ⟨s,path,h⟩ := dispatch skip e
  change Testing a s 308 at h
  obtain ⟨t,tail,abi,mem⟩ := return_run e h.toControl h.pc
  refine ⟨t,path.append tail,abi,?_⟩
  have eq : action (arena a a.initial) (req a) = .ignore := by
    rw [action_route]
    change perform _ _ (route (tag a)) = _
    rw [skip]; rfl
  simp only [update,eq]
  unfold arena
  rw [mem]
  exact keep_state h.stack e.geometry.stateValid fun v st wr => e.geometry.stateApart v st (stack_in wr)

end Quic.RefLost.ARM64
