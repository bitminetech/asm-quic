import Proofs.QuicOnStreamFrameBinding

namespace Quic.OnStreamFrame.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile Load)
open Quic.StreamFree.Registered (submem subvalid subinside)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)
set_option maxRecDepth 30000
set_option maxHeartbeats 1800000

variable {p : Profile} {b : Buffers} {d : Nat} {l : Load p} {c : Calls p}


theorem childRoom (g : Geometry p b) :
    PeerStream.Registered.writable p ≤ b.peer.sp.toNat := by
  have := g.below
  rw [g.peerStack,g.child_nat,g.fp_nat]
  unfold writable at *
  omega

theorem innerBelow (g : Geometry p b) :
    (b.peer.stack p).base.toNat + (b.peer.stack p).size ≤ (b.fp p).toNat := by
  have h := g.below
  rw [PeerStream.Registered.Buffers.stack]
  dsimp only
  rw [g.stackEq,g.stack_nat,g.fp_nat]
  unfold writable at *
  omega

theorem inInput (b : Buffers) : inside b.input b.peer.request 16 :=
  ⟨Nat.le_refl _,Nat.add_le_add_left (by decide : 16 ≤ 48) _⟩

theorem peerLive {r} (h : r ∈ b.peer.images p) : r ∈ b.images p :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))

theorem peerGeometry (g : Geometry p b) (e : Located l c b) :
    PeerStream.Registered.Geometry p b.peer := by
  have ret : (b.code p).Contains b.peer.ret := e.resume.symm ▸ peerInside g
  have code : b.code p ∈ b.images p := List.mem_cons_self
  have other := List.pairwise_cons.mp g.images_apart
  have put : ∀ r ∈ b.peer.images p, r ∈ b.images p := fun _ h => peerLive h
  have sub := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp other.2).2).2).2
  have stk := g.innerStack
  have inp := inInput b
  refine ⟨g.requestAlign,g.outputAlign,g.stateAlign,by rw [g.peerStack,g.child_aligned],
    childRoom g,?_,?_,?_⟩
  · intro r hr
    simp only [List.mem_cons] at hr
    rcases hr with rfl|rfl|rfl|rfl|h
    · exact subvalid g.event inp
    · exact g.state
    · exact g.answer
    · exact subvalid g.stack stk
    · exact g.executable (put _ h)
  · simp only [List.pairwise_cons]
    refine ⟨?_,?_,?_,?_,sub⟩
    · intro r hr x hx hy
      have live : b.input.Contains x := submem inp hx
      simp only [List.mem_cons] at hr
      rcases hr with rfl|rfl|rfl|h
      · exact g.eventApart (by simp) x live (show b.arena.Contains x from hy)
      · exact g.eventApart (by simp) x live (show b.answer.Contains x from hy)
      · exact g.eventApart (by simp) x live (submem stk hy)
      · exact g.eventApart (by simp [put r h]) x live hy
    · intro r hr x hx hy
      simp only [List.mem_cons] at hr
      rcases hr with rfl|rfl|h
      · exact g.stateApart (by simp) x hx (show b.answer.Contains x from hy)
      · exact g.stateApart (by simp) x hx (submem stk hy)
      · exact g.stateApart (by simp [put r h]) x hx hy
    · intro r hr x hx hy
      rcases List.mem_cons.mp hr with rfl|h
      · exact g.answerApart (by simp) x hx (submem stk hy)
      · exact g.answerApart (by simp [put r h]) x hx hy
    · exact fun r h x hx hy => g.stackApart (put r h) x (submem stk hx) hy
  · intro r hr h
    simp only [List.mem_cons] at hr
    rcases hr with rfl|rfl|rfl|rfl|live
    · exact g.eventApart (by simp [code]) _ (submem inp h) ret
    · exact g.stateApart (by simp [code]) _ h ret
    · exact g.answerApart (by simp [code]) _ h ret
    · exact g.stackApart code _ (submem stk h) ret
    · exact other.1 r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ live))) _ ret h

end Quic.OnStreamFrame.Registered
