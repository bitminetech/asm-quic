import Expected.QuicConfirmFree
import Proofs.QuicConfirmBinding
import Proofs.QuicConfirmIsolation

namespace Quic.Confirm.Registered

open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapFree.Registered (inside edges Leases Linked)
open Quic.HeapAlloc.Registered (offset_in)

variable {pr : Profile} {l : Load pr} {d : Children l} {p : Buffers} {n : Nat}

set_option maxHeartbeats 3000000
set_option maxRecDepth 22000

def freeEdge (pr : Profile) :=
  (edges pr)[8]?.getD ⟨0,0,[],[]⟩

def freeBlock (pr : Profile) : Address × List UInt8 :=
  ((freeEdge pr).linkedCall,(freeEdge pr).bytes ++ (freeEdge pr).continuation)

theorem freeFacts (pr : Profile) :
    (linkMap pr).entry + BitVec.ofNat 64 (Site.target .tls pr) = (freeEdge pr).linkedEntry ∧
    (Site.edge .tls pr).site = (freeEdge pr).linkedCall ∧
    freeEdge pr ∈ edges pr ∧ partOf pr (freeBlock pr) = true := by
  cases pr <;> refine ⟨rfl,rfl,?_,by decide +kernel⟩
  all_goals repeat' first | exact List.mem_cons_self | apply List.mem_cons_of_mem

theorem Bound.free_linked (h : Bound d p) (g : Geometry pr p)
    {read : Address → BitVec 8} (im : readsImage read p.entry (fetchImage pr)) :
    Linked (d.load Site.tls) (freeBuffers p d) read := by
  obtain ⟨entry,site,mem,fit⟩ := freeFacts pr
  obtain ⟨valid,ram,stack,bytes⟩ := h.covered g Site.tls im _ fit
  have pc : (d.load Site.tls).actualCall = (freeBlock pr).1 + (d.load Site.tls).slide := by
    rw [(d.load _).callIdentity,d.call,site];rfl
  refine ⟨freeEdge pr,mem,(d.destination _).trans entry,(d.call _).trans site,rfl,?_⟩
  dsimp only
  rw [pc]
  exact ⟨valid,ram,g.output_separate stack,bytes⟩

theorem Geometry.in_child (g : Geometry pr p) {v : Address}
    (hit : (Region.mk (p.childSP pr) pr.stack).Contains v) :
    (p.stackRead pr).Contains v :=
  stack_in ⟨Nat.le_trans g.child_area.1 hit.1,Nat.lt_of_lt_of_le hit.2 g.child_area.2⟩

theorem free_leases (g : Geometry pr p) (sp : p.sp.toNat % 16 = pr.stack)
    (env : FreeText p d n) : Leases (freeBuffers p d) n pr.stack := by
  obtain ⟨valid,st,stack,ret⟩ := env.regions
  refine ⟨?_,?_,?_,?_,ret⟩
  · intro r member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl
    · exact g.stateValid
    · exact g.free_valid
    · exact valid
    · exact g.child_valid
  · intro a member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl
    · exact g.aligned.1
    · exact g.free_align sp
  · intro r member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl
    · exact fun v hit out => g.output_data v out hit
    · exact st
    · exact fun v hit child => g.stateApart v hit (g.in_child child)
  · intro r member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl
    · exact g.output_separate stack
    · exact g.output_child

end Quic.Confirm.Registered
