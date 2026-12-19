import Proofs.QuicOnLossTimerBinding
import Proofs.QuicOnLossTimerSaving
import Expected.QuicSpaceImages
import Proofs.QuicStreamFreeSaved

namespace Quic.OnLossTimer.Registered

open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (submem)

variable {pr : Profile} {l : Load pr} {d : Calls pr} {p : Buffers}
set_option maxHeartbeats 3500000
set_option maxRecDepth 18000


inductive Lookup where
  | loss | probe | keys | selected
  deriving DecidableEq

def Lookup.index : Lookup → Fin 10
  | .loss => 0
  | .probe => 4
  | .keys => 6
  | .selected => 7

def Lookup.site (k : Lookup) (pr : Profile) :=
  (Space.Registered.incoming pr)[match k with
    | .loss => 10 | .probe => 11 | .keys => 12 | .selected => 13]?.getD ⟨0,[],[]⟩

def Lookup.block (k : Lookup) (pr : Profile) : Address × List UInt8 :=
  let q := k.site pr
  ((callSite pr k.index).edge.site,q.call ++ q.continuation)

theorem Lookup.facts (k : Lookup) (pr : Profile) :
    (callSite pr k.index).kind = .space ∧
    (callSite pr k.index).entry = Space.Registered.linkedEntry pr ∧
    (callSite pr k.index).edge.site = Space.Registered.linkedEntry pr + BitVec.ofNat 64 (k.site pr).offset ∧
    k.site pr ∈ Space.Registered.incoming pr ∧ partOf pr (k.block pr) = true := by
  have mem : k.site pr ∈ Space.Registered.incoming pr := by
    cases k
    · cases pr <;> (iterate 10 apply List.mem_cons_of_mem) <;> exact List.mem_cons_self
    · cases pr <;> (iterate 11 apply List.mem_cons_of_mem) <;> exact List.mem_cons_self
    · cases pr <;> (iterate 12 apply List.mem_cons_of_mem) <;> exact List.mem_cons_self
    · cases pr <;> (iterate 13 apply List.mem_cons_of_mem) <;> exact List.mem_cons_self

  cases k <;> cases pr <;> exact ⟨rfl,rfl,rfl,mem,by decide +kernel⟩

def workOffset : Profile → Nat
  | .linuxArm | .macosArm | .windowsArm => 96
  | .linuxRV => 112
  | _ => 32

theorem work_eq (p : Buffers) (pr : Profile) :
    p.work pr = p.fp pr + BitVec.ofNat 64 (workOffset pr) := by cases pr <;> rfl

def Buffers.pnInput (p : Buffers) (pr : Profile) := p.work pr + 16
def Buffers.pnOutput (p : Buffers) (pr : Profile) := p.work pr + 24

theorem Geometry.pnInput (g : Geometry pr p) :
    Cell pr p (p.pnInput pr) := by
  let d : Nat := workOffset pr + 16
  apply g.cell (d := d)
  · unfold Buffers.pnInput d
    rw [work_eq,BitVec.ofNat_add,BitVec.add_assoc];rfl
  · unfold d; cases pr <;> decide
  · unfold d; cases pr <;> decide

theorem Geometry.pnOutput (g : Geometry pr p) :
    Cell pr p (p.pnOutput pr) := by
  let d : Nat := workOffset pr + 24
  apply g.cell (d := d)
  · unfold Buffers.pnOutput d
    rw [work_eq,BitVec.ofNat_add,BitVec.add_assoc];rfl
  · unfold d; cases pr <;> decide
  · unfold d; cases pr <;> decide

theorem Bound.space_linked (h : Bound l d p) (g : Geometry pr p) (k : Lookup)
    {read : Address → BitVec 8} {exec : Address → Nat → Prop}
    (im : readsImage read p.entry (fetchImage pr))
    (ok : exec (d k.index).actualCall (k.block pr).2.length) :
    Space.Registered.LinkedCall pr (d k.index) read exec (p.pnOutput pr) := by
  obtain ⟨_,entry,site,mem,fit⟩ := k.facts pr
  obtain ⟨valid,_,st,bytes⟩ := h.covered g k.index im _ fit
  have pc : (d k.index).actualCall = (k.block pr).1 + (d k.index).slide := by
    rw [(d _).callIdentity,(h.links k.index).2.1];rfl
  refine ⟨(h.links _).1.trans entry,k.site pr,mem,(h.links _).2.1.trans site,?_⟩
  dsimp only
  rw [pc] at ok ⊢
  exact ⟨valid,ok,fun v hit => st v (submem g.pnOutput.read hit),bytes⟩

end Quic.OnLossTimer.Registered
