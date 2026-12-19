import Proofs.QuicOnLossTimerPeriodLink
import Proofs.QuicOnLossTimerCursor
import Proofs.QuicOnLossTimerLookup

namespace Quic.OnLossTimer.Registered

open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (submem subvalid wordAt)
open Quic.PTOPeriodUncapped (apart connectionSize extent delayOffset smoothOffset varianceOffset countOffset)

variable {pr : Profile} {p : Buffers}

theorem apart_regions {r u : Region} (v : r.Valid) (w : u.Valid) (d : r.Disjoint u) :
    PTOPeriodUncapped.apart r.base r.size u.base u.size := by
  intro i hi j hj eq
  have hit := region_hit v hi
  rw [eq] at hit
  exact d _ hit (region_hit w hj)

namespace Geometry
variable (g : Geometry pr p)
include g

theorem connection : inside p.arena p.connection connectionSize :=
  inside_offset g.state g.slot (by decide)

theorem connExtent : extent p.connection connectionSize := by
  have pos : p.connection.toNat = p.state.toNat + p.conn :=
    offset_nat g.state g.slot (by decide)
  refine ⟨?_,subvalid g.state g.connection⟩
  rw [pos,Nat.add_mod,g.stateAlign,g.connAlign]

theorem connStack {v : Address} (c : Cell pr p v) :
    PTOPeriodUncapped.apart p.connection connectionSize v 8 :=
  apart_regions (subvalid g.state g.connection) (subvalid g.stack c.read)
    (fun x a b => g.stateApart (by simp) x (submem g.connection a) (submem c.read b))

theorem work_nat : (p.work pr).toNat = (p.fp pr).toNat + workOffset pr := by
  rw [work_eq]
  exact offset_nat g.frameValid (w := 8) (by change _ ≤ frame pr;cases pr <;> decide) (by decide)

theorem next_nat : (p.work pr + 8).toNat = (p.fp pr).toNat + (workOffset pr + 8) := by
  rw [work_eq,BitVec.add_assoc,show (8 : Address) = BitVec.ofNat 64 8 by rfl,← BitVec.ofNat_add]
  exact offset_nat g.frameValid (w := 8) (by change _ ≤ frame pr;cases pr <;> decide) (by decide)

theorem work_apart : PTOPeriodUncapped.apart (p.work pr) 8 (p.work pr + 8) 8 := by
  apply apart_regions (subvalid g.stack g.work.read) (subvalid g.stack g.workNext.read)
  intro v h k
  simp only [Region.Contains,g.work_nat,g.next_nat] at h k
  omega

theorem child_apart : PTOPeriodUncapped.apart (p.childSP pr) pr.stack (p.work pr + 8) 8 := by
  apply apart_regions (subvalid g.scratch g.callArea) (subvalid g.stack g.workNext.read)
  intro v h k
  simp only [Region.Contains,g.child_nat,g.next_nat] at h k
  have := g.below
  have := g.fp_nat
  simp only [writable,borrowed] at *
  omega

theorem code_apart {r : Region} (ok : r.Valid) (dis : (p.stack pr).Disjoint r) :
    PTOPeriodUncapped.apart r.base r.size (p.work pr + 8) 8 :=
  apart_regions ok (subvalid g.stack g.workNext.read)
    (fun x a b => dis x (submem g.workNext.read b) a)

theorem connWord {off : Nat} (fit : off + 8 ≤ 2520) :
    inside p.arena (p.connection + BitVec.ofNat 64 off) 8 := by
  rw [Buffers.connection,BitVec.add_assoc,← BitVec.ofNat_add]
  have := g.slot
  exact inside_offset g.state (by change p.conn + off + 8 ≤ p.extent;omega) (by decide)

theorem periodWord {o : Address}
    (ho : o ∈ [smoothOffset,varianceOffset,delayOffset,countOffset]) :
    inside p.arena (p.connection + o) 8 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl
  · exact g.connWord (off := 2272) (by decide)
  · exact g.connWord (off := 2280) (by decide)
  · exact g.connWord (off := 2096) (by decide)
  · exact g.connWord (off := 2296) (by decide)

end Geometry

theorem View.conn {mem m : HeapAlloc.Bytes} (h : View p mem m) (g : Geometry pr p)
    {off : Nat} (fit : off+8 ≤ 2520) (al : off % 8 = 0) :
    let v := p.connection + BitVec.ofNat 64 off
    Word pr p mem v (wordAt m v) := by
  have := g.slot
  have := g.connAlign
  apply h.arena g (i := p.conn + off)
  · simp only [Buffers.connection,BitVec.ofNat_add,BitVec.add_assoc]
  · omega
  · omega

end Quic.OnLossTimer.Registered
