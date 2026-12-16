import Expected.QuicDiscardSpaceRecordImage
import Proofs.QuicDiscardSpaceRecordBounds
import Proofs.QuicDiscardSpaceEdges

namespace Quic.DiscardSpace.Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes)
open Quic.HeapAlloc.Registered (inside_offset offset_in offset_nat)
open Quic.Put24.Contract (Load Profile)
open Quic.DropSpaceRecords.Registered (Mirrors view offset)
open Quic.DropSpaceRecords (stackLimit)
open Quic.DropSpaceRecords.Linked (incoming retirement)
variable {pr : Profile} {l : Load pr} {d : Children l} {p : Buffers}
variable {read orig : Address → BitVec 8} {exec : Address → Prop}
variable {m n : Bytes}

set_option maxRecDepth 24000
set_option maxHeartbeats 650000

theorem rec_site (pr : Profile) :
    (linkMap pr).entry + BitVec.ofNat 64 (Site.records.target pr) =
      BitVec.ofNat 64 (retirement pr).entry ∧
    ∃ e ∈ incoming pr, (Site.records.edge pr).site = BitVec.ofNat 64 e.site := by
  cases pr <;> exact ⟨rfl,_,List.mem_cons_self,rfl⟩

theorem in_record_stack (g : Geometry pr p) (d : Children l) {v : Address}
    (h : ((recordBuffers p d).stack pr).Contains v) : (p.stackWrite pr).Contains v := by
  have st := (record_stack g d).2.1
  exact ⟨Nat.le_trans st.1 h.1,Nat.lt_of_lt_of_le h.2 st.2⟩

theorem record_loaded (g : Geometry pr p) (img : RecordImage p d orig exec)
    (kept : ∀ v, ¬ mutable pr p v → read v = orig v) :
    DropSpaceRecords.Registered.Loaded pr (recordBuffers p d) (d.load .records) read
      (recordLoan p d exec) := by
  obtain ⟨entry,e,member,site⟩ := rec_site pr
  refine ⟨rfl,rfl,(d.destination _).trans entry,⟨e,member,(d.call _).trans site⟩,
    img.placement,?_,img.outside⟩
  intro op inside
  obtain ⟨valid,st,arg,stack,bytes⟩ := img.mapping op inside
  refine ⟨valid,st,arg,fun v h hit => stack v h (stack_in (in_record_stack g d hit)),?_⟩
  intro j hj
  have here : (Region.mk op.1 op.2.length).Contains (offset op.1 j) :=
    offset_in valid (show HeapFree.Registered.inside (Region.mk op.1 op.2.length) op.1 op.2.length
      from ⟨Nat.le_refl _,Nat.le_refl _⟩) hj
  have outside : ¬ mutable pr p (offset op.1 j) := by
    rintro (hit|hit)
    · exact st _ here hit
    · exact stack _ here (stack_in hit)
  rw [kept _ outside]
  exact bytes j hj

theorem byte_at (b : ∀ v : Address, m v.toNat = UInt8.ofBitVec (read v))
    {r : Region} (valid : r.Valid) {i : Nat} (hi : i < r.size) :
    view read r i = m (r.base.toNat + i) := by
  have pos : (offset r.base i).toNat = r.base.toNat + i :=
    offset_nat valid (by omega : i+1 ≤ r.size) (by decide : 0 < 1)
  rw [← pos,b]
  rfl

theorem mirror_arena (g : Geometry pr p) (b : ∀ v : Address, m v.toNat = UInt8.ofBitVec (read v))
    (same : View p (stateBytes m p) n) : Mirrors read p.ram n := by
  intro i hi
  exact (byte_at b g.stateValid hi).trans (same i hi)

theorem mirror_request (g : Geometry pr p) (b : ∀ v : Address, m v.toNat = UInt8.ofBitVec (orig v))
    (kept : ∀ v, ¬ mutable pr p v → read v = orig v) :
    Mirrors read p.input (requestBytes m p) := by
  intro i hi
  have inside : p.input.Contains (offset p.input.base i) :=
    offset_in g.inputValid (show HeapFree.Registered.inside p.input p.input.base p.input.size from
      ⟨Nat.le_refl _,Nat.le_refl _⟩) hi
  unfold view
  rw [kept _ (g.protect_input inside)]
  exact byte_at b g.inputValid hi

theorem mirror_result (g : Geometry pr p) (b : ∀ v : Address, m v.toNat = UInt8.ofBitVec (read v))
    (same : Mirrors read p.ram n) : View p (stateBytes m p) n :=
  fun i hi => (byte_at b g.stateValid hi).symm.trans (same i hi)

end Quic.DiscardSpace.Registered
