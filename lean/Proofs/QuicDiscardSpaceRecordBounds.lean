import Expected.QuicDiscardSpaceRecords
import Proofs.QuicDiscardSpaceRetirement
import Proofs.QuicDiscardSpaceIsolation

namespace Quic.DiscardSpace.Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes Heap blockBytes)
open Quic.HeapFree (allocatedBlock_spec)
open Quic.DropSpaceRecords (Request decode readWord ring stackLimit ValidLayout)
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (inside)

variable {pr : Profile} {l : Load pr} {m raw : Bytes} {q : Request} {p : Buffers}

theorem owned_span {n payload size : Nat} {h : Heap m n} (a : Owns h payload size) :
    payload % 8 = 0 ∧ h.start + 16 ≤ payload ∧ payload + size ≤ n := by
  obtain ⟨b,hb,room⟩ := a
  obtain ⟨member,_,addr⟩ := allocatedBlock_spec hb
  obtain ⟨lo,_,mod,fit,_⟩ := h.headers b member
  have multiple : 8 ∣ blockBytes b.order := Nat.pow_dvd_pow 2 (show 3 ≤ b.order by
    unfold HeapAlloc.minimumOrder at lo
    omega)
  have al := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans multiple (Nat.dvd_of_mod_eq_zero mod))
  have base := h.startAligned
  have top := h.containsHeap.2
  change payload = h.start + b.offset + 16 at addr
  change 16 + size ≤ blockBytes b.order at room
  omega

theorem history_span {n : Nat} (a : Loan m n q) (live : discarded m q = false) :
    let r := ring m q
    r.records % 8 = 0 ∧ r.records + 128 * r.capacity ≤ n ∧
      (0 < r.count → r.records ≠ 0) ∧
      (0 < r.capacity → ConnAt.tableOffset + ConnAt.stride * readWord m 920 ≤ r.records) := by
  have recov := a.recovery live
  have count := recov.count
  have room := a.room
  dsimp only
  by_cases cap : (ring m q).capacity = 0
  · obtain ⟨al,bound⟩ := recov.empty cap
    exact ⟨al,by omega,by omega,by omega⟩
  · obtain ⟨al,low,hi⟩ := owned_span ((a.storage live).history (by omega))
    exact ⟨al,hi,by omega,by omega⟩

theorem record_stack (g : Geometry pr p) (d : Children l) :
    stackLimit pr - pr.stack ≤ (p.childSP pr).toNat ∧
    inside (p.stackWrite pr) ((recordBuffers p d).stack pr).base (stackLimit pr) ∧
    ((recordBuffers p d).stack pr).base.toNat + stackLimit pr = (p.frameBase pr).toNat := by
  have limit : stackLimit pr ≤ 128 := by cases pr <;> decide
  have low : pr.stack ≤ stackLimit pr := by cases pr <;> decide
  have child := g.child_nat
  have start := g.frame_nat
  have space := g.space
  unfold totalSize at space
  have fit : stackLimit pr - pr.stack ≤ (p.childSP pr).toNat := by omega
  have small : (BitVec.ofNat 64 (stackLimit pr - pr.stack)).toNat = stackLimit pr - pr.stack := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have eq : ((recordBuffers p d).stack pr).base.toNat =
      (p.childSP pr).toNat - (stackLimit pr - pr.stack) := by
    change (p.childSP pr - BitVec.ofNat 64 (stackLimit pr - pr.stack)).toNat = _
    rw [BitVec.toNat_sub_of_le (by exact show (BitVec.ofNat 64 (stackLimit pr - pr.stack)).toNat ≤ (p.childSP pr).toNat by rwa [small]),small]
  unfold inside
  rw [eq,g.stack_nat]
  change _ ∧ (_ ∧ _ ≤ _ + totalSize pr) ∧ _
  unfold totalSize
  omega

set_option maxHeartbeats 650000
private theorem assemble_layout (g : Geometry pr p) (d : Children l)
    (r : DropSpaceRecords.Ring) (count idx : Nat)
    (choose : q.space < 3) (slot : idx < count) (limit : count < 65536)
    (loc : q.connection = ConnAt.tableOffset + ConnAt.stride * idx)
    (room : ConnAt.tableOffset + ConnAt.stride * count ≤ p.extent)
    (head : r.head < r.capacity ∨ r.capacity = 0 ∧ r.head = 0)
    (num : r.count ≤ r.capacity) (cap : r.capacity ≤ RingTidy.maximumCapacity)
    (al : r.records % 8 = 0) (hi : r.records + 128 * r.capacity ≤ p.extent)
    (present : 0 < r.count → r.records ≠ 0)
    (apart : 0 < r.capacity → ConnAt.tableOffset + ConnAt.stride * count ≤ r.records) :
    ValidLayout q r ⟨p.ram,p.input,(recordBuffers p d).stack pr,128 * r.capacity,count,idx⟩ := by
  have st := (record_stack g d).2.1
  have inc (v : Address) (hv : ((recordBuffers p d).stack pr).Contains v) :
      (p.stackRead pr).Contains v :=
    stack_in ⟨Nat.le_trans st.1 hv.1,Nat.lt_of_lt_of_le hv.2 st.2⟩
  exact ⟨show 16 ≤ 16 by decide,g.stateValid,g.inputValid,Nat.le_trans st.2 g.write_valid,
    g.aligned.1,g.aligned.2,g.argumentsApart,
    fun v h hv => g.stateApart v h (inc v hv),fun v h hv => g.inputApart v h (inc v hv),
    choose,slot,limit,loc,room,present,head,num,cap,al,Nat.le_refl _,apart,hi⟩

theorem record_layout (g : Geometry pr p) (d : Children l) (a : Loan m p.extent q)
    (live : discarded m q = false) :
    ValidLayout q (ring m q) (recordLayout p d a) := by
  obtain ⟨al,hi,present,apart⟩ := history_span a live
  have recov := a.recovery live
  have room := Nat.le_trans a.room (Nat.le_trans (Nat.le_add_right _ _) a.heap.containsHeap.2)
  exact assemble_layout g d (ring m q) (readWord m 920) a.index a.selection a.occupied
    a.count a.offset room recov.head recov.count recov.bound al hi present apart

private theorem assemble_valid (g : Geometry pr p) (d : Children l) (exec : Address → Prop)
    (r : DropSpaceRecords.Ring) (m raw : Bytes) (count idx : Nat)
    (valid : ValidLayout q r ⟨p.ram,p.input,(recordBuffers p d).stack pr,128 * r.capacity,count,idx⟩)
    (arg : decode raw = q) (metadata : ring m q = r)
    (ok : DropSpaceRecords.Accounting m q r) :
    DropSpaceRecords.Registered.Valid pr ⟨recordBuffers p d,m,raw,q,r⟩
      ⟨p.ram,p.input,(recordBuffers p d).stack pr,128 * r.capacity,count,idx⟩ (recordLoan p d exec) := by
  refine ⟨valid,rfl,rfl,rfl,(record_stack g d).1,arg,metadata,ok,?_,?_,?_⟩
  · intro r hr v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl
    · exact ⟨.inl hv,.inl hv⟩
    · exact ⟨.inr (.inl hv),.inr (.inl hv)⟩
    · exact ⟨.inr (.inr hv),.inr (.inr hv)⟩
  · intro r hr v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · exact .inl hv
    · exact .inr hv
  · intro pair member
    exact False.elim (List.not_mem_nil member)

theorem record_valid (g : Geometry pr p) (d : Children l) (a : Loan m p.extent (decode raw))
    (live : discarded m (decode raw) = false) (exec : Address → Prop) :
    DropSpaceRecords.Registered.Valid pr (recordInput p d m raw)
      (recordLayout p d a) (recordLoan p d exec) := by
  exact assemble_valid g d exec _ _ raw _ _ (record_layout g d a live) rfl
    (ring_mark m (decode raw)) (accounting_mark a live)

end Quic.DiscardSpace.Registered
