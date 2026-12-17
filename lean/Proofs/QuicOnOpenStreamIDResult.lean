import Proofs.QuicOnOpenStreamIDMemory

namespace Quic.OnOpenStream.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.StreamFree.Registered (wordAt submem subvalid)
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)
open Quic.AssignIDs (address)

variable {p : Profile} {b : Buffers} {m n : Bytes} {x : Input} {i : Nat} {v : Address}

private theorem length_le_of_nodup_subset (xs ys : List Nat) (distinct : xs.Nodup)
    (subset : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    have ⟨headFresh, tailDistinct⟩ := List.nodup_cons.mp distinct
    have member : x ∈ ys := subset x List.mem_cons_self
    have tailSubset : ∀ y ∈ xs, y ∈ ys.erase x := by
      intro y inside
      have different : y ≠ x := by
        intro equal
        subst y
        exact headFresh inside
      exact (List.mem_erase_of_ne different).mpr (subset y (List.mem_cons_of_mem _ inside))
    have reduced := ih (ys.erase x) tailDistinct tailSubset
    rw [List.length_erase_of_mem member] at reduced
    have nonempty : 0 < ys.length := List.length_pos_of_mem member
    simp only [List.length_cons]
    omega

theorem Installed.work (h : Installed b x m i) (g : Geometry p b)
    (ext : b.extent = x.extent) :
    AssignIDs.workBound (assignKey p b x i).links.length ≤ AssignIDs.workBound x.streams := by
  have wf := h.validIDs g ext
  have sub : ∀ j ∈ (x.pending i).newestFirst.map AssignIDs.Stream.slot, j ∈ List.range x.streams := by
    intro j hj
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hj
    exact List.mem_range.mpr (wf.slots s hs)
  have size := length_le_of_nodup_subset _ _ wf.valid.2.2 sub
  have le : (assignKey p b x i).links.length ≤ x.streams := by
    simpa only [assignKey,flags,Input.pending,List.length_map,List.length_cons,List.length_range] using size
  exact Nat.add_le_add_left (Nat.mul_le_mul (Nat.add_le_add_right le _)
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ le) _)) _

def Excluded (p : Profile) (b : Buffers) (x : Input) (i : Nat) (v : Address) :=
  ∀ r ∈ AssignIDs.changedWords (locator x b.state (b.locator p)) (x.assigned i), ¬ r.Contains v

theorem Installed.excluded (h : Installed b x m i) (g : Geometry p b)
    (ext : b.extent = x.extent) (out : ¬ b.arena.Contains v) : Excluded p b x i v := by
  have wf := h.validIDs g ext
  let z := locator x b.state (b.locator p)
  have outside {q : Address} (fits : AssignIDs.Fits z.stateRegion q 8) :
      ¬ (Region.mk q 8).Contains v := by
    change AssignIDs.Fits ⟨b.state,x.extent⟩ q 8 at fits
    rw [← ext] at fits
    exact fun hit => out (submem fits hit)
  have data {r : Region} (hr : r ∈ (x.assigned i).assignments.map (fun a =>
      Region.mk (z.idWord a.slot) 8)) : ¬ r.Contains v := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
    obtain ⟨s,hs,eq,_⟩ := AssignIDs.assignment_pending (input := x.pending i) ha
    rw [← eq]
    exact outside (AssignIDs.fitsStream wf (wf.slots s hs)
      (by decide : AssignIDs.idOffset + 8 ≤ AssignIDs.streamSize))
  intro r hr
  unfold AssignIDs.changedWords at hr
  dsimp only at hr
  split at hr
  · exact data hr
  · rcases List.mem_cons.mp hr with rfl|tail
    · exact outside (AssignIDs.fitsConn wf
        (by decide : AssignIDs.openedOffset + 8 ≤ AssignIDs.connectionSize))
    · exact data tail

structure IDResult (b : Buffers) (x : Input) (m : Bytes) : Prop where
  state : x.ArenaAfter (view m b.state)
  actions : Mirror x.capacity (view m b.actions) x.actions

theorem Installed.finish (h : Installed b x m i) (g : Geometry p b)
    (ext : b.extent = x.extent) (cap : b.capacity = x.capacity)
    {read : Address → Address}
    (word : ∀ v : Address, v.toNat + 8 ≤ 2^64 → read v = wordAt n v)
    (count : read (locator x b.state (b.locator p)).openedWord = BitVec.ofNat 64 (x.assigned i).opened)
    (ids : ∀ a ∈ (x.assigned i).assignments,
      read ((locator x b.state (b.locator p)).idWord a.slot) = BitVec.ofNat 64 a.id)
    (outside : ∀ q, Excluded p b x i q → n q.toNat = m q.toNat) :
    IDResult b x n := by
  have valid : (Region.mk b.state x.extent).Valid := by rw [← ext];exact g.state
  constructor
  · rw [Input.ArenaAfter,h.opened]
    refine h.prepared.assigned valid ?_ count ids ?_
    · intro j hj
      have pos : (address b.state j).toNat = b.state.toNat+j :=
        offset_nat valid hj (w := 8) (by decide)
      have ok : b.state.toNat + x.extent ≤ 2^64 := valid
      rw [word _ (by omega),wordAt,pos,read_view]
    · intro j hj away
      have pos : (address b.state j).toNat = b.state.toNat+j :=
        offset_nat valid (w := 1) hj (by decide)
      have same := outside (address b.state j) away
      rw [pos] at same
      exact same.trans (h.state j hj)
  · intro j hj
    have hi : j < b.capacity := by omega
    have pos := offset_nat g.actions (d := j) (w := 1) hi (by decide)
    have hit : b.list.Contains (b.list.base + BitVec.ofNat 64 j) := by
      unfold Region.Contains
      rw [pos]
      change _ ∧ _ < _ + b.capacity
      omega
    have same := outside _ (h.excluded g ext (fun ram => g.stateApart (by simp) _ ram hit))
    rw [pos] at same
    exact same.trans (h.actions j hj)

end Quic.OnOpenStream.Registered
