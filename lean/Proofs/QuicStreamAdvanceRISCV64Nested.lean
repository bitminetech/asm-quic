import Proofs.QuicStreamAdvanceRISCV64Prologue

noncomputable section
namespace Quic.StreamAdvance.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamAdvance.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {l : Load .linuxRV} {a : Invocation} {p : Buffers} {s t : RAMMachine} {m : Bytes}


open Quic.HeapFree.Registered (Linked Leases)
open Quic.HeapFree.RISCV64 (imageBytes siteWrite siteRead LoadedEntry)
abbrev HInvocation := Quic.HeapFree.RISCV64.Invocation
abbrev HBuffers := Quic.HeapFree.Registered.Buffers

def traceBuffers (p : Buffers) : HBuffers :=
  ⟨p.heapEntry,p.state,nestedOffset p,frame p,p.entry+130,p.extent⟩

def nestedInvocation (a : Invocation) (s : RAMMachine)
    (h : Heap (fun i => bytes a s ((reg s .x10).toNat + i)) a.extent) : HInvocation :=
  ⟨s,a.extent,a.physical,a.footprint,h⟩

theorem address_inside (r : Region) (valid : r.Valid) {off : Nat} (fit : off < r.size) :
    r.Contains (r.base + BitVec.ofNat 64 off) := by
  have eq : (r.base + BitVec.ofNat 64 off).toNat = r.base.toNat+off :=
    offset_nat valid (d := off) (w := 1) fit (by decide)
  unfold Region.Contains
  omega

theorem contains_within {r : Region} {a v : Address} {w : Nat} (sub : inside r a w)
    (here : (Region.mk a w).Contains v) : r.Contains v :=
  ⟨Nat.le_trans sub.1 here.1, Nat.lt_of_lt_of_le here.2 sub.2⟩

theorem offsetWithin (geo : Geometry .linuxRV p) (v : Address)
    (mem : (traceBuffers p).offsetRegion.Contains v) : (p.stackRead .linuxRV).Contains v :=
  contains_within (stackFit geo (d := 16) (by decide)).1 mem

theorem nestedLease (e : Loaded l a) :
    Leases (traceBuffers (buffers a)) imageBytes.length 0 := by
  let p := buffers a
  let q := traceBuffers p
  have g : Geometry .linuxRV p := e.geometry
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro r m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl | rfl | rfl
    · exact g.stateValid
    · exact (stackFit g (d := 16) (by decide)).2.2
    · exact g.heapCodeValid
    · exact Nat.le_of_lt (frame p).isLt
  · intro v m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl
    · exact g.aligned.1
    · exact (stackScope e 16 (by decide) (by decide)).1.2.1
  · intro r m v hs hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl | rfl
    · exact g.stateApart (p.stackRead .linuxRV) (by simp) v hs (offsetWithin g v hr)
    · exact g.stateApart (p.callee .linuxRV) (by simp) v hs hr
    · exact (Nat.not_lt.mpr hr.1) hr.2
  · intro r m v hs hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl
    · exact g.stackApart (p.callee .linuxRV) (by simp) v (offsetWithin g v hs) hr
    · exact (Nat.not_lt.mpr hr.1) hr.2
  · exact fun hit => g.codeApart _ (address_inside _ g.codeValid (off := 130)
      (by change 130 < 174; decide)) hit

theorem keptRead (e : Loaded l a) (fr : CallFrame a s) (v : Address)
    (mem : ((buffers a).code .linuxRV).Contains v ∨ ((buffers a).callee .linuxRV).Contains v) :
    mappedRead a.physical s v = mappedRead a.physical a.initial v := by
  unfold mappedRead
  rw [← fr.2 _ (e.codeProtected v mem)]
  rfl

theorem nestedLink (e : Loaded l a) (fr : CallFrame a s) :
    Linked a.callee (traceBuffers (buffers a)) (mappedRead a.physical s) := by
  let p := buffers a
  let edge := (linkMap .linuxRV).release
  have member : (⟨(linkMap .linuxRV).heapEntry, edge.site, edge.call, edge.next⟩ :
      Quic.HeapFree.Registered.Edge) ∈ Quic.HeapFree.Registered.edges .linuxRV := by
    simp [edge, linkMap, Quic.HeapFree.Registered.edges]
  have rel := actual_release e
  have ep : p.entry = l.actualEntry := buffer_entry e
  have g : Geometry .linuxRV p := e.geometry
  have sub : inside (p.code .linuxRV) a.callee.actualCall 6 := by
    rw [rel.1,← ep]
    exact inside_offset g.codeValid (d := 126) (w := 6) (by change 126+6 ≤ 174; decide) (by decide)
  refine ⟨_,member,e.link.1,e.link.2.1,?_,Nat.le_trans sub.2 g.codeValid,?_,?_,?_⟩
  · change p.entry+130 = _
    rw [ep,rel.2.2]
  · exact fun v hs hr => g.stateApart (p.code .linuxRV) (by simp) v hs (contains_within sub hr)
  · exact fun v hs hr => g.stackApart (p.code .linuxRV) (by simp) v
      (offsetWithin g v hs) (contains_within sub hr)
  · intro i fit
    change i < 6 at fit
    have insideCode := address_inside (Region.mk a.callee.actualCall 6)
      (Nat.le_trans sub.2 g.codeValid) (off := i) fit
    have atIndex : a.callee.actualCall + BitVec.ofNat 64 i =
        l.actualEntry + BitVec.ofNat 64 (126 + i) := by
      rw [rel.1,BitVec.ofNat_add,BitVec.add_assoc]; rfl
    have bound : 126 + i < (fetchImage .linuxRV).length := by change 126 + i < 174; omega
    rw [keptRead e fr _ (.inl (contains_within sub insideCode)),atIndex,e.wrapperCode _ bound]
    have same : ∀ j : Fin 6, (fetchImage .linuxRV)[126 + j.val]!.toBitVec =
        (edge.call ++ edge.next)[j.val]!.toBitVec := by decide +kernel
    have hi : i < (edge.call ++ edge.next).length := fit
    simpa only [getElem!_pos,hi,bound] using same ⟨i,fit⟩

end Quic.StreamAdvance.RISCV64
