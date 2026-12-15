import Proofs.QuicHeapAllocX86Invariant
import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceX86Select
import Expected.QuicStreamAdvanceX86Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveX86Baseline


namespace Quic.StreamAdvance.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAdvance.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)
set_option maxRecDepth 32000
set_option maxHeartbeats 4400000
set_option linter.unusedSimpArgs false


variable {os : OS} {a : Invocation os} {l d : Load os.profile} {s : Cpu}

open Quic.HeapAlloc (Heap Write readLE)
open Quic.RangesAdd (Interval readWord)
open Quic.HeapFree.Registered (Access)
open Quic.HeapFree.X86_64 (ambient preserved)
variable {p : Buffers} {t : Cpu} {m : Bytes} {i : Nat}

theorem arena_store (p : Buffers) (m : Mem) (valid : p.stateRegion.Valid)
    {off : Nat} (fit : off + 8 ≤ p.extent) (value : Nat) :
    stateBytes (bytes (m.writeSize .q (p.state + BitVec.ofNat 64 off) (BitVec.ofNat 64 value))) p =
      (Write.mk off 8 value).apply (stateBytes (bytes m) p) := by
  let q : Quic.HeapAlloc.Registered.Buffers := ⟨0,p.state,0,0,0,0,p.extent⟩
  have nat : (p.state + BitVec.ofNat 64 off).toNat = p.state.toNat + off :=
    offset_nat valid fit (by decide : 0 < 8)
  have endFit : (p.state + BitVec.ofNat 64 off).toNat+8 ≤ 2^64 := by
    change p.state.toNat+p.extent ≤ 2^64 at valid
    omega
  have formula := Quic.HeapAlloc.X86_64.writeWord m _ value endFit
  rw [nat] at formula
  change stateBytes (Quic.HeapAlloc.X86_64.bytes _) p = _
  rw [formula]
  exact Quic.HeapAlloc.Registered.relocate_writes (bytes m) q [⟨off,8,value⟩]

def bumpTrace (p : Buffers) (k : Nat) : List Event :=
  [⟨addr p.entry 60,4,[(.write,streamAddress p k + 112,8)]⟩]

theorem bumpTraceSafe (g : Geometry os.profile p) {k : Nat} (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ bumpTrace p k, localEvent os.profile p ev := by
  intro ev mem
  simp only [bumpTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · apply siteBound g 60 4 (by decide) (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inl (fieldFit g fit 112 8 (by decide) (by decide))

theorem writeEnd (e : Loaded l a) (ctl : Control a s) (pc : Located a s 60)
    (view : View (buffers a) (arena a s) m)
    (base : s.regs.rcx = streamPtr a)
    {v : Address} (word : s.regs.rax = v) :
    ∃ t, Segment a d (bumpTrace (buffers a) (streamKey a)) s t ∧
      Located a t 64 ∧ Control a t ∧
      View (buffers a) (arena a t) ((bump (streamKey a) v).apply m) ∧
      t.regs.rcx = streamPtr a := by
  let p := buffers a
  have fit := fieldRoom a (o := 112) (by decide)
  have safe := bumpTraceSafe e.geometry (tableFit a)
  have loc : streamPtr a + 112 = p.state + BitVec.ofNat 64 (streamKey a + 112) := field _ _ 112
  let t := scalar p.entry s 60
  have path : Steps p.entry p.heapEntry (bumpTrace p (streamKey a)) s t := by
    have exec := simpleStep (t := t) e ctl pc (by decide) (by decide) (.stop t)
    simpa only [observe,bumpTrace,base] using exec
  have mem : t.mem = s.mem.writeSize .q (p.state + BitVec.ofNat 64 (streamKey a + 112)) v := by
    change s.mem.writeSize .q (s.regs.rcx + 112) (s.regs.rax) = _
    rw [base,word,loc]
  have changed : MemoryFrame p.stateRegion.Contains s.mem t.mem := by
    rw [mem]
    exact MemoryFrame.word _ _ _ (fun j hj => offset_in e.geometry.stateValid (inside_offset e.geometry.stateValid fit (by decide : 0 < 8)) hj)
  have state := ctl.memory.trans (changed.weaken (fun _ h => Or.inl h))
  refine ⟨t,Segment.straight path safe,rfl,
    ⟨ctl.sp,ctl.live,ctl.regs,ctl.ambient,state,ctl.saved.stateWrite e.geometry changed⟩,?_,base⟩
  unfold arena
  have eq := arena_store p s.mem e.geometry.stateValid fit v.toNat
  simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq] at eq
  rw [mem,eq]
  exact view.write _

end Quic.StreamAdvance.X86_64
