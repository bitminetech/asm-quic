import Proofs.QuicOnStreamFrameBridge
import Expected.QuicOnStreamFrameRISCV64Lease
import Proofs.QuicOnStreamFrameRISCV64SegmentCall

noncomputable section
namespace Quic.OnStreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnStreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open Quic.StreamFree.Registered (subinside)
open Quic.HeapAlloc.Registered (offset_in)
variable {m : Bytes}

theorem Inserting.linked (e : Loaded load a) (k : Inserting a m s) :
    SegmentAdd.Registered.callerBinding a.calls.segment (a.b.segment .linuxRV) (mappedRead a.physical s)
      (fun v n => ∀ i < n, (mapping a s).executable (v + BitVec.ofNat 64 i)) := by
  apply segmentBinding e.geometry e.located e.link e.incoming.1
  · intro i hi
    have hit : Executable .linuxRV a.b (a.b.entry + BitVec.ofNat 64 i) :=
      ⟨_,List.mem_cons_self,e.geometry.site hi⟩
    have frozen := k.frame.1.ram _ (e.protectedCode _ (.inl hit))
    rw [← e.wrapper i hi]
    unfold mappedRead
    rw [frozen]
  · exact fun _ _ _ _ _ => trivial


theorem segmentRegisters (e : Loaded load a) (k : Inserting a m s) :
    ∀ r ∈ [.x8,.x9,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27],
      (s.regs.get? r).isSome := by
  intro r h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [← k.frame.1.regs _ (by simp [duringCall,volatileReg,ScratchRegister])]
    exact e.registers .x8 (by decide)
  · have hv := word_seen k.savedState (by decide)
    change s.regs.get? .x9 = some _ at hv
    rw [hv]; rfl
  · have hv := word_seen k.savedInputAddr (by decide)
    change s.regs.get? .x18 = some _ at hv
    rw [hv]; rfl
  · have hv := word_seen k.savedPayload (by decide)
    change s.regs.get? .x19 = some _ at hv
    rw [hv]; rfl
  · have hv := word_seen k.savedOutput (by decide)
    change s.regs.get? .x20 = some _ at hv
    rw [hv]; rfl
  · have hv := word_seen k.savedOffset (by decide)
    change s.regs.get? .x21 = some _ at hv
    rw [hv]; rfl
  · have hv := word_seen k.savedStop (by decide)
    change s.regs.get? .x22 = some _ at hv
    rw [hv]; rfl
  · have hv := word_seen k.savedSlot (by decide)
    change s.regs.get? .x23 = some _ at hv
    rw [hv]; rfl
  · have hv := word_seen k.savedPtr (by decide)
    change s.regs.get? .x24 = some _ at hv
    rw [hv]; rfl
  · rw [← k.frame.1.regs _ (by simp [duringCall,volatileReg,ScratchRegister])]
    exact e.registers .x25 (by decide)
  · rw [← k.frame.1.regs _ (by simp [duringCall,volatileReg,ScratchRegister])]
    exact e.registers .x26 (by decide)
  · rw [← k.frame.1.regs _ (by simp [duringCall,volatileReg,ScratchRegister])]
    exact e.registers .x27 (by decide)

theorem segmentWrites (g : Geometry .linuxRV a.b) {v : Address} {n : Nat}
    (h : Quic.SegmentAdd.RISCV64.canWrite (a.b.segment .linuxRV) v n) : canWrite a.b v n := by
  refine ⟨h.1,h.2.1,?_⟩
  rcases h.2.2 with out|arena|stack
  · exact .inl (subinside g.answerWords.1 out)
  · exact .inr (.inl arena)
  · exact .inr (.inr (subinside g.innerScratch (subinside g.segmentWrite stack)))

theorem segmentSeparate (e : Loaded load a) {v : Address} {n : Nat}
    (h : Quic.SegmentAdd.RISCV64.canWrite (a.b.segment .linuxRV) v n)
    (i : Nat) (hi : i < n) : ¬ segmentFootprint a (a.physical (v + BitVec.ofNat 64 i)).toNat := by
  have w := segmentWrites e.geometry h
  rintro (prior|⟨z,inside,eq⟩)
  · exact e.writesApart v n w i hi prior
  · have dest := e.writeInjective v z n w i hi (BitVec.eq_of_toNat_eq eq.symm)
    subst z
    have g := segmentGeometry e.geometry
    have valid {r : Region} (hr : r ∈ (a.b.segment .linuxRV).regions .linuxRV) :=
      g.valid r (by simp [hr])
    rcases h.2.2 with out|arena|stack
    · have hr : (a.b.segment .linuxRV).result ∈ (a.b.segment .linuxRV).regions .linuxRV :=
        by simp [SegmentAdd.Registered.Buffers.regions]
      exact g.args _ hr _ inside (offset_in (valid hr) out hi)
    · have hr : (a.b.segment .linuxRV).arena ∈ (a.b.segment .linuxRV).regions .linuxRV := List.mem_cons_self
      exact g.args _ hr _ inside (offset_in (valid hr) arena hi)
    · have hr : (a.b.segment .linuxRV).stack .linuxRV ∈ (a.b.segment .linuxRV).regions .linuxRV :=
        by simp [SegmentAdd.Registered.Buffers.regions]
      have keep : Quic.HeapFree.Registered.inside ((a.b.segment .linuxRV).stack .linuxRV) v n :=
        ⟨stack.1,Nat.le_trans stack.2 (by exact Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩
      exact g.args _ hr _ inside (offset_in (valid hr) keep hi)

end Quic.OnStreamFrame.RISCV64
