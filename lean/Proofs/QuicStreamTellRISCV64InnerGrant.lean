import Proofs.QuicStreamTellRISCV64InnerReady

noncomputable section
namespace Quic.StreamTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Baseline (Region)
open Quic.HeapAlloc.Registered (offset_in inside_offset offset_nat)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (subvalid submem)
open Quic.Put24.Contract (Load)
open Quic.StreamTell.Registered

set_option maxRecDepth 50000
set_option maxHeartbeats 12000000

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {out : Address}
    {q : Request} {i : Fin 5} {inner : Load .linuxRV}

open Quic.StreamHandle.RISCV64 (site beforeEffect finishStage beforeFinishEffect snapshot)
open Quic.StreamFree.Registered (wordAt written wordPreserved wordWritten)
open Quic.HeapAlloc (Bytes)
open Quic.TPRead.Registered (readsImage)

theorem innerFetch (z : StreamImage a inner) (j : Nat) (h : j ∈ Handle.RISCV64.offsets) :
    Sail.BitVec.access (inner.actualEntry + BitVec.ofNat 64 j) 0 = 0#1 ∧
    inside (innerCode inner) (inner.actualEntry + BitVec.ofNat 64 j) 4 ∧
    inside (innerCode inner) (inner.actualEntry + BitVec.ofNat 64 j) 2 ∧
    inside (innerCode inner) (inner.actualEntry + BitVec.ofNat 64 j + 2) 2 := by
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
  have bound := List.mem_range.mp hk
  have ok : 4*k+4 ≤ (innerCode inner).size := by change 4*k+4 ≤ 80;omega
  refine ⟨?_,inside_offset z.nested ok (by decide),
    inside_offset z.nested (d := 4*k) (by omega) (by decide),?_⟩
  · apply halfword_aligned_of_toNat
    have := z.innerAligned
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · rw [BitVec.add_assoc,show BitVec.ofNat 64 (4*k)+2 = BitVec.ofNat 64 (4*k+2) from
      (BitVec.ofNat_add _ _).symm]
    exact inside_offset z.nested (d := 4*k+2) (by omega) (by decide)

theorem InnerReady.grant {p : Handle.RISCV64.CallState} (h : InnerReady a inner p)
    (e : Loaded l a) (z : StreamImage a inner) :
    ∃ ctx : StreamHandle.RISCV64.NestedPlatform p, ctx.mapping = mapping a p.entry := by
  have g := e.geometry
  have table : inside a.b.state (a.b.arena+928) 8 := g.metadata (d := 928) (by decide)
  have gen := g.generationInside.2
  have al : a.b.stream.toNat % 4 = 0 := by have := g.streamBaseAligned;omega
  have ar := g.tableAlignment (d := 928) (by decide) (by decide)
  have rtable := e.reads _ h.frame (a.b.arena+928) 8 ⟨by decide,ar,.inl table⟩
  have rgen := e.reads _ h.frame a.b.stream 4 ⟨by decide,al,.inl gen⟩
  have stride := handleAccess g 8 (by decide) (by decide)
  have slot := handleSlot g
  have rstride := e.reads _ h.frame _ _ stride.2
  have rslot := e.reads _ h.frame _ _ slot.2
  have wr : canWrite a.b p.output 8 := ⟨by decide,h.align,.inr (.inl h.dest)⟩
  have apart := g.handleSeparate h.dest
  have output := g.recordStack h.dest
  have area := subvalid g.scratch g.handleScratch
  have first := (g.handleWord (d := 8) (by decide)).1
  have second : inside (a.b.scratch .linuxRV) (handleStack a.b) 8 := by
    simpa [handleStack,handleFrame] using (g.handleWord (d := 0) (by decide)).1
  obtain ⟨misa,supervisor,machine,privilege,_⟩ := e.live _ h.frame
  obtain ⟨status,mode,reg,mprv,translation⟩ := e.translation _ h.frame.regs
  refine ⟨{
    mapping := mapping a p.entry
    footprint := a.footprint
    scope := streamRAMScope a.b inner
    platform := z.ordinary _ h.frame
    wordPlatform := z.words _ h.frame
    separate := ?_
    targetAligned := by rw [h.target];exact streamAlign z 11
    misa := misa
    supervisor := supervisor
    machine := machine
    privilege := privilege
    mstatus := ⟨status,reg,mprv⟩
    mode := ⟨mode,translation⟩
    tableAligned := by rw [h.table];exact ar
    tableExtent := by rw [h.table];exact subvalid g.state table
    tableReadable := by rw [h.table];exact fun _ k => e.readable _ (.inl (offset_in g.state table k))
    outputApartTable := by rw [h.table];exact fun v hv ht => apart v hv (submem table ht)
    strideAligned := by rw [h.stride];exact stride.1.2.1
    strideExtent := by rw [h.stride];exact subvalid g.scratch first
    strideReadable := by
      rw [h.stride]
      exact fun _ k => e.readable _ (.inr (.inr (.inr (submem (Geometry.scratchStack _ _)
        (offset_in g.scratch first k)))))
    outputApartStride := by
      rw [h.stride]
      exact fun v hv ht => output v hv (submem (inside_offset area (d := 8) (w := 8)
        (by change 8+8 ≤ 32;decide) (by decide)) ht)
    slotAligned := by rw [h.slot];exact slot.1.2.1
    slotExtent := by rw [h.slot];exact subvalid g.scratch second
    slotReadable := by
      rw [h.slot]
      exact fun _ k => e.readable _ (.inr (.inr (.inr (submem (Geometry.scratchStack _ _)
        (offset_in g.scratch second k)))))
    outputApartSlot := by
      rw [h.slot]
      exact fun v hv ht => output v hv ⟨ht.1,Nat.lt_of_lt_of_le ht.2 (Nat.add_le_add_left (by change 8 ≤ 32;decide) _)⟩
    generationAligned := by rw [h.gen];exact al
    generationExtent := by rw [h.gen];exact subvalid g.state gen
    generationReadable := by rw [h.gen];exact fun _ k => e.readable _ (.inl (offset_in g.state gen k))
    outputApartGeneration := by rw [h.gen];exact fun v hv ht => apart v hv (submem gen ht)
    outputAligned := h.align
    outputExtent := subvalid g.list h.dest
    codeExtent := by rw [h.pc];exact z.nested
    codeExecutable := by
      rw [h.pc]
      exact fun _ k => z.executable _ (.inr (offset_in z.nested (a := inner.actualEntry)
        (w := 80) (by simp [HeapAlloc.Registered.inside,innerCode]) k))
    outputCode := by
      rw [h.pc]
      exact fun v hv hc => (z.fixed v (.inr hc)).1.2.1 (submem h.dest hv)
    codeAligned := by rw [h.pc];exact fun _ k => (innerFetch z _ k).1
    codeScope := ?_
    code := by rw [h.pc];exact z.fetch _ h.frame
    tableScope := by rw [h.table];exact .inl ⟨rfl,.inl ⟨rfl,rfl⟩⟩
    tableLoad := by rw [h.table];exact ⟨_,rtable.1,rtable.2.1⟩
    tableUnmasked := by rw [h.table];exact rtable.2.2.1
    table := h.tableVal
    strideScope := by rw [h.stride];exact .inl ⟨rfl,.inr (.inl ⟨rfl,rfl⟩)⟩
    strideLoad := by rw [h.stride];exact ⟨_,rstride.1,rstride.2.1⟩
    strideUnmasked := by rw [h.stride];exact rstride.2.2.1
    stride := h.strideVal
    slotScope := by rw [h.slot];exact .inl ⟨rfl,.inr (.inr (.inl ⟨rfl,rfl⟩))⟩
    slotLoad := by rw [h.slot];exact ⟨_,rslot.1,rslot.2.1⟩
    slotUnmasked := by rw [h.slot];exact rslot.2.2.1
    slot := h.slotVal
    generationScope := by rw [h.gen];exact .inl ⟨rfl,.inr (.inr (.inr (⟨rfl,rfl⟩)))⟩
    generationLoad := by rw [h.gen];exact ⟨_,rgen.1,rgen.2.1⟩
    generationUnmasked := by rw [h.gen];exact rgen.2.2.1
    generation := h.genVal
    output := by rw [h.physical];exact e.words _ h.frame _ wr
  },rfl⟩
  · rw [h.physical]
    intro j hj
    have away := e.writesApart _ _ wr j hj
    rw [e.writeLinear _ _ wr j hj] at away
    exact away
  · rw [h.pc]
    intro j hj
    obtain ⟨_,full,low,high⟩ := innerFetch z j hj
    exact ⟨.inr ⟨rfl,full⟩,.inr ⟨rfl,low⟩,.inr ⟨rfl,high⟩⟩

end Quic.StreamTell.RISCV64
