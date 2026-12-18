import Proofs.QuicRecordSentRISCV64RecordContext

noncomputable section
namespace Quic.RecordSent.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open Quic.HeapAlloc.Registered (offset_in)
open Quic.RISCV64.WordRAM

theorem stableText (e : Loaded load a) (f : CallFrame a s) {v}
    (hit : Executable .linuxRV a.b v) :
    mappedRead a.physical s v = mappedRead a.physical a.initial v := by
  unfold mappedRead
  rw [← f.ram _ (e.protectedCode v (.inl hit))]

theorem wrapperImage (e : Loaded load a) (f : CallFrame a s) :
    readsImage (mappedRead a.physical s) a.b.entry (fetchImage .linuxRV) := by
  intro i hi
  have hit := offset_in e.geometry.code (a := a.b.entry) (w := (fetchImage .linuxRV).length)
    ⟨Nat.le_refl _,Nat.le_refl _⟩ hi
  exact (stableText e f ⟨_,by simp [Buffers.images],hit⟩).trans (e.wrapper _ hi)

theorem terminalPad (e : Loaded load a) (f : CallFrame a s) :
    mappedBytes (mapping a s) (a.b.record + 42) 2 = 0x0013 := by
  have stable (i : Nat) (hi : i < 44) := stableText e f
    (v := a.b.record + BitVec.ofNat 64 i)
    ⟨_,by simp [Buffers.images],offset_in e.geometry.recordValid (a := a.b.record)
      (w := 44) ⟨Nat.le_refl _,Nat.le_refl _⟩ hi⟩
  have left := stable 42 (by decide)
  have right := stable 43 (by decide)
  rw [← e.terminalPadding]
  change (mappedRead a.physical s (a.b.record + 42 + 1) ++ mappedRead a.physical s (a.b.record + 42)) =
    (mappedRead a.physical a.initial (a.b.record + 42 + 1) ++ mappedRead a.physical a.initial (a.b.record + 42))
  rw [BitVec.add_assoc]
  change (mappedRead a.physical s (a.b.record + BitVec.ofNat 64 43) ++
    mappedRead a.physical s (a.b.record + BitVec.ofNat 64 42)) =
    (mappedRead a.physical a.initial (a.b.record + BitVec.ofNat 64 43) ++
    mappedRead a.physical a.initial (a.b.record + BitVec.ofNat 64 42))
  rw [left,right]

theorem recordInput (e : Loaded load a) (h : RecordReady a s) :
    Quic.RecordAt.RISCV64.inputWords ⟨recordContext e h,s⟩ = lookupInput a.x := by
  let c := recordContext e h
  change Quic.RecordAt.RISCV64.inputWords ⟨c,s⟩ = _
  unfold Quic.RecordAt.RISCV64.inputWords
  dsimp only
  rw [← c.ringBase,← c.capacity,← c.head,← c.index]
  rfl

theorem recordEntry (e : Loaded load a) (h : RecordReady a s) :
    Quic.RecordAt.RISCV64.LoadedEntry a.calls.record ⟨recordContext e h,s⟩ := by
  have g := e.geometry
  have f := h.held.frame.1
  have hit := recordInside e.located e.link e.incoming.1 g
  have d := g.resultText (show a.b.code .linuxRV ∈ a.b.images .linuxRV by simp [Buffers.images])
  have text := wrapperImage e f
  refine ⟨rfl,e.located.record,record_aligned e,?_,?_,recordLinked e.located e.link e.incoming.1 text,
    subvalid g.code hit,fun _ _ => trivial,?_,g.recordValid,g.resultText
    (show a.b.recordCode .linuxRV ∈ a.b.images .linuxRV by simp [Buffers.images]),
    ⟨trivial,trivial⟩,terminalPad e f⟩
  · rw [recordInput e h]
    exact appendPosition e.input.valid
  · rw [recordCall e.located e.link e.incoming.1,BitVec.add_assoc]
    rfl
  · exact fun _ o i => d _ o (submem hit i)

end Quic.RecordSent.RISCV64
