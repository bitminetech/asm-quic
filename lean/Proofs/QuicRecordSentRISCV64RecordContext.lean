import Proofs.QuicRecordSentRISCV64RecordAccess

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


open Quic.HeapAlloc.Registered (offset_in offset_nat inside_offset)
open Quic.StreamFree.Registered (subinside)
open Quic.RISCV64.WordRAM

theorem recordWindow (g : Geometry .linuxRV a.b) :
    inside (a.b.recordCode .linuxRV) a.b.record 42 :=
  ⟨Nat.le_refl _,Nat.add_le_add_left (by change 42 ≤ 44; decide) _⟩

theorem recordEven (e : Loaded load a) (j : Nat) (hj : j ∈ Quic.RecordAt.RISCV64.offsets) :
    Sail.BitVec.access (a.b.record + BitVec.ofNat 64 j) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  have := record_aligned e
  have even := (show ∀ i ∈ Quic.RecordAt.RISCV64.offsets, i % 2 = 0 by decide +kernel) j hj
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

def recordContext (e : Loaded load a) (h : RecordReady a s) : Quic.RecordAt.RISCV64.Context := by
  have g := e.geometry
  have f := h.held.frame.1
  have l := e.live s f.platform
  have tr := e.translation s f.platform.regs
  have header := e.input.header g
  have idx := e.input.usedWord g
  have head := subvalid g.state header
  have index := subvalid g.state idx.hit
  have text := subvalid g.recordValid (recordWindow (a := a) g)
  have d := g.resultText (show a.b.recordCode .linuxRV ∈ a.b.images .linuxRV by simp [Buffers.images])
  have dis : (Region.mk (a.b.locator .linuxRV) 8).Disjoint ⟨a.b.record,42⟩ :=
    fun _ o i => d _ o (submem (recordWindow (a := a) g) i)
  have words := recordWords e h
  have ptr := headerRead e 2216 (.inr (.inr (.inr rfl)))
  have read := leafRead e f ptr.2
  have access (off : Address) (h : off = 2208 ∨ off = 2200 ∨ off = 2192) :=
    headerRead e off (by rcases h with rfl|rfl|rfl <;> simp)
  refine ⟨ringState a s,mapping a s,lookupFootprint a,leafScope a,e.leafPlatform s f.platform,
    e.leafStore s f.platform,separateSlot e,h.pc,h.connection,h.index,h.output,h.link,frameBase a.b,h.held.sp,
    g.fp_aligned,?_,l.1,l.2.1,l.2.2.1,l.2.2.2.1,?_,?_,idx.aligned,e.input.connAligned g,
    g.locator.2.2,head,index,g.resultValid,text,fun _ _ => trivial,fun _ _ => trivial,
    fun _ _ => trivial,fun _ _ hi hj => apartBytes g.resultValid head (g.resultState header) hi hj,
    fun _ _ hi hj => apartBytes g.resultValid index (g.resultState idx.hit) hi hj,
    fun _ _ hi hj => apartBytes g.resultValid text dis hi hj,recordEven e,?_,e.recordFetch s f.platform,
    fun j hj => (access j hj).1,fun j hj => (leafRead e f (access j hj).2).1,
    fun j hj => (leafRead e f (access j hj).2).2,ptr.1,read.1,read.2,words.2.2.2.symm,
    words.2.2.1.symm,words.1.symm,e.input.valid.layout,words.2.1.symm,
    e.words s f.platform _ (locatorWrite e)⟩
  · have al := address_aligned e 56 (by decide)
    unfold address at al
    rw [← e.located.entry] at al
    exact al
  · exact tr.elim fun status ht => ht.elim fun _ ht => ⟨status,ht.1,ht.2.1⟩
  · exact tr.elim fun _ ht => ht.elim fun mode ht => ⟨mode,ht.2.2⟩
  · intro i hi
    have w := (show ∀ j ∈ Quic.RecordAt.RISCV64.offsets, j+4 ≤ 44 by decide +kernel) i hi
    exact fetchScope (a := a) (base := a.b.record) g.recordValid w
      (fun _ _ hit => .inr ⟨rfl,.inl hit⟩)

end Quic.RecordSent.RISCV64
