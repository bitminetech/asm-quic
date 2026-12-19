import Proofs.QuicRecordSentRISCV64EnterSpace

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
open Quic.Space.Registered (LinkedCall)


theorem spaceWord (e : Loaded load a) (h : SpaceReady a s) :
    mappedBytes (mapping a s) (a.b.request + 16) 8 = BitVec.ofNat 64 a.x.space := by
  have input := e.geometry.requestWord (d := 16) (by decide) (by decide)
  have fit : (a.b.request + 16).toNat + 8 ≤ 2^64 := subvalid e.geometry.event input.hit
  rw [read_word a _ _ fit,spaceRead e h]

def spaceState (a : Invocation) (s : RAMMachine) : Quic.Space.RISCV64.CallState :=
  ⟨s,a.b.space,a.b.request + 16,a.b.locator .linuxRV,a.physical (a.b.locator .linuxRV),
    BitVec.ofNat 64 a.x.space,a.b.entry + 200⟩

def spaceContext (e : Loaded load a) (h : SpaceReady a s) : Quic.Space.RISCV64.Context := by
  have g := e.geometry
  have f := h.held.frame.1
  have l := e.live s f.platform
  have tr := e.translation s f.platform.regs
  have input := g.requestWord (d := 16) (by decide) (by decide)
  have text := g.spaceWindow (w := 20) (by decide)
  have read := leafRead e f (reqRead e input)
  refine ⟨spaceState a s,mapping a s,lookupFootprint a,leafScope a,e.leafPlatform s f.platform,
    e.leafStore s f.platform,separateSlot e,h.pc,h.input,h.output,h.link,frameBase a.b,h.held.sp,
    g.fp_aligned,?_,l.1,l.2.1,l.2.2.1,l.2.2.2.1,?_,?_,input.aligned,
    g.locator.2.2,subvalid g.event input.hit,g.resultValid,text.1,fun _ _ => trivial,
    fun _ _ => trivial,g.locatorRequest,text.2,?_,?_,e.spaceFetch s f.platform,
    .inl ⟨rfl,.inr ⟨Nat.le_refl _,Nat.le_refl _⟩⟩,read.1,read.2,(spaceWord e h).symm,
    e.words s f.platform _ (locatorWrite e)⟩
  · have al := address_aligned e 200 (by decide)
    unfold address at al
    rw [← e.located.entry] at al
    exact al
  · exact tr.elim fun status ht => ht.elim fun _ ht => ⟨status,ht.1,ht.2.1⟩
  · exact tr.elim fun _ ht => ht.elim fun mode ht => ⟨mode,ht.2.2⟩
  · intro i hi
    change Sail.BitVec.access (a.b.space + BitVec.ofNat 64 i) 0 = 0#1
    apply halfword_aligned_of_toNat
    have := space_aligned e
    have even := (show ∀ j ∈ Quic.Space.RISCV64.offsets, j % 2 = 0 by decide +kernel) i hi
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · intro i hi
    have w := (show ∀ j ∈ Quic.Space.RISCV64.offsets, j+4 ≤ 22 by decide +kernel) i hi
    exact fetchScope (a := a) (base := a.b.space) (g.spaceWindow (w := 22) (by decide)).1 w
      (fun _ _ hit => .inr ⟨rfl,.inr hit⟩)

theorem spaceEntry (e : Loaded load a) (h : SpaceReady a s) :
    Quic.Space.RISCV64.Entry a.calls.space ⟨spaceContext e h,s⟩ := by
  refine ⟨rfl,e.located.space,space_aligned e,?_,?_,?_⟩
  · change Quic.Space.Registered.validIndex (mappedBytes (mapping a s) (a.b.request + 16) 8)
    rw [spaceWord e h]
    exact validSpace e.input.valid
  · rw [spaceCall e.located e.link e.incoming.1,BitVec.add_assoc]
    rfl
  · exact spaceLinked e.located e.link e.incoming.1 e.geometry (wrapperImage e h.held.frame.1)
      (exec := fun v n => ∀ i < n, (mapping a s).executable (v + BitVec.ofNat 64 i))
      (fun _ _ => trivial)

end Quic.RecordSent.RISCV64
