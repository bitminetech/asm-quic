import Proofs.QuicStreamOutRISCV64DeleteFacts

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {m : Bytes} {n : Nat}
open Quic.Put24.Contract (Profile)

open Quic.StreamFree.Registered (wordAt)


theorem AtDelete.platform (h : AtDelete a m s) {t : RAMMachine}
    (f : ResidentFrame a.footprint s t) : PlatformFrame a t :=
  ⟨fun r hr => (h.frame.platform.regs r hr).trans
    (f.regs r (fun scratch => hr (.inl (.inl scratch)))),
    fun i hi => (h.frame.ram i hi).trans (f.ram i hi),
    fun i hi => f.retains i (h.frame.retains i hi)⟩

theorem AtDelete.granted (h : AtDelete a m s) (e : Loaded l a) (z : RemoveImage a) :
    RangesRemove.RISCV64.Platform (removeContext a s) := by
  have g := e.geometry
  have frame := h.frame.platform
  obtain ⟨isa,supervisor,machine,privilege,_⟩ := e.live _ frame
  obtain ⟨status,mode,ms,mprv,_⟩ := e.translation s frame.regs
  have cap : (RangesRemove.RISCV64.capacity (removeContext a s)).toNat = 4 := by
    rw [(h.args e).2];rfl
  have lo : (112,0) ∈ deleteSlots a := List.mem_cons_of_mem _ List.mem_cons_self
  have hi : (120,4) ∈ deleteSlots a := List.mem_cons_self
  have count : canWrite a.b (listBase a.b) 1 :=
    ⟨.inl rfl,by omega,Geometry.countWrite _ _⟩
  have endpoints (v : Address)
      (hit : RangesRemove.RISCV64.SpaceWord (RangesRemove.RISCV64.capacity (removeContext a s)).toNat
        (listBase a.b) v) : canRead a.b v 8 ∧ canWrite a.b v 8 := by
    rw [cap] at hit
    obtain ⟨slot,half,fit,part,rfl⟩ := hit
    obtain ⟨range,align⟩ := g.lossEndpoint slot half fit part
    exact ⟨⟨by simp,align,.inl (subinside g.lossBounds range)⟩,⟨by simp,align,lossWrite _ range⟩⟩
  refine ⟨.inl cap,?_,g.streamAligned (i := 128) (by decide) (by decide),
    (h.bank.aligned _ _ lo).2.2,isa,supervisor,machine,⟨status,ms,mprv⟩,privilege,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change Sail.BitVec.access (a.b.child .remove) 0 = 0#1
    have al := z.aligned
    apply halfword_aligned_of_toNat
    omega
  · intro t f
    obtain ⟨_,md,_,_,tr⟩ := e.translation t (h.platform f).regs
    exact ⟨md,tr⟩
  · intro t off f hit
    exact z.fetch t (h.platform f) off hit
  · intro t v f grant
    have access : canRead a.b v 8 := by
      rcases grant with (rfl | rfl) | range
      · exact ⟨by simp,(h.bank.aligned _ _ lo).2.2,h.bank.cellRead g lo⟩
      · change canRead a.b (cell .linuxRV a.b 112+8) 8
        rw [show cell .linuxRV a.b 112+8 = cell .linuxRV a.b 120 by unfold cell;rw [BitVec.add_assoc];rfl]
        exact ⟨by simp,(h.bank.aligned _ _ hi).2.2,h.bank.cellRead g hi⟩
      · exact (endpoints _ range).1
    obtain ⟨tr,read,eff,_⟩ := e.reads t (h.platform f) v 8 access
    exact ⟨eff,⟨a.physical v,tr,read⟩⟩
  · intro t f
    obtain ⟨tr,read,eff,_⟩ := e.reads t (h.platform f) (listBase a.b) 1
      ⟨.inl rfl,by omega,.inl g.countInside⟩
    exact ⟨eff,⟨a.physical _,tr,read⟩⟩
  · exact fun t f => e.byteStores t (h.platform f) _ count
  · simpa [removeContext,listBase] using e.writesApart _ _ count 0 (by decide)
  · exact fun t v f grant => e.words t (h.platform f) v (endpoints v grant).2
  · intro v grant i hi
    have wr := (endpoints v grant).2
    rw [← show a.physical (v+BitVec.ofNat 64 i) = (removeContext a s).physical v + BitVec.ofNat 64 i from
      e.writeLinear v _ wr i hi]
    exact e.writesApart v _ wr i hi

end Quic.StreamOut.RISCV64
