import Expected.QuicStreamOutRISCV64IndexImage
import Proofs.QuicStreamOutIndexAccess
import Proofs.QuicStreamOutRISCV64IndexLaunch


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


open Quic.HeapAlloc.Registered (offset_in)
open Quic.TPRead.Registered (readsImage)
open Quic.RISCV64.WordRAM

theorem LiveIndex.values (e : Loaded l a) (h : LiveIndex a s) :
    (fun v => mappedBytes (mapping a s) v 8) (tablePtr a.b) = BitVec.ofNat 64 a.b.table ∧
    (fun v => mappedBytes (mapping a s) v 8) (indexInput .linuxRV a.b) = BitVec.ofNat 64 a.b.streamOffset := by
  have g := e.geometry
  have tab : (tablePtr a.b).toNat + 8 ≤ 2^64 := subvalid g.state g.tableCell.1
  have arg : (indexInput .linuxRV a.b).toNat + 8 ≤ 2^64 := subvalid g.scratch g.indexCells.1
  have ofst : indexOffset .linuxRV = 112 := by rfl
  constructor
  · apply (mappedWord tab (a := a) (s := s) rfl).trans
    exact h.bank.table g e.fields (mappedWord tab rfl)
  · apply (mappedWord arg (a := a) (s := s) rfl).trans
    rw [indexInput,ofst]
    exact h.bank.value 112 _ List.mem_cons_self

theorem indexTarget (e : Loaded l a) :
    a.b.child .index = (a.calls (indexSite .linuxRV)).actualEntry :=
  Call.lookup.target e.located

def indexState (a : Invocation) (s : RAMMachine) : StreamIndex.RISCV64.CallState :=
  ⟨s,a.b.child .index,tablePtr a.b,indexInput .linuxRV a.b,indexOutput .linuxRV a.b,
    a.physical (indexOutput .linuxRV a.b),BitVec.ofNat 64 a.b.table,BitVec.ofNat 64 a.b.streamOffset,
    resume a.b .lookup⟩

theorem indexRead (e : Loaded l a) (h : LiveIndex a s) {v : Address}
    (which : v = tablePtr a.b ∨ v = indexInput .linuxRV a.b) :
    indexScope a.b v 8 (.Load .Data) ∧ OrdinaryRead (mapping a s) s v 8 (.Load .Data) ∧
      (transform_effective_address (.Virtaddr v) (.Load .Data)).run s = .ok (.Virtaddr v) s := by
  have g := e.geometry
  have ok : canRead a.b v 8 := by
    rcases which with rfl|rfl
    · exact ⟨by decide,g.tableCell.2.2,.inl g.tableCell.1⟩
    · exact ⟨by decide,g.indexAligned.1,.inr (.inr (.inr g.indexInputRead))⟩
  obtain ⟨tr,read,mask,_⟩ := e.reads s h.frame.platform v 8 ok
  exact ⟨.inr ⟨rfl,rfl,which⟩,⟨_,tr,read⟩,mask⟩

theorem indexLinkAt (e : Loaded l a) (h : LiveIndex a s) :
    StreamIndex.Registered.LinkedCall .linuxRV (a.calls (indexSite .linuxRV)) (mapping a s).byteAt
      (fun addr n => ∀ i < n, (mapping a s).executable (addr + BitVec.ofNat 64 i))
      (indexInput .linuxRV a.b) (indexOutput .linuxRV a.b) (childSP .linuxRV a.b) := by
  have top : childSP .linuxRV a.b = a.b.fp .linuxRV := by
    rw [childSP,show (Quic.Put24.Contract.Profile.linuxRV).stack = 0 from rfl];simp
  rw [top]
  apply e.geometry.indexLink e.incoming.1 e.located e.link
  · intro i hi
    have loc : Executable .linuxRV a.b (a.b.entry + BitVec.ofNat 64 i) := regionByte (i := i) e.geometry.code hi
    have same := h.frame.ram _ (e.protectedCode _ (.inl loc))
    change mappedRead a.physical s (a.b.entry + BitVec.ofNat 64 i) = _
    rw [mappedRead,← same]
    exact e.wrapper i hi
  · intro addr n hit i hi
    exact e.executable _ (offset_in e.geometry.code hit hi)

theorem grantIndex (e : Loaded l a) (img : IndexImage a) (h : LiveIndex a s) :
    ∃ c : StreamIndex.RISCV64.Context, c.p = indexState a s ∧ c.mapping = mapping a s ∧
      c.stack = childSP .linuxRV a.b ∧ StreamIndex.RISCV64.Entry (a.calls (indexSite .linuxRV)) ⟨c,s⟩ ∧
      indexGrant a s := by
  have g := e.geometry
  have frame := h.frame.platform
  have addr := indexTarget e
  have ret : resume a.b .lookup = (a.calls (indexSite .linuxRV)).actualCall + 4 := resume_eq e _
  have link : Sail.BitVec.access (resume a.b .lookup) 0 = 0#1 := by
    unfold resume
    rw [e.located.entry]
    exact address_aligned e 82 (by decide)
  obtain ⟨ts,table,tu⟩ := indexRead e h (.inl rfl)
  obtain ⟨iscope,arg,iu⟩ := indexRead e h (.inr rfl)
  obtain ⟨status,mode,st,mprv,translation⟩ := e.translation _ frame.regs
  obtain ⟨misa,supervisor,machine,user,_⟩ := e.live _ frame
  have aligned : ∀ i ∈ StreamIndex.RISCV64.offsets,
      Sail.BitVec.access (a.b.child .index + BitVec.ofNat 64 i) 0 = 0#1 := by
    intro i hi
    apply halfword_aligned_of_toNat
    have spec : ∀ d ∈ StreamIndex.RISCV64.offsets, d % 2 = 0 := by decide
    have := spec i hi
    have := img.aligned
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  have separate : ∀ i < 8, ¬ indexKeep a (a.physical (indexOutput .linuxRV a.b) + BitVec.ofNat 64 i).toNat :=
    fun i hi bad => bad i hi rfl
  have out := e.words s frame (indexOutput .linuxRV a.b) ⟨by decide,g.indexAligned.2,g.indexWrite⟩
  let c : StreamIndex.RISCV64.Context :=
    ⟨indexState a s,mapping a s,indexKeep a,indexScope a.b,img.platform _ frame,img.words _ frame,
      separate,h.pc,h.table,h.input,h.output,h.returning,childSP .linuxRV a.b,h.sp,g.nested_aligned,
      link,misa,supervisor,machine,user,⟨status,st,mprv⟩,⟨mode,translation⟩,
      g.tableCell.2.2,g.indexAligned.1,g.indexAligned.2,subvalid g.state g.tableCell.1,
      subvalid g.scratch g.indexCells.1,subvalid g.scratch g.indexCells.2.1,img.region.valid,
      fun _ hi => e.readable _ (.inl (offset_in g.state g.tableCell.1 hi)),
      fun _ hi => e.readable _ (.inr (.inr (.inr (offset_in g.stack g.indexInputRead hi)))),
      img.executable,g.indexTable,g.indexApart.2,g.indexCode img.region,aligned,
      fun i hi => ⟨.inl ⟨rfl,i,hi,.inl ⟨rfl,.inl rfl⟩⟩,
        .inl ⟨rfl,i,hi,.inl ⟨rfl,.inr rfl⟩⟩,.inl ⟨rfl,i,hi,.inr ⟨rfl,rfl⟩⟩⟩,
      img.code _ frame,ts,table,tu,(h.values e).1.symm,iscope,arg,iu,(h.values e).2.symm,out⟩
  obtain ⟨layout,base,ptr,apart⟩ := g.indexLayout rfl rfl
  have arena : s.regs.get? .x25 = some layout.stream.stateBase := by rw [base];exact h.arena
  have entry : StreamIndex.RISCV64.Entry (a.calls (indexSite .linuxRV)) ⟨c,s⟩ :=
    ⟨rfl,addr,img.aligned,⟨layout,arena,ptr,apart⟩,ret,indexLinkAt e h⟩
  exact ⟨c,rfl,rfl,rfl,entry,c,rfl,rfl,entry⟩

end Quic.StreamOut.RISCV64
