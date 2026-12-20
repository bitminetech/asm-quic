import Proofs.QuicAppFramesRISCV64IndexLive
noncomputable section
namespace Quic.AppFrames.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.AppFrames.Registered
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

variable {q : Quic.AppFrames.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {x : Slot}


theorem AtLookup.granted (h : AtLookup a m x s) (e : Loaded l a) (z : IndexImage a)
    (hx : x ∈ a.b.slots) (val : wordAt m (tablePtr a.b) = BitVec.ofNat 64 a.b.table) :
    ∃ c : StreamAt.RISCV64.Context, c.p.entry = s ∧ c.mapping = mapping a s ∧
      c.p.physical = a.physical (indexOutput .linuxRV a.b) ∧
      c.p.tablePtr = tablePtr a.b ∧ c.p.indexPtr = indexInput .linuxRV a.b ∧
      c.p.output = indexOutput .linuxRV a.b ∧ c.stack = childSP .linuxRV a.b ∧
      c.p.table = BitVec.ofNat 64 a.b.table ∧ c.p.index = BitVec.ofNat 64 x.index.toNat ∧
      StreamAt.RISCV64.Entry (a.calls (indexSite .linuxRV)) ⟨c,s⟩ := by
  have g := e.geometry
  have f := h.frame.platform
  have live := e.live s f
  obtain ⟨status,mode,st,mp,tr⟩ := e.translation s f.regs
  have out : canWrite a.b (indexOutput .linuxRV a.b) 8 :=
    ⟨by decide,indexOutAlign g,.inr (.inr (.inr (.inr (indexOut g))))⟩
  have table : canRead a.b (tablePtr a.b) 8 :=
    ⟨by decide,indexTableAlign g,.inl (indexTable g)⟩
  have inp : canRead a.b (indexInput .linuxRV a.b) 8 :=
    ⟨by decide,indexInAlign g,.inr (.inr (.inr (subinside (Geometry.scratchStack _ _) (indexIn g))))⟩
  let arg : StreamAt.RISCV64.CallState :=
    ⟨s,a.b.child .index,tablePtr a.b,indexInput .linuxRV a.b,indexOutput .linuxRV a.b,
      a.physical (indexOutput .linuxRV a.b),BitVec.ofNat 64 a.b.table,BitVec.ofNat 64 x.index.toNat,
      resume a.b .lookup⟩
  have target : Sail.BitVec.access arg.target 0 = 0#1 := by
    change Sail.BitVec.access (address a.b.entry (callOffset .lookup+4)) 0 = 0#1
    rw [e.located.entry]
    exact address_aligned e (callOffset .lookup+4) (by decide)
  have aligned (i : Nat) (hi : i ∈ StreamAt.RISCV64.offsets) :
      Sail.BitVec.access (arg.pc + BitVec.ofNat 64 i) 0 = 0#1 := by
    apply halfword_aligned_of_toNat
    have al := z.aligned
    have even := (by decide : ∀ j ∈ StreamAt.RISCV64.offsets, j % 2 = 0) i hi
    change (a.b.child .index + BitVec.ofNat 64 i).toNat % 2 = 0
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat];omega
  have words := h.values e val
  let c : StreamAt.RISCV64.Context :=
    ⟨arg,mapping a s,z.protectedBytes,indexScope a.b,z.stable s f,z.words s f,z.reserve,
      h.pc,h.table,h.input,h.output,h.link,childSP .linuxRV a.b,h.sp,g.nested_aligned,
      target,live.1,live.2.1,live.2.2.1,live.2.2.2.1,⟨status,st,mp⟩,⟨mode,tr⟩,
      indexTableAlign g,indexInAlign g,indexOutAlign g,subvalid g.state (indexTable g),
      subvalid g.scratch (indexIn g),subvalid g.scratch (indexOut g),z.text.valid,
      (fun i hi => e.readable _ (.inl (offset_in g.state (indexTable g) hi))),
      (fun i hi => e.readable _ (.inr (.inr (.inr
        (submem (Geometry.scratchStack _ _) (offset_in g.scratch (indexIn g) hi)))))),
      (fun i hi => z.executable _ (offset_in z.text.valid (includes (Nat.le_refl 20)) hi)),
      (fun v hv ht => indexArena g v hv (submem (indexTable g) ht)),indexSeparate g,indexCode g z.text,
      aligned,(fun i hi => ⟨⟨i,hi,.inl ⟨rfl,.inl rfl⟩⟩,⟨i,hi,.inl ⟨rfl,.inr rfl⟩⟩,⟨i,hi,.inr ⟨rfl,rfl⟩⟩⟩),
      z.image s f,⟨.inl rfl,rfl⟩,z.read s f _ (.inl rfl),(e.reads s f _ _ table).2.2.1,words.1.symm,
      ⟨.inr rfl,rfl⟩,z.read s f _ (.inr rfl),(e.reads s f _ _ inp).2.2.1,words.2.symm,e.words s f _ out⟩
  have text : Quic.TPRead.Registered.readsImage (mappedRead a.physical s) a.b.entry (fetchImage .linuxRV) := by
    intro i hi
    have area : (a.b.code .linuxRV).Contains (a.b.entry + BitVec.ofNat 64 i) :=
      offset_in e.geometry.code (a := a.b.entry) (w := (fetchImage .linuxRV).length)
        (by simp [HeapAlloc.Registered.inside,Buffers.code]) hi
    have fixed := f.ram _ (e.protectedCode _ (.inl area))
    rw [← e.wrapper i hi]
    unfold mappedRead
    rw [fixed]
  have link := indexLink g e.incoming.1 e.located e.link text
    (exec := fun v n => ∀ i < n, a.executable (v + BitVec.ofNat 64 i))
    (fun _ _ hit _ hi => e.executable _ (offset_in g.code hit hi))
  refine ⟨c,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,(indexTarget e.located).symm,
    z.aligned,?_,resume_eq e .lookup,?_⟩
  · obtain ⟨lay,base,addr,apart⟩ := indexLayout g hx rfl rfl
    exact ⟨lay,by rw [base];exact h.arena,addr,apart⟩
  · change StreamAt.Registered.LinkedCall _ _ (mappedRead a.physical s) _
      (indexOutput .linuxRV a.b) (childSP .linuxRV a.b)
    rw [show childSP .linuxRV a.b = a.b.fp .linuxRV by simp [childSP,Profile.stack]]
    exact link

end Quic.AppFrames.RISCV64
