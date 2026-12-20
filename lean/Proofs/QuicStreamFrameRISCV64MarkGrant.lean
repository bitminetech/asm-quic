import Expected.QuicStreamFrameRISCV64MarkCall
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64MarkLive

noncomputable section
namespace Quic.StreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFrame.Registered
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

variable {fit : representable a.b.q}

theorem AtMark.granted (h : AtMark a fit s) (e : Loaded l a) (z : MarkImage a) :
    ∃ c : Elicit.RISCV64.Context, c.p.entry = s ∧ c.mapping = mapping a s ∧
      c.p.physical = a.physical (a.b.packet+40) ∧ c.p.flags = a.b.packet+40 ∧
      c.stack = childSP .linuxRV a.b ∧
      Elicit.RISCV64.LoadedEntry (a.calls (markSite .linuxRV)) ⟨c,s⟩ := by
  have g := e.geometry
  have f := h.frame.platform
  have live := e.live s f
  obtain ⟨status,mode,st,mp,tr⟩ := e.translation s f.regs
  have ok : canWrite a.b (a.b.packet+40) 8 := ⟨by decide,g.flagAlign,.inl g.flagRange⟩
  have rd : canRead a.b (a.b.packet+40) 8 :=
    ⟨by decide,g.flagAlign,.inr (.inr (.inr (.inl g.flagRange)))⟩
  have load := e.reads s f _ _ rd
  have staged := e.reads _ (h.frame.next (a.b.child .mark+4)).platform _ _ rd
  let arg : Elicit.RISCV64.CallState := ⟨s,a.b.child .mark,a.b.packet+40,
    mappedBytes (mapping a s) (a.b.packet+40) 8,a.physical (a.b.packet+40),resume a.b .elicit⟩
  have target : Sail.BitVec.access arg.target 0 = 0#1 := by
    change Sail.BitVec.access (address a.b.entry 364) 0 = 0#1
    rw [e.located.entry]
    exact address_aligned e 364 (by decide)
  have aligned (i : Nat) (hi : i ∈ Elicit.RISCV64.offsets) :
      Sail.BitVec.access (arg.pc + BitVec.ofNat 64 i) 0 = 0#1 := by
    apply halfword_aligned_of_toNat
    have al := z.aligned
    have even := (by decide : ∀ j ∈ Elicit.RISCV64.offsets, j % 2 = 0) i hi
    change (a.b.child .mark + BitVec.ofNat 64 i).toNat % 2 = 0
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat];omega
  let c : Elicit.RISCV64.Context :=
    ⟨arg,mapping a s,a.footprint,markFetch a.b,z.stable s f,z.words s f,addApart e ok,h.pc,h.flags,
      h.link,childSP .linuxRV a.b,h.sp,g.nested_aligned,target,live.1,live.2.1,live.2.2.1,
      live.2.2.2.1,⟨status,st,mp⟩,⟨mode,tr⟩,g.flagAlign,subvalid g.record g.flagRange,z.flags,
      z.text.valid,(fun i hi => e.readable _ (.inr (.inr (.inr (.inl (offset_in g.record g.flagRange hi)))))),
      (fun i hi => z.executable _ (offset_in z.text.valid (includes (Nat.le_refl 16)) hi)),
      addrDistinct (subvalid g.record g.flagRange) z.text.valid (g.flagCode z.text),aligned,
      (fun i hi => ⟨⟨i,hi,.inl ⟨rfl,.inl rfl⟩⟩,⟨i,hi,.inl ⟨rfl,.inr rfl⟩⟩,⟨i,hi,.inr ⟨rfl,rfl⟩⟩⟩),
      z.image s f,⟨_,staged.1,staged.2.1⟩,⟨_,load.1,load.2.1⟩,load.1,load.2.2.1,rfl,e.words s f _ ok⟩
  have span := markSpan g e.bound
  exact ⟨c,rfl,rfl,rfl,rfl,rfl,rfl,(markTarget e.located).symm,z.aligned,resume_eq e .elicit,
    4,markLinked e.bound,subvalid g.code span,(fun i hi => e.executable _ (offset_in g.code span hi)),
    g.flagSpan e.bound⟩

end Quic.StreamFrame.RISCV64
