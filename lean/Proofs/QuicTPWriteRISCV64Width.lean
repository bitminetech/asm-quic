import Proofs.QuicTPWriteRISCV64Setup

noncomputable section
namespace Quic.TPWrite.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Baseline (Region)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load)
open Quic.TPWrite.Registered
open Quic.TPInt.RISCV64.RegisteredTarget (body width writer)
open EthLib.Networking.Quic (Varint)

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {key v : Varint}

open Quic.TPInt.RISCV64
open Quic.HeapAlloc.Registered (inside_offset)
open Quic.StreamFree.Registered (submem subvalid)

theorem Environment.destAlign (z : Environment a) (i : Fin 4) :
    (callTarget (a.b.child .integer) i).toNat % 2 = 0 := by
  have align := z.aligned
  unfold callTarget
  split <;> bv_omega

theorem Environment.resume (z : Environment a) (i : Fin 4) :
    Sail.BitVec.access (callResume (a.b.child .integer) i) 0 = 0#1 := by
  have even : ∀ i : Fin 4, (callOffset i + 4) % 2 = 0 := by decide +kernel
  unfold callResume callPC linkedAddress
  rw [BitVec.add_assoc,show (4 : Address) = BitVec.ofNat 64 4 from rfl,← BitVec.ofNat_add]
  exact z.even (even i)

theorem PlatformFrame.nested (f : PlatformFrame a s) (base : Address) (i : Fin 4) :
    PlatformFrame a (afterCall s base i) :=
  (((f.next _).next _).change .x1 _ (by simp [platformReg])).pc _

theorem PlatformFrame.nestedFetch (f : PlatformFrame a s) (e : Loaded l a) (z : Environment a)
    (i : Fin 4) : NestedCallFetch s (a.b.child .integer) i := by
  have ok : ∀ i : Fin 4, callOffset i < 368 ∧ callOffset i % 2 = 0 := by decide +kernel
  obtain ⟨_,_,_,_,zca,land⟩ := e.live s f
  exact ⟨z.even (ok i).2,halfword_aligned_of_toNat _ (z.destAlign i),zca,land,
    (e.live _ (f.next _)).2.2.2.2.1,z.fetch f (ok i).1 (ok i).2⟩

theorem Loaded.baseAlign (e : Loaded l a) :
    (frameBase a.b).toNat % 16 = 0 := by
  have := e.lower
  have := e.geometry.fp_aligned
  omega

def widthStart (a : Invocation) (s : RAMMachine) (key v : Varint) :=
  afterCall (preparing a s key v 6) (a.b.child .integer) 0

def widthContext (a : Invocation) (u : RAMMachine) (st : Address) (mode : SATPMode) :
    Vlen.RISCV64.EntryContext where
  mapping := mapping a u
  footprint := exceptSlot a 136 8
  scope := lengthScope a.b
  initial := u
  base := (widthCode a.b).base
  input := field .linuxRV a.b 8
  output := temp a.b 136
  physical := a.physical (temp a.b 136)
  target := callResume (a.b.child .integer) 0
  stack := frameBase a.b
  upper := 0
  status := st
  mode := mode

theorem Prepared.widthPlace (h : Prepared a k key v s) (e : Loaded l a) (z : Environment a) :
    ∃ st mode, WidthGrant (savedState a s 13) (a.b.child .integer) (setupData a.b key v)
      (widthContext a (widthStart a s key v) st mode) := by
  let u := widthStart a s key v
  have f : PlatformFrame a u := (h.preparingFrame e 6).nested _ _
  obtain ⟨misa,sv,me,usr,_⟩ := e.live _ f
  obtain ⟨st,mode,sr,mp,tm⟩ := e.translation _ f.regs
  obtain ⟨stable,wordRAM⟩ := z.lengthRAM _ f
  have input := e.localField (j := 8) (by decide) (by decide)
  have output := e.localSlot (j := 136) (by decide) (by decide)
  have text := z.separated (widthCode a.b) (by simp)
  have intact : arguments a u (field .linuxRV a.b 8) = BitVec.ofNat 64 v.val :=
    (arguments_mem (s := savedState a s 13) rfl).trans
      ((h.afterSaveRead e z (d := 8) (by decide) (by decide)).trans h.valueWord)
  refine ⟨st,mode,stable,wordRAM,?_,?_,z.destAlign 0,z.resume 0,e.baseAlign,
    input.aligned,output.aligned,input.valid e,output.valid e,text.1,z.lengthOutput,?_,?_,?_,
    misa,sv,me,usr,sr,mp,tm,(e.reads _ f _ _ input.read).2.2.1,input.access e f,
    e.words _ f _ output.write,z.lengthFetch _ f,rfl,rfl,rfl,rfl,rfl,rfl,intact⟩
  · exact fun i hi => ⟨⟨i,hi,.inl ⟨rfl,.inl rfl⟩⟩,⟨i,hi,.inl ⟨rfl,.inr rfl⟩⟩,⟨i,hi,.inr ⟨rfl,rfl⟩⟩⟩
  · exact ⟨List.Mem.head _,rfl⟩
  · have insideSlot : inside (childStack .linuxRV a.b) (temp a.b 136) 8 := by
      rw [temp,frameBase,← e.geometry.stackLayout.1]
      exact inside_offset (subvalid e.geometry.scratch e.geometry.stackLoan) (d := 136)
        (w := 8) (by change 136+8 ≤ 192; decide) (by decide)
    exact fun x hit put => e.geometry.loanAway (i := 8) (n := 8) (by decide) (by decide)
      (by decide) x (submem insideSlot put) hit
  · exact fun x hit put => text.2 x hit (submem output.insideStack put)
  · exact fun i hi hold => hold i hi rfl

end Quic.TPWrite.RISCV64
