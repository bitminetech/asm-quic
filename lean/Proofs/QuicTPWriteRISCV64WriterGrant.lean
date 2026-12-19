import Proofs.QuicTPWriteRISCV64Slots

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
open Quic.StreamFree.Registered (submem subvalid subinside)

def writerContext (a : Invocation) (i : Fin 3) (u : RAMMachine) (st : Address) (mode : SATPMode) :
    Vput.RISCV64.EntryContext where
  mapping := mapping a u
  footprint := exceptSlot a 160 16
  scope := encodeScope a.b
  initial := u
  base := (writerCode a.b).base
  input := temp a.b 144
  capacity := temp a.b 152
  output := temp a.b 160
  physical := a.physical (temp a.b 160)
  target := callResume (a.b.child .integer) (writerCallIndex i)
  stack := frameBase a.b
  upper := 1
  status := st
  mode := mode

variable {i : Fin 3} {x dst : Address}

theorem Environment.writerByte (z : Environment a) (e : Loaded l a)
    (f : PlatformFrame a s) (j : Nat) (hj : j < 8) :
    OrdinaryByteWrite s (Vput.wireAddress (temp a.b 160) j)
      (Vput.wireAddress (a.physical (temp a.b 160)) j) := by
  have loc := (e.inFrame (j := 160) (n := 16) (by decide) (by decide)).1
  have valid := subvalid e.geometry.scratch loc
  unfold Vput.wireAddress
  rw [← z.contiguous (8+j) (by omega)]
  exact e.byteStores s f _ ⟨by decide,Nat.mod_one _,.inr (.inr (subinside loc
    (inside_offset valid (d := 8+j) (w := 1) (by change 8+j+1 ≤ 16;omega) (by decide))))⟩

theorem StageStart.writerPlace (h : StageStart a i s x dst) (e : Loaded l a) (z : Environment a) :
    ∃ st mode, WriterGrant (bridging a s i x dst) (a.b.child .integer) i (operands a x dst)
      (writerContext a i (writerStart a s i x dst) st mode) := by
  let u := writerStart a s i x dst
  have f := h.writerFrame e
  obtain ⟨misa,sv,me,usr,_⟩ := e.live _ f
  obtain ⟨st,mode,sr,mp,tm⟩ := e.translation _ f.regs
  obtain ⟨stable,wordRAM⟩ := z.encodeRAM _ f
  have input := e.localSlot (j := 144) (by decide) (by decide)
  have capacity := e.localSlot (j := 152) (by decide) (by decide)
  have output := e.localSlot (j := 160) (by decide) (by decide)
  have slot := (e.inFrame (j := 160) (n := 16) (by decide) (by decide)).1
  obtain ⟨text,disjoint⟩ := z.separated (writerCode a.b) (by simp)
  have code : inside (writerCode a.b) (writerCode a.b).base 82 := by simp [inside,writerCode]
  have target : callTarget (a.b.child .integer) (writerCallIndex i) = (writerCode a.b).base := by
    have neq : writerCallIndex i ≠ 0 := by
      intro bad
      have val := congrArg Fin.val bad
      change i.val+1 = 0 at val
      omega
    rw [callTarget,if_neg neq]
    rfl
  have aligned := z.destAlign (writerCallIndex i)
  rw [target] at aligned
  obtain ⟨val,cap⟩ := h.project e z
  refine ⟨st,mode,stable,wordRAM,?_,?_,?_,aligned,z.resume _,e.baseAlign,
    input.aligned,capacity.aligned,output.aligned,input.valid e,capacity.valid e,
    subvalid e.geometry.scratch slot,subvalid text code,z.encodeOutput,
    e.tempApart (by decide) (by decide) (by decide),e.tempApart (by decide) (by decide) (by decide),
    ?_,?_,misa,sv,me,usr,sr,mp,tm,(e.reads _ f _ _ input.read).2.2.1,
    (e.reads _ f _ _ capacity.read).2.2.1,input.access e f,capacity.access e f,
    e.words _ f _ output.write,z.writerByte e f,z.encodeFetch _ f,
    rfl,target.symm,rfl,rfl,rfl,rfl,rfl,val,cap,e.valueCapacity,e.valueCursor,e.capacityCursor⟩
  · exact fun j hj => ⟨⟨j,hj,.inl ⟨rfl,.inl rfl⟩⟩,⟨j,hj,.inl ⟨rfl,.inr rfl⟩⟩,⟨j,hj,.inr ⟨rfl,rfl⟩⟩⟩
  · exact ⟨List.Mem.head _,rfl⟩
  · exact ⟨List.Mem.tail _ (List.Mem.head _),rfl⟩
  · exact fun v hit stored => disjoint v (submem code hit) (submem slot stored)
  · exact fun j hj hold => hold j hj rfl

end Quic.TPWrite.RISCV64
