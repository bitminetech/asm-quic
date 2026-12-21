import Proofs.QuicStreamTellRISCV64StreamSetup
import Proofs.QuicStreamTellRISCV64StreamSaved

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

open Quic.StreamHandle.RISCV64 (nestedState)

structure InnerReady (a : Invocation) (inner : Load .linuxRV) (p : Handle.RISCV64.CallState) : Prop where
  frame : PlatformFrame a p.entry
  dest : inside a.b.list p.output 8
  align : p.output.toNat % 8 = 0
  physical : p.physical = a.physical p.output
  pc : p.pc = inner.actualEntry
  target : p.target = a.b.child .streamHandle + BitVec.ofNat 64 (4 * 11)
  table : p.tablePtr = a.b.arena + 928
  stride : p.stridePtr = handleStack a.b + 8
  slot : p.slotPtr = handleStack a.b
  gen : p.generationPtr = a.b.stream
  tableVal : p.table = mappedBytes (mapping a p.entry) p.tablePtr 8
  strideVal : p.stride = mappedBytes (mapping a p.entry) p.stridePtr 8
  slotVal : p.slot = mappedBytes (mapping a p.entry) p.slotPtr 8
  genVal : p.generation = mappedBytes (mapping a p.entry) p.generationPtr 4

theorem AtStream.innerReady (k : AtStream a i s out) (e : Loaded l a) (z : StreamImage a inner)
    (data : HandleData a.b (bytes a s) q) :
    InnerReady a inner (nestedState (streamCall a i out s) (mapping a s)) := by
  have g := e.geometry
  let t := StreamHandle.RISCV64.stage (streamCall a i out s) 11
  have mem : bytes a t = stackImage a i (bytes a s) :=
    (bytes_mem_congr handleSaved).trans (savedBytes e s i out)
  have bank := savedBank g i (Installed.start .linuxRV a.b (bytes a s))
  have keep : HandleData a.b (bytes a t) q := by rw [mem];exact data.preserve g (bank.state g)
  have table : (a.b.arena+928).toNat+8 ≤ 2^64 := subvalid g.state (g.metadata (d := 928) (by decide))
  have first : (handleStack a.b+8).toNat+8 ≤ 2^64 := g.writeValid (handleAccess g 8 (by decide) (by decide)).1.2.2
  have second : (handleStack a.b).toNat+8 ≤ 2^64 := g.writeValid (handleSlot g).1.2.2
  have fit : a.b.stream.toNat+4 ≤ 2^64 := subvalid g.state g.generationInside.2
  have gen : generation (bytes a s) a.b.stream = generation (bytes a t) a.b.stream := by
    unfold generation
    have bound : a.b.layout.stream+4 ≤ a.b.extent := by have := g.slot;omega
    rw [mem]
    exact congrArg (BitVec.ofNat 32) (((Installed.start .linuxRV a.b (bytes a s)).generation g bound).trans
      (bank.generation g bound).symm)
  have off : a.b.arena + (a.b.stream-a.b.arena) = a.b.stream := by
    rw [BitVec.add_comm,BitVec.sub_add_cancel]
  have entry := (z.link.relocate e.located e.link i).2.1
  obtain ⟨stride,slot,_⟩ := savedWords g i (bytes a s)
  refine ⟨k.stageFrame e 11,k.dst,k.aligned,rfl,entry.symm,rfl,rfl,rfl,rfl,off,?_,?_,?_,?_⟩
  · change (StreamHandle.RISCV64.outerInput (streamCall a i out s) (mapping a s)).table =
      mappedBytes (mapping a t) (a.b.arena+928) 8
    rw [streamInput g data,mappedWord table rfl,keep.streamTable]
  · change 352 = mappedBytes (mapping a t) (handleStack a.b+8) 8
    rw [mappedWord first mem,stride]
  · change a.b.stream-a.b.arena = mappedBytes (mapping a t) (handleStack a.b) 8
    rw [mappedWord second mem,slot]
  · change (StreamHandle.RISCV64.outerInput (streamCall a i out s) (mapping a s)).generation =
      mappedBytes (mapping a t) (a.b.arena+(a.b.stream-a.b.arena)) 4
    rw [off,streamInput g data]
    change generation (bytes a s) a.b.stream = _
    rw [gen,generation,← mapped_readLE _ _ _ _ fit]
    simp

end Quic.StreamTell.RISCV64
