import Proofs.QuicStreamTellNested
import Proofs.QuicStreamTellAccess
import Proofs.QuicStreamTellRISCV64StreamFrame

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

theorem handleSnapshot (t : RAMMachine) :
    snapshot (streamCall a i out s) (mapping a s) t = mapping a t := by
  unfold snapshot
  rfl

theorem handleSaved :
    (StreamHandle.RISCV64.stage (streamCall a i out s) 11).mem =
      (StreamHandle.RISCV64.savedMachine (streamCall a i out s)).mem := by
  unfold StreamHandle.RISCV64.savedMachine
  rfl

theorem handleStore (e : Loaded l a) (s : RAMMachine) {v : Address} (w : Address)
    (wr : canWrite a.b v 8) :
    bytes a (patchWord s (a.physical v) w) = written (bytes a s) v w :=
  store_bytes e (e.geometry.writeValid wr.2.2) wr w

theorem handleSlot (g : Geometry .linuxRV a.b) :
    canWrite a.b (handleStack a.b) 8 ∧ canRead a.b (handleStack a.b) 8 := by
  simpa using handleAccess g 0 (by decide) (by decide)

def stackImage (a : Invocation) (i : Fin 5) (m : Bytes) :=
  written (written (written m (handleStack a.b + 24)
    (continuation (a.calls (streamSite .linuxRV i)))) (handleStack a.b) (a.b.stream - a.b.arena))
    (handleStack a.b + 8) 352

theorem savedBytes (e : Loaded l a) (s : RAMMachine) (i : Fin 5) (out : Address) :
    bytes a (StreamHandle.RISCV64.savedMachine (streamCall a i out s)) =
      stackImage a i (bytes a s) := by
  let x := handleStack a.b
  let ret := continuation (a.calls (streamSite .linuxRV i))
  let off := a.b.stream - a.b.arena
  let u := patchWord s (a.physical (x+24)) ret
  let v := patchWord u (a.physical x) off
  have r1 : bytes a u = written (bytes a s) (x+24) ret :=
    handleStore e s ret (handleAccess e.geometry 24 (by decide) (by decide)).1
  have r2 : bytes a v = written (bytes a u) x off := handleStore e u off (handleSlot e.geometry).1
  have r3 : bytes a (patchWord v (a.physical (x+8)) 352) = written (bytes a v) (x+8) 352 :=
    handleStore e v 352 (handleAccess e.geometry 8 (by decide) (by decide)).1
  unfold StreamHandle.RISCV64.savedMachine
  refine r3.trans ?_
  rw [r2,r1]
  rfl

theorem savedBank (g : Geometry .linuxRV a.b) (i : Fin 5) {m t : Bytes} {slots : List (Nat × Address)}
    (bank : Installed .linuxRV a.b m t slots) :
    Installed .linuxRV a.b m (stackImage a i t) slots := by
  have f := g.handleWord (d := 24) (by decide)
  have z := g.handleWord (d := 0) (by decide)
  have h := g.handleWord (d := 8) (by decide)
  change inside (a.b.scratch .linuxRV) (handleStack a.b + 0) 8 ∧ _ at z
  simp at z
  unfold stackImage
  exact ((bank.below f.1 f.2 rfl).below z.1 z.2 rfl).below h.1 h.2 rfl

theorem savedWords (g : Geometry .linuxRV a.b) (i : Fin 5) (m : Bytes) :
    wordAt (stackImage a i m) (handleStack a.b+8) = 352 ∧
    wordAt (stackImage a i m) (handleStack a.b) = a.b.stream-a.b.arena ∧
    wordAt (stackImage a i m) (handleStack a.b+24) = continuation (a.calls (streamSite .linuxRV i)) := by
  have valid := subvalid g.scratch g.handleScratch
  have first : (handleStack a.b+8).toNat = (handleStack a.b).toNat+8 :=
    offset_nat valid (d := 8) (w := 8) (by change _ ≤ 32;decide) (by decide)
  have link : (handleStack a.b+24).toNat = (handleStack a.b).toNat+24 :=
    offset_nat valid (d := 24) (w := 8) (by change _ ≤ 32;decide) (by decide)
  unfold stackImage
  refine ⟨wordWritten _ _ _,?_,?_⟩
  · rw [wordPreserved _ _ _ _ (by omega),wordWritten]
  · rw [wordPreserved _ _ _ _ (by omega),wordPreserved _ _ _ _ (by omega),wordWritten]

theorem streamInput (g : Geometry .linuxRV a.b) (data : HandleData a.b (bytes a s) q)
    (i : Fin 5) (out : Address) :
    StreamHandle.RISCV64.outerInput (streamCall a i out s) (mapping a s) =
      ⟨StreamFree.word a.b.layout.table,352,StreamFree.word a.b.layout.stream,generation (bytes a s) a.b.stream⟩ := by
  have table : (a.b.arena+928).toNat+8 ≤ 2^64 := subvalid g.state (g.metadata (d := 928) (by decide))
  have fit : a.b.stream.toNat+4 ≤ 2^64 := subvalid g.state g.generationInside.2
  have off : a.b.stream - a.b.arena = StreamFree.word a.b.layout.stream := by
    rw [Buffers.stream,BitVec.add_comm,BitVec.add_sub_cancel]
  unfold StreamHandle.RISCV64.outerInput
  rw [handleSnapshot]
  dsimp only [StreamHandle.RISCV64.table,streamCall]
  rw [mappedWord table rfl,data.streamTable,off,generation,← mapped_readLE _ _ _ _ fit]
  simp

end Quic.StreamTell.RISCV64
