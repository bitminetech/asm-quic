import Proofs.QuicOnStreamWriteRISCV64Header
import Proofs.QuicOnStreamWriteRISCV64Ready

noncomputable section
namespace Quic.OnStreamWrite.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

variable {m n : LinuxMapping}

theorem mapped_same (h : m.byteAt = n.byteAt) (v : Address) (w : Nat) :
    mappedBytes m v w = mappedBytes n v w := by
  induction w generalizing v with
  | zero => rfl
  | succ w ih =>
    cases w with
    | zero => simp only [mappedBytes,h]
    | succ i => rw [mappedBytes,mappedBytes,ih,h]

theorem read_same (h : m.byteAt = n.byteAt) {v : Address} {w : Nat} {acc}
    (o : OrdinaryRead m s v w acc) : OrdinaryRead n s v w acc := by
  obtain ⟨p,a,b⟩ := o.mapped
  exact ⟨p,a,by rw [← mapped_same h]; exact b⟩

theorem fetch_same (h : m.byteAt = n.byteAt) {v : Address} {x y : BitVec 16}
    (o : InitialFetchGranules m s v x y) : InitialFetchGranules n s v x y := by
  exact ⟨fun ha => ⟨read_same h (o.word ha).1,(mapped_same h _ _).symm.trans (o.word ha).2⟩,
    fun ha => ⟨read_same h (o.low ha).1,(mapped_same h _ _).symm.trans (o.low ha).2⟩,
    fun ha hb => ⟨read_same h (o.upper ha hb).1,
      (mapped_same h _ _).symm.trans (o.upper ha hb).2⟩⟩

theorem stable_same (h : m.byteAt = n.byteAt) {f scope}
    (o : StableOrdinaryRAM m f scope) : StableOrdinaryRAM n f scope :=
  ⟨fun s t v w k ctrl fr ok read =>
    read_same h (o.transport s t v w k ctrl fr ok (read_same h.symm read)),
    o.transformLoad,o.userMode,o.transportWrite⟩

open Quic.StreamFree.Registered (subinside)
open Quic.Lookup.RVBody (Guest Platform)

def guest (e : Loaded load a) (k : LookupReady a s) : Guest .stream :=
  ⟨lookupData e.link e.located e.incoming.1 e.geometry (k.held.view.transfer e.geometry e.input)
    (header a s),s,a.physical,lookupFootprint a⟩

theorem stable_frame (e : Loaded load a) (k : LookupReady a s)
    (h : Lookup.RVBody.stable (guest e k) t) : CallFrame a t := by
  have f := k.held.frame.1
  refine ⟨fun j hj => (f.regs j hj).trans (h.regs j ?_ ?_ ?_),
    fun i hi => (f.ram i hi).trans (h.ram i (.inl hi)),fun i hi => h.retains i (f.retains i hi)⟩
  · exact fun bad => hj (.inl (.inl bad))
  · exact fun eq => hj (.inr (by rw [eq]; decide))
  · exact fun eq => hj (.inr (by rw [eq]; decide))

theorem lookup_read (e : Loaded load a) {v : Address} {n : Nat}
    (ok : Lookup.RVBody.canRead (a.b.lookupBuffers .linuxRV) v n) : canRead a.b v n := by
  refine ⟨.inr ok.1,ok.2.1,?_⟩
  rcases ok.2.2 with ram|handle|stack
  · exact .inr (.inl ram)
  · exact .inl (subinside (e.geometry.handle e.input.room) handle)
  · exact .inr (.inr (Geometry.inStack (subinside e.geometry.lookupFrame stack)))

theorem lookup_write (e : Loaded load a) {v : Address}
    (ok : Lookup.RVBody.canWrite (a.b.lookupBuffers .linuxRV) v) :
    canWrite a.b v 8 ∧ inside (a.b.scratch .linuxRV) v 8 := by
  have inside : inside (a.b.scratch .linuxRV) v 8 :=
    ok.2.elim (subinside e.geometry.outputFit) (subinside e.geometry.lookupFrame)
  exact ⟨⟨.inr (.inr rfl),ok.1,.inr inside⟩,inside⟩

end Quic.OnStreamWrite.RISCV64
