import Proofs.QuicOnOpenStreamRISCV64Scope

noncomputable section
namespace Quic.OnOpenStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.Slot.Registered (Obs)

theorem LookupExit.control (e : Loaded load a) (k : LookupReady a s) (h : LookupExit a s t) :
    Control a (original a) t := by
  have view := h.unchanged.view e.geometry k.held.view
  have spill := spill_after e k h.unchanged
  refine ⟨h.frame,view,spill,?_,?_,?_,?_⟩
  · change t.regs.get? .x2 = some (frameBase a.b)
    rw [h.regs _ (by simp [Lookup.RVBody.scratch])]
    exact k.held.sp
  · change t.regs.get? .x18 = some (a.b.state)
    rw [h.regs _ (by simp [Lookup.RVBody.scratch])]
    exact k.held.state
  · change t.regs.get? .x19 = some (a.b.actions)
    rw [h.regs _ (by simp [Lookup.RVBody.scratch])]
    exact k.held.actions
  · change t.regs.get? .x21 = some (a.b.event)
    rw [h.regs _ (by simp [Lookup.RVBody.scratch])]
    exact k.held.event

def LookupLog (a : Invocation) (es : List Obs) := ∃ s t, lookupWitness a s t es

theorem lookup_length {es} (h : LookupLog a es) : es.length ≤ 36 := by
  obtain ⟨s,t,d,_,_,_,_,_,_,w⟩ := h
  refine Nat.le_trans w.bound ?_
  change Lookup.limit .linuxRV .connection ≤ 36
  decide +kernel

theorem lookup_trace {a' : Invocation} {es fs} (l : LookupLog a es) (r : LookupLog a' fs)
    (eq : a.b = a'.b) (pub : Public a.x a'.x) : es = fs := by
  obtain ⟨_,_,d,_,db,_,_,da,_,w⟩ := l
  obtain ⟨_,_,f,_,fb,_,_,fa,_,z⟩ := r
  obtain ⟨xs,one,t1⟩ := w.trace
  obtain ⟨ys,two,t2⟩ := z.trace
  have same : d.g.d.b = f.g.d.b := by rw [db,fb,eq]
  have agree := lookup_public same da fa pub
  have e := Lookup.nestedTrace (Quic.Lookup.RVBody.model .connection).child (Slot.RISCV64.equal) agree one two
  rw [t1,t2,e]
  exact congrArg (fun b => (Quic.Lookup.RVBody.model .connection).trace b ys) same

def lookupLog (b : Buffers) (es : List Obs) :=
  (entryLog b).map Observation.step ++ [.conn es]

theorem execute_lookup (e : Loaded load a) :
    ∃ t es, Route engine .linuxRV a.b (children a) (lookupLog a.b es) a.initial t ∧
      LookupLog a es ∧ Control a (original a) t ∧
      t.regs.get? .PC = some (address (buffers a).entry 40) ∧
      wordAt (bytes a t) (a.b.request .linuxRV) = a.x.offset := by
  obtain ⟨s,path,k⟩ := to_lookup e
  obtain ⟨t,es,w⟩ := Lookup.RVBody.total .connection (connection e k)
  have witness : lookupWitness a s t es :=
    ⟨connection e k,rfl,rfl,rfl,rfl,lookup_header e k.held.view,rfl,w⟩
  have h := lookup_exit e k w
  have ran := lookup_route k.pc witness
  exact ⟨t,es,.append (.block path (entry_scope e)) ran,⟨s,t,witness⟩,
    h.control e k,h.pc,h.offset⟩

end Quic.OnOpenStream.RISCV64
