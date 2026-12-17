import Proofs.QuicOnOpenStreamX86System
import Proofs.QuicOnOpenStreamPreserved

namespace Quic.OnOpenStream.X86_64

open X86
open Quic.Baseline Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.HeapAlloc.Registered (offset_nat offset_in)

theorem saved_position (e : Loaded load a) (j : Nat) (hj : j < (saved a).length) :
    (saveBase a.b + BitVec.ofNat 64 (8*j)).toNat =
      (a.b.fp os.profile).toNat + (72+8*j) := by
  change (saveBase (buffers a) + BitVec.ofNat 64 (8*j)).toNat = _
  rw [save_position a]
  change j < 2 at hj
  apply offset_nat e.geometry.frameValid (w := 8) _ (by decide)
  change _ ≤ Registered.frame os.profile
  have sz : Registered.frame os.profile = 88 := by cases os <;> rfl
  omega

theorem spill_after (e : Loaded load a) (k : LookupReady a s)
    (u : Unchanged os.profile a.b (bytes s.mem) (bytes t.mem)) :
    Spill (saveBase a.b) (saved a) (bytes t.mem) := by
  intro j hj
  have pos := saved_position e j hj
  have cell := save_cell e j hj
  have req := e.geometry.request.2.1
  have q : requestAt os.profile = 8 := by cases os <;> rfl
  have limit : j < 2 := hj
  exact (u.word e.geometry cell.fit (by unfold buffers; omega)
    (by unfold buffers; omega)).trans (k.held.spill j hj)


theorem event_after (e : Loaded load a) (k : LookupReady a s)
    (u : Unchanged os.profile a.b (bytes s.mem) (bytes t.mem)) :
    wordAt (bytes t.mem) (frameBase a.b) = a.b.event := by
  have h : (frameBase a.b).toNat + 8 ≤ 2^64 := by
    rw [frame_eq _ os]
    have valid : (a.b.fp os.profile).toNat + Registered.frame os.profile ≤ 2^64 :=
      e.geometry.frameValid
    have sz : Registered.frame os.profile = 88 := by cases os <;> rfl
    omega
  have req := e.geometry.request.2.1
  have q : requestAt os.profile = 8 := by cases os <;> rfl
  exact (u.word e.geometry h (by rw [frame_eq _ os];omega) (by rw [frame_eq _ os];omega)).trans k.held.event

structure LookupExit (a : Invocation os) (s t : Cpu) : Prop where
  frame : Framed a t
  unchanged : Unchanged os.profile a.b (bytes s.mem) (bytes t.mem)
  offset : wordAt (bytes t.mem) (a.b.request os.profile) = a.x.offset
  pc : t.rip = (buffers a).entry + BitVec.ofNat 64 33
  live : t.ms = none
  sp : t.regs.rsp = s.regs.rsp + 8
  ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient s
  regs : ∀ i, Quic.HeapAlloc.X86_64.preserved i → t.regs.get i = s.regs.get i

theorem lookup_exit (e : Loaded load a) (k : LookupReady a s) {es} (d : Quic.Lookup.X86_64.Call (lookupOS os) .connection)
    (ds : d.s = s) (db : d.d.b = a.b.connBuffers os.profile)
    (dv : Slot.Registered.Agrees (lookupValues a.x) d.d.v)
    (w : Lookup.Witness (Quic.Lookup.X86_64.model (lookupOS os) .connection) d t es) :
    LookupExit a s t := by
  have abi : Quic.Lookup.X86_64.ABI d t := w.abi
  have frame : Quic.Lookup.X86_64.Frame d t := w.frame
  have result : ∀ i < 8, t.mem.read (Lookup.atByte d.d.b.output i) =
      ((d.d.v.answer >>> (8*i)).setWidth 8) := fun i hi => Option.some.inj (w.result.2 i hi)
  have prof : (lookupOS os).profile = os.profile := by cases os <;> rfl
  unfold Quic.Lookup.X86_64.ABI at abi
  unfold Quic.Lookup.X86_64.Frame at frame
  rw [ds,db] at abi
  rw [ds,db,prof] at frame
  rw [db,← dv.answer] at result
  have same (v : Address) (hv : ¬ changed os.profile a.b v) :
      t.mem.read v = s.mem.read v :=
    frame v (fun bad => hv (.inl bad)) (fun bad => hv (.inr bad))
  have untouched : Unchanged os.profile a.b (bytes s.mem) (bytes t.mem) := by
    intro v hv
    exact (Quic.StreamAdvance.X86_64.bytes_address _ v).trans
      ((congrArg UInt8.ofBitVec (same v hv)).trans (Quic.StreamAdvance.X86_64.bytes_address _ v).symm)
  have word : wordAt (bytes t.mem) (a.b.request os.profile) = a.x.offset := by
    apply wordBytes (subvalid e.geometry.scratch e.geometry.outputFit)
    exact fun i hi => (Quic.StreamAdvance.X86_64.bytes_address _ _).trans
      (congrArg UInt8.ofBitVec (result i hi))
  have outside (v : Address) (hv : ¬ Writable os.profile a.b v) :
      t.mem.read v = s.mem.read v :=
    same v (fun h => hv (.inr (.inr (e.geometry.changed_scratch h))))
  have pc := abi.2.1

  exact ⟨k.held.frame.extend outside,untouched,word,
    by cases os <;> exact pc,abi.1,abi.2.2.1,abi.2.2.2.1,abi.2.2.2.2⟩

end Quic.OnOpenStream.X86_64
