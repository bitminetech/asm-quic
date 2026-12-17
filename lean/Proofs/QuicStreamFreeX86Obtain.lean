import Proofs.QuicStreamFreeX86Table
import Proofs.QuicStreamFreeX86StreamAtRun
import Proofs.QuicStreamFreeX86StreamIndexRun
import Proofs.QuicStreamFreeX86Fetch
import Proofs.QuicStreamFreeX86Bound
import Proofs.QuicStreamAdvanceX86Memory
import Proofs.QuicStreamFreeFence

namespace Quic.StreamFree.X86_64

open X86
open Quic.Baseline Quic.StreamFree.Registered
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

variable {m : Bytes} {i j : Nat} {v : Address}

theorem get_index (e : Loaded load a) (c : Control a m s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 140) (d : Directory a.input.layout m a.input.heap.start) :
    ∃ t, Runs a (reverseLog (buffers a) ++ indexLog (buffers a)) s t ∧
      Control a m t ∧ t.rip = (buffers a).entry + BitVec.ofNat 64 173 ∧
      t.mem.readSize .q (outputCell (buffers a)) = BitVec.ofNat 64 a.input.layout.index := by
  obtain ⟨u,r0,staged⟩ := stage_index e c pc
  obtain ⟨y,r1,call,_⟩ := index_setup e staged
  obtain ⟨t,r2,ok⟩ := index_run e (call.ready e d)
  obtain ⟨ctl,ret,value,_⟩ := call.back e ok
  rw [index_site e,BitVec.add_assoc] at ret
  have path := r0.append r1
  rw [List.take_append_drop] at path
  exact ⟨t,path.append r2,ctl,ret,value⟩

theorem get_slot (e : Loaded load a) (c : Control a m s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 205) (d : Directory a.input.layout m a.input.heap.start)
    (valid : i < a.input.layout.streams) (x : Candidate s i) (wanted : Wanted a s) :
    ∃ t, Runs a (seekLog (buffers a) ++ slotLog (buffers a)) s t ∧
      Control a m t ∧ t.rip = (buffers a).entry + BitVec.ofNat 64 241 ∧
      t.mem.readSize .q (outputCell (buffers a)) = BitVec.ofNat 64 (a.input.layout.slot i) ∧ Wanted a t := by
  obtain ⟨u,r0,ctl,atSlot,arg,w⟩ := valid_seek e c pc valid x wanted
  obtain ⟨y,r1,staged,w1⟩ := stage_slot e ctl atSlot arg w
  obtain ⟨z,r2,call,w2⟩ := slot_setup e staged
  obtain ⟨t,r3,ok⟩ := slot_run e valid (call.ready e d)
  obtain ⟨ctl',ret,value,w3⟩ := call.back e ok
  rw [slot_site e,BitVec.add_assoc] at ret
  exact ⟨t,((r0.append r1).append r2).append r3,ctl',ret,value,w3 (w2 w1)⟩

theorem index_eq (e : Loaded load a) (small : j < 2^64) :
    BitVec.ofNat 64 j = BitVec.ofNat 64 a.input.layout.index ↔ j = a.input.layout.index := by
  have bound := ((a.input.arena e.geometry).index_word a.input.selected).1
  constructor
  · intro eq
    unfold Quic.StreamFree.word at bound
    rw [← bound,← eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  · exact fun h => congrArg _ h

end Quic.StreamFree.X86_64
