import Proofs.QuicFrameStreamARM64Count

namespace Quic.FrameStream.ARM64

open Arm64
open Quic.Baseline Quic.FrameStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


structure Split (a : Invocation os) (h : Header) (s : State) : Prop where
  base : Epilogue a (original a) s
  words : Records os.profile a.b (bytes s.mem) (countWords a.input.q h)
  answer : decoded a.input = some h
  state : reg s 19 = a.b.state
  packet : reg s 20 = a.b.packet
  output : reg s 21 = a.b.output
  cursor : reg s 9 = BitVec.ofNat 64 h.cursor
  skip : reg s 8 = BitVec.ofNat 64 h.skip
  fin : reg s 10 = BitVec.ofNat 64 h.size.fin
  next : reg s 23 = BitVec.ofNat 64 h.next

def splitLog (p : Buffers) : List Event :=
  [⟨p.entry + 188, 4, []⟩,
   ⟨p.entry + 192, 4, []⟩,
   ⟨p.entry + 196, 4, []⟩]

theorem splitFields (e : Loaded load a) {h : Header} (d : Counted a h s) (p47 : At a s 188) :
    ∃ t, Runs a (splitLog (buffers a)) s t ∧ Split a h t ∧ At a t 200 := by
  have c := d.base
  have plus : BitVec.ofNat 64 h.cursor + BitVec.ofNat 64 h.count = BitVec.ofNat 64 h.next :=
    (BitVec.ofNat_add _ _).symm
  let u48 := op8b0b0137 s
  have r47 := site47 e p47
  have p48 : At a u48 192 := by
    refine ⟨?_,p47.live,p47.frame⟩
    change s.pc + 4 = _
    rw [p47.pc,BitVec.add_assoc]
    rfl
  let u49 := op92400928 u48
  have r48 := site48 e p48
  have p49 : At a u49 196 := by
    refine ⟨?_,p48.live,p48.frame⟩
    change u48.pc + 4 = _
    rw [p48.pc,BitVec.add_assoc]
    rfl
  let u50 := op924002ca u49
  have r49 := site49 e p49
  have p50 : At a u50 200 := by
    refine ⟨?_,p49.live,p49.frame⟩
    change u49.pc + 4 = _
    rw [p49.pc,BitVec.add_assoc]
    rfl
  have run := r47.append (r48.append (r49))
  refine ⟨u50,run,⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,d.words,d.answer,d.state,d.packet,
    d.output,d.cursor,?_,?_,?_⟩,p50⟩
  · change reg s 9 &&& 7#64 = _
    rw [d.cursor,skipMask e.geometry d.answer]
  · change reg s 22 &&& 1#64 = _
    rw [d.kind,finMask e.geometry d.answer]
  · change reg s 9 + reg s 11 = _
    rw [d.cursor,d.length,plus]

end Quic.FrameStream.ARM64
