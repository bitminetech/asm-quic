import Proofs.QuicStreamNewARM64Owner

namespace Quic.StreamNew.ARM64

open Arm64
open Quic.Baseline Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

set_option maxHeartbeats 360000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

theorem tagBound (a : Invocation os) : (StreamNew.decode (request a)).tag < 2^64 := by
  simp only [StreamNew.decode]
  exact eight_bound _ 16

theorem idBound (a : Invocation os) : (StreamNew.decode (request a)).id < 2^64 := by
  simp only [StreamNew.decode]
  exact eight_bound _ 8

variable {i n off : Nat}
open Quic.HeapAlloc (noBlock)

def identityLog (p : Buffers) (l : Layout) (i : Nat) : List Event :=
  [⟨p.entry + 132, 4, [(.read, p.offset + 8, 16)]⟩,
   ⟨p.entry + 136, 4, [(.write, ptr p (l.base.slot i) + 32, 16)]⟩]

theorem identity_field (e : Loaded load a) (k : Building a i 2 s 132)
    (req : reg s 21 = (buffers a).offset) :
    ∃ t, Runs a (identityLog (buffers a) a.input.layout i) s t ∧
      Building a i 4 t 140 ∧ reg t 20 = BitVec.ofNat 64 ((StreamNew.decode (request a)).id) := by
  let c := k.control
  have room := Resources.room (p := buffers a) a.input
  have fit := room.slot i k.ok
  have p33 := c.atPC (off := 132) k.pc
  have next : reg s 21 + 8 + 8 = (buffers a).offset + 16 := by
    rw [req,BitVec.add_assoc]; rfl
  have ident : s.mem.read64 (reg s 21+8) = BitVec.ofNat 64 (StreamNew.decode (request a)).id := by
    rw [req]
    simp only [StreamNew.decode]
    exact request_word e c.frame (d := 8) (by decide)
  have tag : s.mem.read64 (reg s 21+8+8) = BitVec.ofNat 64 (StreamNew.decode (request a)).tag := by
    rw [next]
    simp only [StreamNew.decode]
    exact request_word e c.frame (d := 16) (by decide)
  let u34 := opa940aab4 s
  have r33 := site33 e p33
    (by rw [req]; exact c.frame.read e _ _ (.inr (.inl (e.geometry.requestInside (d := 8) (by decide)))))
    (by rw [next]; exact c.frame.read e _ _ (.inr (.inl (e.geometry.requestInside (d := 16) (by decide)))))
  have p34 : At a u34 136 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p33.pc,BitVec.add_assoc]
    rfl
  have dst : reg u34 22 = ptr (buffers a) (a.input.layout.base.slot i) := k.slot
  have fit1 : a.input.layout.base.slot i + 32 + 8 ≤ (buffers a).extent := by omega
  have fit2 : a.input.layout.base.slot i + 40 + 8 ≤ (buffers a).extent := by omega
  have pos1 : reg u34 22 + 32 = ptr (buffers a) (a.input.layout.base.slot i + 32) := by
    rw [dst]; exact ptr_add _ _ 32
  have pos2 : reg u34 22 + 32 + 8 = ptr (buffers a) (a.input.layout.base.slot i + 40) := by
    rw [dst,BitVec.add_assoc]; exact ptr_add _ _ 40
  have grant1 : inside (buffers a).stateRegion (reg u34 22+32) 8 :=
    pos1.symm ▸ e.geometry.state fit1 (by decide)
  have grant2 : inside (buffers a).stateRegion (reg u34 22+32+8) 8 :=
    pos2.symm ▸ e.geometry.state fit2 (by decide)
  let mid := {s with mem := s.mem.write64 (reg u34 22+32) (reg u34 20)}
  let u35 := opa9022ad4 u34
  have r34 := site34 e p34 (c.frame.write e _ _ (.inl grant1)) (c.frame.write e _ _ (.inl grant2))
  obtain ⟨f1,m1⟩ := store_at e c.frame (t := mid) (w := reg u34 20) (.inl grant1) rfl
  obtain ⟨f2,m2⟩ := store_at e f1 (t := u35) (w := reg u34 10) (.inl grant2) rfl
  have x : reg u34 20 = BitVec.ofNat 64 (StreamNew.decode (request a)).id := ident
  have y : reg u34 10 = BitVec.ofNat 64 (StreamNew.decode (request a)).tag := tag
  rw [pos1,x] at m1
  rw [pos2,y] at m2
  obtain ⟨v1,h1⟩ := c.stored e (t := mid) fit1 (idBound a) m1
  have c1 : Control a (partialState false a.input.layout (original a) (request a) i 3) mid :=
    ⟨f1,v1,h1,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state⟩
  obtain ⟨v2,h2⟩ := c1.stored e (t := u35) fit2 (tagBound a) m2
  have p35 : At a u35 140 := by
    refine ⟨?_,c.live,f2⟩
    change u34.pc + 4 = _
    rw [p34.pc,BitVec.add_assoc]
    rfl
  have path := r33.append r34
  simp only [observe,req,dst,List.cons_append,List.nil_append] at path
  exact ⟨u35,path,⟨k.ok,⟨f2,v2,h2,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state⟩,
    p35.pc,k.conn,k.slot⟩,x⟩

end Quic.StreamNew.ARM64
