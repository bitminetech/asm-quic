import Proofs.QuicDerTimeARM64Size

namespace Quic.DerTime.ARM64

open Arm64
open Quic.Baseline Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

variable {n i : Nat}

structure Issued (a : Invocation os) (s : State) (n i : Nat) : Prop where
  cursor : Cursor a s n i
  frame : Framed a s
  bank : Bank a (bytes s.mem)
  parsed : Parsed os.profile a.b a.input n i (bytes s.mem)
  staged : Staged a s i (piece a.input n i)

def issueLog (b : Buffers) : List Event :=
  [⟨b.entry + 160, 4, []⟩,
   ⟨b.entry + 164, 4, []⟩,
   ⟨b.entry + 168, 4, []⟩,
   ⟨b.entry + 172, 4, []⟩]

theorem issue (e : Loaded load a) (sh : Shape a.input n) (hi : i < 6)
    (c : Sized a s n i) : ∃ t, Runs a (issueLog a.b) s t ∧ Issued a t n i := by
  have it := c.it
  have g := e.geometry
  have bound := sh.fits hi
  have small : (BitVec.ofNat 64 (piece a.input n i).length).toNat = (piece a.input n i).length := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have p0 := it.atPC
  let u1 := op9101a3e0 s
  have r0 := site40 e p0
  have p1 : At a u1 164 := by
    refine ⟨?_,p0.live,p0.frame⟩
    change s.pc + 4 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  let u2 := op910183e1 u1
  have r1 := site41 e p1
  have p2 : At a u2 168 := by
    refine ⟨?_,p1.live,p1.frame⟩
    change u1.pc + 4 = _
    rw [p1.pc,BitVec.add_assoc]
    rfl
  let u3 := opaa1503e2 u2
  have r2 := site42 e p2
  have p3 : At a u3 172 := by
    refine ⟨?_,p2.live,p2.frame⟩
    change u2.pc + 4 = _
    rw [p2.pc,BitVec.add_assoc]
    rfl
  let v := op97ffffc5 u3
  have link : a.b.entry = a.b.digitsEntry + 64 := by cases os <;> exact e.link.target.symm
  have r3 := site43 e p3
  have jump : v.pc = a.b.digitsEntry := by
    change u3.pc + (-236) = _
    rw [p3.pc]
    unfold buffers
    rw [link]
    bv_omega
  have ret : u3.pc + 4 = a.b.resume os.profile := by
    rw [p3.pc,BitVec.add_assoc]
    cases os <;> rfl
  refine ⟨v,r0.append (r1.append (r2.append r3)),?_,p3.frame,it.bank,it.parsed,
    jump,?_,ret,p3.live,?_,?_,it.cursor.ptr,?_,?_,p3.frame.text e,?_,?_⟩
  · have h := it.cursor
    exact ⟨h.pos,h.width,h.ptr,h.stop,h.tag,h.out,h.vector,h.thread,h.fpsr,h.reserved⟩
  · change s.sp = _
    rw [it.stack,frame_eq _ os]
    cases os <;> simp [Buffers.childSP,Quic.DerDigits.ARM64.OS.profile,Profile.stack]
  · change s.sp + 104 = _
    rw [it.stack,stageBase,BitVec.add_assoc]
    rfl
  · change s.sp + 96 = _
    rw [it.stack,stageBase]
  · change (s.mem.read64 _).toNat = _
    rw [read_word _ _ g.countCell.fit,c.extent,small]
  · exact c.copied.slice g bound _ (byteAt s.mem)
  · exact fun v n hv => p3.frame.read e v n (.inr (.inr hv))
  · exact fun v n hv => p3.frame.write e v n (.inr hv)

end Quic.DerTime.ARM64
