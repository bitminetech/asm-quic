import Proofs.QuicTPReadARM64ClearStart
import Proofs.QuicTPReadEraseCID

namespace Quic.TPRead.ARM64
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.Vget (relativeAddress)
open Arm64
variable {t : Arm64.State}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

variable {k : Identity}



variable {yes : Bool}

def zeroCIDLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1052,4,[(.write,cell p b 96,16)]⟩,
   ⟨b.entry+1056,4,[(.write,cell p b 112,16)]⟩]

theorem zeroCIDScope (e : Loaded l a) : Scoped os.profile a.b (zeroCIDLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1052)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 96,16))
      (show writes os.profile a.b (cell os.profile a.b 96) 16 from
        .inr (g.frameWord (off := 96) (by cases os <;> decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 1056)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 112,16))
      (show writes os.profile a.b (cell os.profile a.b 112) 16 from
        .inr (g.frameWord (off := 112) (by cases os <;> decide) (by decide))))) ?_
  exact .empty

theorem zeroCID (e : Loaded l a) (c : Children Arm64.State)
    (b0 : CIDBack a s 1052 cur last wire q yes) :
    ∃ t, Route engine os.profile a.b c ((zeroCIDLog os.profile a.b).map Observation.step) s t ∧
      CIDBack a t 1060 cur last wire q yes ∧
      cleared os.profile a.b (bytes t.mem) 4 := by
  have g := e.geometry
  have z0 := cleared.start os.profile a.b (bytes s.mem)
  have h0 := b0.loop
  have p0 : s.pc = a.b.entry + 1052 := h0.pc
  have addr0 : s.sp + 96 = cell os.profile a.b 96 := by rw [h0.sp];rfl
  have addrHi0 : s.sp + 96 + 8 = cell os.profile a.b 104 := by
    rw [addr0,cell,cell,BitVec.add_assoc];rfl
  have al0 : s.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by rw [h0.sp];exact g.fp_aligned)
  have lo0 : s.mem.canWrite (s.sp+96) 8 = true := by
    rw [addr0];exact Framed.write e h0.frame _ _ (.inr (g.frameWord (off := 96) (by cases os <;> decide) (by decide)))
  have hi0 : s.mem.canWrite (s.sp+96+8) 8 = true := by
    rw [addrHi0];exact Framed.write e h0.frame _ _ (.inr (g.frameWord (off := 104) (by cases os <;> decide) (by decide)))
  have r0 := clearOpStep2 (s := s) e h0.frame h0.live p0 al0 lo0 hi0
  let u1 := clearOp2 s
  have next0 : u1.pc = a.b.entry + BitVec.ofNat 64 1056 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  let mid0 := {s with mem := s.mem.write64 (s.sp+96) 0}
  obtain ⟨midBack0,zm0⟩ := b0.clearWord (t := mid0) (d := 96) (next := 1052)
    e z0 (by decide) (by cases os <;> rfl) p0 rfl (by rw [← addr0])
  obtain ⟨b1,z1⟩ := midBack0.clearWord (t := u1) (d := 104) (next := 1056)
    e zm0 (by decide) (by cases os <;> rfl) next0 rfl (by rw [← addrHi0];rfl)
  have h1 := b1.loop
  have p1 : u1.pc = a.b.entry + 1056 := h1.pc
  have addr1 : u1.sp + 112 = cell os.profile a.b 112 := by rw [h1.sp];rfl
  have addrHi1 : u1.sp + 112 + 8 = cell os.profile a.b 120 := by
    rw [addr1,cell,cell,BitVec.add_assoc];rfl
  have al1 : u1.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by rw [h1.sp];exact g.fp_aligned)
  have lo1 : u1.mem.canWrite (u1.sp+112) 8 = true := by
    rw [addr1];exact Framed.write e h1.frame _ _ (.inr (g.frameWord (off := 112) (by cases os <;> decide) (by decide)))
  have hi1 : u1.mem.canWrite (u1.sp+112+8) 8 = true := by
    rw [addrHi1];exact Framed.write e h1.frame _ _ (.inr (g.frameWord (off := 120) (by cases os <;> decide) (by decide)))
  have r1 := clearOpStep3 (s := u1) e h1.frame h1.live p1 al1 lo1 hi1
  let t := clearOp3 u1
  have next1 : t.pc = a.b.entry + BitVec.ofNat 64 1060 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc];rfl
  let mid1 := {u1 with mem := u1.mem.write64 (u1.sp+112) 0}
  obtain ⟨midBack1,zm1⟩ := b1.clearWord (t := mid1) (d := 112) (next := 1056)
    e z1 (by decide) (by cases os <;> rfl) p1 rfl (by rw [← addr1])
  obtain ⟨b2,z2⟩ := midBack1.clearWord (t := t) (d := 120) (next := 1060)
    e zm1 (by decide) (by cases os <;> rfl) next1 rfl (by rw [← addrHi1];rfl)
  have steps := (r0).append r1
  have path : Path engine os.profile a.b (zeroCIDLog os.profile a.b) s t := by
    simpa [observe,zeroCIDLog,cell,h0.sp,h1.sp] using steps
  exact ⟨t,.block path (zeroCIDScope e),b2,z2⟩

end Quic.TPRead.ARM64
