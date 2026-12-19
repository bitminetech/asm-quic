import Proofs.QuicTPReadX86ClearStart
import Proofs.QuicTPReadEraseCID

namespace Quic.TPRead.X86_64
open X86
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.Vget (relativeAddress)
open Quic.TPWrite.X86_64 (byteRead)
variable {t : Cpu}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

variable {k : Identity}



variable {yes : Bool}

def zeroCIDLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1260,9,[(.write,cell p b 32,8)]⟩,
   ⟨b.entry+1269,9,[(.write,cell p b 40,8)]⟩,
   ⟨b.entry+1278,9,[(.write,cell p b 48,8)]⟩,
   ⟨b.entry+1287,9,[(.write,cell p b 56,8)]⟩]

theorem zeroCIDScope (e : Loaded l a) : Scoped os.profile a.b (zeroCIDLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1260)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 32,8))
      (show writes os.profile a.b (cell os.profile a.b 32) 8 from
        .inr (g.frameWord (off := 32) (by cases os <;> decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 1269)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 40,8))
      (show writes os.profile a.b (cell os.profile a.b 40) 8 from
        .inr (g.frameWord (off := 40) (by cases os <;> decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 1278)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 48,8))
      (show writes os.profile a.b (cell os.profile a.b 48) 8 from
        .inr (g.frameWord (off := 48) (by cases os <;> decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 1287)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 56,8))
      (show writes os.profile a.b (cell os.profile a.b 56) 8 from
        .inr (g.frameWord (off := 56) (by cases os <;> decide) (by decide))))) ?_
  exact .empty

theorem zeroCID (e : Loaded l a) (c : Children Cpu)
    (b0 : CIDBack a s 1260 cur last wire q yes) :
    ∃ t, Route engine os.profile a.b c ((zeroCIDLog os.profile a.b).map Observation.step) s t ∧
      CIDBack a t 1296 cur last wire q yes ∧
      cleared os.profile a.b (bytes t.mem) 4 := by
  have g := e.geometry
  have z0 := cleared.start os.profile a.b (bytes s.mem)
  have h0 := b0.loop
  have p0 : s.rip = a.b.entry + 1260 := h0.pc
  have addr0 : s.regs.rsp + 32 = cell os.profile a.b 32 := by rw [h0.sp];rfl
  have r0 := clearOpStep2 (s := s) e h0.frame h0.live p0
  let u1 := clearOp2 s
  have next0 : u1.rip = a.b.entry + BitVec.ofNat 64 1269 := by
    change s.rip + 9 = _
    rw [p0,BitVec.add_assoc];rfl
  obtain ⟨b1,z1⟩ := b0.clearWord (t := u1) (d := 32) (next := 1269)
    e z0 (by decide) (by cases os <;> rfl) next0 rfl (by rw [← addr0];rfl)
  have h1 := b1.loop
  have p1 : u1.rip = a.b.entry + 1269 := h1.pc
  have addr1 : u1.regs.rsp + 40 = cell os.profile a.b 40 := by rw [h1.sp];rfl
  have r1 := clearOpStep3 (s := u1) e h1.frame h1.live p1
  let u2 := clearOp3 u1
  have next1 : u2.rip = a.b.entry + BitVec.ofNat 64 1278 := by
    change u1.rip + 9 = _
    rw [p1,BitVec.add_assoc];rfl
  obtain ⟨b2,z2⟩ := b1.clearWord (t := u2) (d := 40) (next := 1278)
    e z1 (by decide) (by cases os <;> rfl) next1 rfl (by rw [← addr1];rfl)
  have h2 := b2.loop
  have p2 : u2.rip = a.b.entry + 1278 := h2.pc
  have addr2 : u2.regs.rsp + 48 = cell os.profile a.b 48 := by rw [h2.sp];rfl
  have r2 := clearOpStep4 (s := u2) e h2.frame h2.live p2
  let u3 := clearOp4 u2
  have next2 : u3.rip = a.b.entry + BitVec.ofNat 64 1287 := by
    change u2.rip + 9 = _
    rw [p2,BitVec.add_assoc];rfl
  obtain ⟨b3,z3⟩ := b2.clearWord (t := u3) (d := 48) (next := 1287)
    e z2 (by decide) (by cases os <;> rfl) next2 rfl (by rw [← addr2];rfl)
  have h3 := b3.loop
  have p3 : u3.rip = a.b.entry + 1287 := h3.pc
  have addr3 : u3.regs.rsp + 56 = cell os.profile a.b 56 := by rw [h3.sp];rfl
  have r3 := clearOpStep5 (s := u3) e h3.frame h3.live p3
  let t := clearOp5 u3
  have next3 : t.rip = a.b.entry + BitVec.ofNat 64 1296 := by
    change u3.rip + 9 = _
    rw [p3,BitVec.add_assoc];rfl
  obtain ⟨b4,z4⟩ := b3.clearWord (t := t) (d := 56) (next := 1296)
    e z3 (by decide) (by cases os <;> rfl) next3 rfl (by rw [← addr3];rfl)
  have steps := (((r0).append r1).append r2).append r3
  have path : Path engine os.profile a.b (zeroCIDLog os.profile a.b) s t := by
    simpa [observe,zeroCIDLog,Ea.addr,Ea.offset,Regs.get,Size.bytes,cell,h0.sp,p0,h1.sp,p1,h2.sp,p2,h3.sp,p3] using steps
  exact ⟨t,.block path (zeroCIDScope e),b4,z4⟩

end Quic.TPRead.X86_64
