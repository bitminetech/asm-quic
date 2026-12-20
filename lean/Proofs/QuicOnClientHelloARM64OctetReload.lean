import Proofs.QuicOnClientHelloARM64OctetReloadSites

namespace Quic.OnClientHello.ARM64.Octet
open Quic.Baseline Quic.OnClientHello.Registered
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

def reloadLog (k : ByteField) (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (wordOffset k + 36),4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (wordOffset k + 40),4,[(.read,slot p b 24,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (wordOffset k + 44),4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (wordOffset k + 48),4,[(.read,slot p b 16,8)]⟩]

theorem reloadScope (k : ByteField) (e : Loaded l a) :
    Scoped os.profile a.b (reloadLog k os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := (wordOffset k + 36))
    (by rw [size os];cases k <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (wordOffset k + 40))
    (by rw [size os];cases k <;> decide) (by decide) (singleAccess
      (x := (.read,slot os.profile a.b 24,8))
      (show reads os.profile a.b (slot os.profile a.b 24) 8 from
        .inr (.inr (.inl (Quic.StreamFree.Registered.subinside (Geometry.scratchStack _ _)
          (g.slotInside (i := 24) (n := 8) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := (wordOffset k + 44))
    (by rw [size os];cases k <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (wordOffset k + 48))
    (by rw [size os];cases k <;> decide) (by decide) (singleAccess
      (x := (.read,slot os.profile a.b 16,8))
      (show reads os.profile a.b (slot os.profile a.b 16) 8 from
        .inr (.inr (.inl (Quic.StreamFree.Registered.subinside (Geometry.scratchStack _ _)
          (g.slotInside (i := 16) (n := 8) (by cases os <;> decide) (by decide)))))))) ?_
  exact .empty

structure Reloaded (a : Invocation os) (k : ByteField) (origin t : Arm64.State) (cur : Address) (n : Nat) : Prop where
  pc : t.pc = a.b.entry + BitVec.ofNat 64 (wordOffset k + 52)
  frame : Framed a t
  live : t.status = .Running
  sp : t.sp = a.b.fp os.profile
  next : reg t 0 = cur+1
  result : reg t 1 = BitVec.ofNat 64 n
  kept : ∀ i : BitVec 5, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 3 → i ≠ 9 → i ≠ 30 →
    t.regs.read i = origin.regs.read i
  ambient : t.vregs = origin.vregs
  reply : ByteReply os.profile a.b (bytes origin.mem) (bytes t.mem) cur n

theorem Back.reload {k : ByteField} {origin : Arm64.State} {cur : Address} {n : Nat}
    (h : Back a k origin s cur n) (e : Loaded l a) (c : Children Arm64.State) :
    ∃ t, Route engine os.profile a.b c ((reloadLog k os.profile a.b).map Observation.step) s t ∧
      Reloaded a k origin t cur n := by
  have g := e.geometry
  have p0 : s.pc = a.b.entry + BitVec.ofNat 64 (wordOffset k + 36) := h.pc
  have aligned : s.spAligned = true := Quic.StreamAdvance.ARM64.spAligned_of_mod s (by rw [h.sp];exact g.fp_aligned)
  have addr24 : s.sp+24 = slot os.profile a.b 24 := by
    rw [h.sp]; cases os <;> simp [slot,cell,decoderOffset,Quic.HeapAlloc.ARM64.OS.profile]
  have val24 : s.mem.read64 (s.sp+24) = cur := by
    rw [addr24,read_word _ _ (g.slotValid (i := 24) (n := 8) (by cases os <;> decide) (by decide))]
    exact h.reply.cursor
  have addr16 : s.sp+16 = slot os.profile a.b 16 := by
    rw [h.sp]; cases os <;> simp [slot,cell,decoderOffset,Quic.HeapAlloc.ARM64.OS.profile]
  have val16 : s.mem.read64 (s.sp+16) = BitVec.ofNat 64 n := by
    rw [addr16,read_word _ _ (g.slotValid (i := 16) (n := 8) (by cases os <;> decide) (by decide))]
    exact h.reply.output
  let u1 := reload36 s
  have r0 := at_reload36 k (s := s) e h.frame h.live p0 h.status
  have p1 : u1.pc = a.b.entry + BitVec.ofNat 64 (wordOffset k + 40) := by
    change s.pc + 4 = _
    rw [p0];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  let u2 := reload40 u1
  have r1 := at_reload40 k (s := u1) e h.frame h.live p1 aligned
    (Framed.read e h.frame _ _ (show reads os.profile a.b (s.sp+24) 8 from
      .inr (.inr (.inl (by rw [addr24]; exact Quic.StreamFree.Registered.subinside (Geometry.scratchStack _ _) (g.slotInside (by omega) (by decide)))))))
  have p2 : u2.pc = a.b.entry + BitVec.ofNat 64 (wordOffset k + 44) := by
    change u1.pc + 4 = _
    rw [p1];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  let u3 := reload44 u2
  have r2 := at_reload44 k (s := u2) e h.frame h.live p2
  have p3 : u3.pc = a.b.entry + BitVec.ofNat 64 (wordOffset k + 48) := by
    change u2.pc + 4 = _
    rw [p2];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  let u4 := reload48 u3
  have r3 := at_reload48 k (s := u3) e h.frame h.live p3 aligned
    (Framed.read e h.frame _ _ (show reads os.profile a.b (s.sp+16) 8 from
      .inr (.inr (.inl (by rw [addr16]; exact Quic.StreamFree.Registered.subinside (Geometry.scratchStack _ _) (g.slotInside (by omega) (by decide)))))))
  have p4 : u4.pc = a.b.entry + BitVec.ofNat 64 (wordOffset k + 52) := by
    change u3.pc + 4 = _
    rw [p3];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (reloadLog k os.profile a.b) s u4 := by
    have steps := r0.append (r1.append (r2.append (r3)))
    unfold reloadLog
    rw [← addr24,← addr16]
    cases k <;> exact steps
  refine ⟨u4,.block path (reloadScope k e),p4,h.frame,h.live,h.sp,?_,val16,?_,h.ambient,h.reply⟩
  · exact congrArg (fun v => v + 1) val24
  · intro i a0 a1 a2 a3 a4 a5
    rw [← h.kept i a0 a1 a2 a3 a4 a5]
    simp only [u4,u3,u2,u1,reload48,reload44,reload40,reload36,Arm64.RegFile.read,Arm64.RegFile.write,
      if_neg a0,if_neg a1]

end Quic.OnClientHello.ARM64.Octet
