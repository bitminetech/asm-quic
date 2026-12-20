import Proofs.QuicOnClientHelloX86ReloadSites

namespace Quic.OnClientHello.X86_64
open X86
open Quic.Baseline Quic.OnClientHello.Registered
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

def reloadLog (k : Field) (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (wordOffset k + 52),5,[(.read,slot p b 24,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (wordOffset k + 57),5,[(.read,slot p b 32,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (wordOffset k + 62),3,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (wordOffset k + 65),6,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (wordOffset k + 71),4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (wordOffset k + 75),5,[(.read,slot p b 16,8)]⟩]

theorem reloadScope (k : Field) (e : Loaded l a) :
    Scoped os.profile a.b (reloadLog k os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := (wordOffset k + 52))
    (by rw [size os];cases k <;> decide) (by decide) (singleAccess
      (x := (.read,slot os.profile a.b 24,8))
      (show reads os.profile a.b (slot os.profile a.b 24) 8 from
        .inr (.inr (.inl (Quic.StreamFree.Registered.subinside (Geometry.scratchStack _ _)
          (g.slotInside (i := 24) (n := 8) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := (wordOffset k + 57))
    (by rw [size os];cases k <;> decide) (by decide) (singleAccess
      (x := (.read,slot os.profile a.b 32,8))
      (show reads os.profile a.b (slot os.profile a.b 32) 8 from
        .inr (.inr (.inl (Quic.StreamFree.Registered.subinside (Geometry.scratchStack _ _)
          (g.slotInside (i := 32) (n := 8) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := (wordOffset k + 62))
    (by rw [size os];cases k <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (wordOffset k + 65))
    (by rw [size os];cases k <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (wordOffset k + 71))
    (by rw [size os];cases k <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (wordOffset k + 75))
    (by rw [size os];cases k <;> decide) (by decide) (singleAccess
      (x := (.read,slot os.profile a.b 16,8))
      (show reads os.profile a.b (slot os.profile a.b 16) 8 from
        .inr (.inr (.inl (Quic.StreamFree.Registered.subinside (Geometry.scratchStack _ _)
          (g.slotInside (i := 16) (n := 8) (by cases os <;> decide) (by decide)))))))) ?_
  exact .empty

structure Reloaded (a : Invocation os) (k : Field) (origin t : Cpu) (cur : Address) (n : Nat) : Prop where
  pc : t.rip = a.b.entry + BitVec.ofNat 64 (wordOffset k + 80)
  frame : Framed a t
  live : t.ms = none
  sp : t.regs.rsp = a.b.fp os.profile
  next : t.regs.rax = cur+2
  stop : t.regs.rsi = origin.regs.rsi
  result : t.regs.rdx = BitVec.ofNat 64 n
  kept : ∀ i : GPR, i ≠ .rax → i ≠ .rcx → i ≠ .rsp → i ≠ .rdi → i ≠ .rsi → i ≠ .rdx →
    t.regs.get i = origin.regs.get i
  ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient origin
  reply : Reply os.profile a.b (bytes origin.mem) (bytes t.mem) cur n origin.regs.rsi

theorem Back.reload {k : Field} {origin : Cpu} {cur : Address} {n : Nat}
    (h : Back a k origin s cur n) (e : Loaded l a) (c : Children Cpu) :
    ∃ t, Route engine os.profile a.b c ((reloadLog k os.profile a.b).map Observation.step) s t ∧
      Reloaded a k origin t cur n := by
  have g := e.geometry
  have p0 : s.rip = a.b.entry + BitVec.ofNat 64 (wordOffset k + 52) := h.pc
  have addr24 : s.regs.rsp+56 = slot os.profile a.b 24 := by
    rw [h.sp]; cases os <;> simp [slot,cell,decoderOffset,Quic.HeapAlloc.X86_64.OS.profile]
  have val24 : s.mem.readSize .q (s.regs.rsp+56) = cur := by
    rw [addr24,read_word _ _ (g.slotValid (i := 24) (n := 8) (by cases os <;> decide) (by decide))]
    exact h.reply.cursor
  have addr32 : s.regs.rsp+64 = slot os.profile a.b 32 := by
    rw [h.sp]; cases os <;> simp [slot,cell,decoderOffset,Quic.HeapAlloc.X86_64.OS.profile]
  have val32 : s.mem.readSize .q (s.regs.rsp+64) = origin.regs.rsi := by
    rw [addr32,read_word _ _ (g.slotValid (i := 32) (n := 8) (by cases os <;> decide) (by decide))]
    exact h.reply.limit (by cases os <;> rfl)
  have addr16 : s.regs.rsp+48 = slot os.profile a.b 16 := by
    rw [h.sp]; cases os <;> simp [slot,cell,decoderOffset,Quic.HeapAlloc.X86_64.OS.profile]
  have val16 : s.mem.readSize .q (s.regs.rsp+48) = BitVec.ofNat 64 n := by
    rw [addr16,read_word _ _ (g.slotValid (i := 16) (n := 8) (by cases os <;> decide) (by decide))]
    exact h.reply.output
  let u1 := reload52 s
  have r0 := at_reload52 k (s := s) e h.frame h.live p0
  have p1 : u1.rip = a.b.entry + BitVec.ofNat 64 (wordOffset k + 57) := by
    change s.rip + 5 = _
    rw [p0];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  let u2 := reload57 u1
  have r1 := at_reload57 k (s := u1) e h.frame h.live p1
  have p2 : u2.rip = a.b.entry + BitVec.ofNat 64 (wordOffset k + 62) := by
    change u1.rip + 5 = _
    rw [p1];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  let u3 := reload62 u2
  have r2 := at_reload62 k (s := u2) e h.frame h.live p2
  have p3 : u3.rip = a.b.entry + BitVec.ofNat 64 (wordOffset k + 65) := by
    change u2.rip + 3 = _
    rw [p2];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have skip : Cc.ne.eval u3.flags = false := by
    change Cc.ne.eval (Flags.logic .q s.regs.rax u2.undefBit.1 s.flags) = _
    rw [h.status]
    rfl
  let u4 := reload65 u3
  have r3 := at_reload65 k (s := u3) e h.frame h.live p3 skip
  have p4 : u4.rip = a.b.entry + BitVec.ofNat 64 (wordOffset k + 71) := by
    change u3.rip + 6 = _
    rw [p3];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  let u5 := reload71 u4
  have r4 := at_reload71 k (s := u4) e h.frame h.live p4
  have p5 : u5.rip = a.b.entry + BitVec.ofNat 64 (wordOffset k + 75) := by
    change u4.rip + 4 = _
    rw [p4];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  let u6 := reload75 u5
  have r5 := at_reload75 k (s := u5) e h.frame h.live p5
  have p6 : u6.rip = a.b.entry + BitVec.ofNat 64 (wordOffset k + 80) := by
    change u5.rip + 5 = _
    rw [p5];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (reloadLog k os.profile a.b) s u6 := by
    have steps := r0.append (r1.append (r2.append (r3.append (r4.append (r5)))))
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,p0,p1,p2,p3,p4,p5] at steps
    unfold reloadLog
    rw [← addr24,← addr32,← addr16]
    exact steps
  refine ⟨u6,.block path (reloadScope k e),p6,h.frame,h.live,h.sp,?_,val32,val16,?_,h.ambient,h.reply⟩
  · exact congrArg (fun v => v + 2) val24
  · intro i a0 a1 a2 a3 a4 a5
    rw [← h.kept i a0 a1 a2 a3 a4 a5]
    cases i <;> first | rfl | contradiction

end Quic.OnClientHello.X86_64
