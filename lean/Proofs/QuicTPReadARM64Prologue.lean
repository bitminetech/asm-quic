import Proofs.QuicTPReadARM64Init
import Proofs.QuicTPReadInstalled

namespace Quic.TPRead.ARM64
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

def saved (s : Arm64.State) : List (Nat × Address) :=
  [(88,reg s 28),(80,reg s 27),(72,reg s 26),(64,reg s 25),(56,reg s 24),(48,reg s 23),(40,reg s 22),(32,reg s 21),(24,reg s 20),(16,reg s 19),(8,reg s 30),(0,reg s 29)]

def initialSlots (s : Arm64.State) : List (Nat × Address) :=
  limitSlots 160 {} ++ saved s

def initLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry + 4,4,[]⟩,
   ⟨b.entry + 8,4,[(.write,cell p b 16,16)]⟩,
   ⟨b.entry + 12,4,[(.write,cell p b 32,16)]⟩,
   ⟨b.entry + 16,4,[(.write,cell p b 48,16)]⟩,
   ⟨b.entry + 20,4,[(.write,cell p b 64,16)]⟩,
   ⟨b.entry + 24,4,[(.write,cell p b 80,16)]⟩,
   ⟨b.entry + 28,4,[]⟩,
   ⟨b.entry + 32,4,[]⟩,
   ⟨b.entry + 36,4,[]⟩,
   ⟨b.entry + 40,4,[(.write,cell p b 160,8)]⟩,
   ⟨b.entry + 44,4,[]⟩,
   ⟨b.entry + 48,4,[(.write,cell p b 168,8)]⟩,
   ⟨b.entry + 52,4,[(.write,cell p b 176,8)]⟩,
   ⟨b.entry + 56,4,[(.write,cell p b 184,8)]⟩,
   ⟨b.entry + 60,4,[(.write,cell p b 192,8)]⟩,
   ⟨b.entry + 64,4,[(.write,cell p b 200,8)]⟩,
   ⟨b.entry + 68,4,[]⟩,
   ⟨b.entry + 72,4,[(.write,cell p b 208,8)]⟩,
   ⟨b.entry + 76,4,[]⟩,
   ⟨b.entry + 80,4,[(.write,cell p b 216,8)]⟩,
   ⟨b.entry + 84,4,[]⟩,
   ⟨b.entry + 88,4,[(.write,cell p b 224,8)]⟩]

theorem initScope (e : Loaded l a) : Scoped os.profile a.b (initLog os.profile a.b) := by
  have g := e.geometry
  have fs : frame os.profile = 256 := by cases os <;> rfl
  unfold initLog
  refine Scoped.cons (g.observed (d := 4) (w := 4) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 8) (w := 4) (by rw [size os];decide) (by decide) (singleAccess
    (x := (.write,cell os.profile a.b 16,16))
    (show writes os.profile a.b (cell os.profile a.b 16) 16 from
      .inr (g.frameWord (off := 16) (by rw [fs];decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 12) (w := 4) (by rw [size os];decide) (by decide) (singleAccess
    (x := (.write,cell os.profile a.b 32,16))
    (show writes os.profile a.b (cell os.profile a.b 32) 16 from
      .inr (g.frameWord (off := 32) (by rw [fs];decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 16) (w := 4) (by rw [size os];decide) (by decide) (singleAccess
    (x := (.write,cell os.profile a.b 48,16))
    (show writes os.profile a.b (cell os.profile a.b 48) 16 from
      .inr (g.frameWord (off := 48) (by rw [fs];decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 20) (w := 4) (by rw [size os];decide) (by decide) (singleAccess
    (x := (.write,cell os.profile a.b 64,16))
    (show writes os.profile a.b (cell os.profile a.b 64) 16 from
      .inr (g.frameWord (off := 64) (by rw [fs];decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 24) (w := 4) (by rw [size os];decide) (by decide) (singleAccess
    (x := (.write,cell os.profile a.b 80,16))
    (show writes os.profile a.b (cell os.profile a.b 80) 16 from
      .inr (g.frameWord (off := 80) (by rw [fs];decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 28) (w := 4) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 32) (w := 4) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 36) (w := 4) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 40) (w := 4) (by rw [size os];decide) (by decide) (singleAccess
    (x := (.write,cell os.profile a.b 160,8))
    (show writes os.profile a.b (cell os.profile a.b 160) 8 from
      .inr (g.frameWord (off := 160) (by rw [fs];decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 44) (w := 4) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 48) (w := 4) (by rw [size os];decide) (by decide) (singleAccess
    (x := (.write,cell os.profile a.b 168,8))
    (show writes os.profile a.b (cell os.profile a.b 168) 8 from
      .inr (g.frameWord (off := 168) (by rw [fs];decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 52) (w := 4) (by rw [size os];decide) (by decide) (singleAccess
    (x := (.write,cell os.profile a.b 176,8))
    (show writes os.profile a.b (cell os.profile a.b 176) 8 from
      .inr (g.frameWord (off := 176) (by rw [fs];decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 56) (w := 4) (by rw [size os];decide) (by decide) (singleAccess
    (x := (.write,cell os.profile a.b 184,8))
    (show writes os.profile a.b (cell os.profile a.b 184) 8 from
      .inr (g.frameWord (off := 184) (by rw [fs];decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 60) (w := 4) (by rw [size os];decide) (by decide) (singleAccess
    (x := (.write,cell os.profile a.b 192,8))
    (show writes os.profile a.b (cell os.profile a.b 192) 8 from
      .inr (g.frameWord (off := 192) (by rw [fs];decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 64) (w := 4) (by rw [size os];decide) (by decide) (singleAccess
    (x := (.write,cell os.profile a.b 200,8))
    (show writes os.profile a.b (cell os.profile a.b 200) 8 from
      .inr (g.frameWord (off := 200) (by rw [fs];decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 68) (w := 4) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 72) (w := 4) (by rw [size os];decide) (by decide) (singleAccess
    (x := (.write,cell os.profile a.b 208,8))
    (show writes os.profile a.b (cell os.profile a.b 208) 8 from
      .inr (g.frameWord (off := 208) (by rw [fs];decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 76) (w := 4) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 80) (w := 4) (by rw [size os];decide) (by decide) (singleAccess
    (x := (.write,cell os.profile a.b 216,8))
    (show writes os.profile a.b (cell os.profile a.b 216) 8 from
      .inr (g.frameWord (off := 216) (by rw [fs];decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 84) (w := 4) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 88) (w := 4) (by rw [size os];decide) (by decide) (singleAccess
    (x := (.write,cell os.profile a.b 224,8))
    (show writes os.profile a.b (cell os.profile a.b 224) 8 from
      .inr (g.frameWord (off := 224) (by rw [fs];decide) (by decide))))) ?_
  exact Scoped.empty

theorem prologue (e : Loaded l a) (c : Children Arm64.State) :
    ∃ t, Route engine os.profile a.b c
      (.step (firstEvent a.b) :: (initLog os.profile a.b).map Observation.step) a.initial t ∧
    Framed a t ∧ Installed os.profile a.b (bytes a.initial.mem) (bytes t.mem) (initialSlots a.initial) ∧
    t.sp = a.b.fp os.profile ∧ t.pc = a.b.entry + 92 ∧
    reg t 19 = a.b.connection ∧ reg t 21 = a.b.start ∧ reg t 22 = a.b.stop ∧
    reg t 23 = 0 ∧ t.status = .Running ∧
    t.vregs = a.initial.vregs ∧ reg t 18 = reg a.initial 18 := by
  let u1 := opa9b07bfd a.initial
  have g := e.geometry
  have fs : frame os.profile = 256 := by cases os <;> rfl
  have b0 := Installed.start os.profile a.b (bytes a.initial.mem)
  obtain ⟨r0,f1,sp1,p1,m0⟩ := beginFrame e c
  change Framed a u1 at f1
  change u1.pc = a.b.entry + 4 at p1
  let mid := Quic.StreamFree.Registered.written (bytes a.initial.mem)
    (a.b.fp os.profile) (reg a.initial 29)
  have z0 : a.b.fp os.profile = cell os.profile a.b 0 := by simp [cell]
  have z1 : a.b.fp os.profile + 8 = cell os.profile a.b 8 := rfl
  have b1 := b0.push g (i := 0) (w := reg a.initial 29) (u := mid)
    (by rw [fs];decide) (by decide) (by simp) (by rw [← z0])
  have b2 := b1.push g (i := 8) (w := reg a.initial 30) (u := bytes u1.mem)
    (by rw [fs];decide) (by decide) (by simp) (by rw [← z1]; exact m0)
  let u2 := init1 u1
  have r1 := atInit1 e f1 e.live p1
  change Path engine os.profile a.b [⟨a.b.entry + 4,4,[]⟩] u1 u2 at r1
  have f2 : Framed a u2 := f1
  have p2 : u2.pc = a.b.entry + 8 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := init2 u2
  have a2 : u2.sp+16 = cell os.profile a.b 16 := by
    change a.initial.sp-256+16 = _
    rw [e.stack,cell,Buffers.fp,fs]; rfl
  have al2 : u2.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    exact (show u2.sp = a.b.fp os.profile from sp1) ▸ g.fp_aligned
  have h2 : u2.sp+16+8 = cell os.profile a.b 24 := by
    rw [a2,cell,cell,BitVec.add_assoc]; rfl
  have ok2_0 : writes os.profile a.b (cell os.profile a.b 16) 8 :=
    .inr (g.frameWord (off := 16) (by rw [fs];decide) (by decide))
  have ok2_1 : writes os.profile a.b (cell os.profile a.b 24) 8 :=
    .inr (g.frameWord (off := 24) (by rw [fs];decide) (by decide))
  have r2 := atInit2 e f2 e.live p2 al2
    (f2.write e _ _ (by rw [a2]; exact ok2_0))
    (f2.write e _ _ (by rw [h2]; exact ok2_1))
  change Path engine os.profile a.b [⟨a.b.entry + 8,4,[(.write,u2.sp+16,16)]⟩] u2 u3 at r2
  rw [a2] at r2
  let mid2 := {u2 with mem := u2.mem.write64 (cell os.profile a.b 16) (reg a.initial 19)}
  obtain ⟨midF2,m2⟩ := store_at e f2 (t := mid2) (w := reg a.initial 19) ok2_0 rfl
  have b3 := b2.push g (i := 16) (by rw [fs];decide) (by decide) (by simp) m2
  obtain ⟨f3,m3⟩ := store_at e midF2 (t := u3) (w := reg a.initial 20) ok2_1 (by dsimp only [mid2];rw [← a2,← h2];rfl)
  have b4 := b3.push g (i := 24) (by rw [fs];decide) (by decide) (by simp) m3
  have p3 : u3.pc = a.b.entry + 12 := by
    change u2.pc + 4 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := init3 u3
  have a3 : u3.sp+32 = cell os.profile a.b 32 := by
    change a.initial.sp-256+32 = _
    rw [e.stack,cell,Buffers.fp,fs]; rfl
  have al3 : u3.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    exact (show u3.sp = a.b.fp os.profile from sp1) ▸ g.fp_aligned
  have h3 : u3.sp+32+8 = cell os.profile a.b 40 := by
    rw [a3,cell,cell,BitVec.add_assoc]; rfl
  have ok3_0 : writes os.profile a.b (cell os.profile a.b 32) 8 :=
    .inr (g.frameWord (off := 32) (by rw [fs];decide) (by decide))
  have ok3_1 : writes os.profile a.b (cell os.profile a.b 40) 8 :=
    .inr (g.frameWord (off := 40) (by rw [fs];decide) (by decide))
  have r3 := atInit3 e f3 e.live p3 al3
    (f3.write e _ _ (by rw [a3]; exact ok3_0))
    (f3.write e _ _ (by rw [h3]; exact ok3_1))
  change Path engine os.profile a.b [⟨a.b.entry + 12,4,[(.write,u3.sp+32,16)]⟩] u3 u4 at r3
  rw [a3] at r3
  let mid3 := {u3 with mem := u3.mem.write64 (cell os.profile a.b 32) (reg a.initial 21)}
  obtain ⟨midF3,m4⟩ := store_at e f3 (t := mid3) (w := reg a.initial 21) ok3_0 rfl
  have b5 := b4.push g (i := 32) (by rw [fs];decide) (by decide) (by simp) m4
  obtain ⟨f4,m5⟩ := store_at e midF3 (t := u4) (w := reg a.initial 22) ok3_1 (by dsimp only [mid3];rw [← a3,← h3];rfl)
  have b6 := b5.push g (i := 40) (by rw [fs];decide) (by decide) (by simp) m5
  have p4 : u4.pc = a.b.entry + 16 := by
    change u3.pc + 4 = _
    rw [p3,BitVec.add_assoc]; rfl
  let u5 := init4 u4
  have a4 : u4.sp+48 = cell os.profile a.b 48 := by
    change a.initial.sp-256+48 = _
    rw [e.stack,cell,Buffers.fp,fs]; rfl
  have al4 : u4.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    exact (show u4.sp = a.b.fp os.profile from sp1) ▸ g.fp_aligned
  have h4 : u4.sp+48+8 = cell os.profile a.b 56 := by
    rw [a4,cell,cell,BitVec.add_assoc]; rfl
  have ok4_0 : writes os.profile a.b (cell os.profile a.b 48) 8 :=
    .inr (g.frameWord (off := 48) (by rw [fs];decide) (by decide))
  have ok4_1 : writes os.profile a.b (cell os.profile a.b 56) 8 :=
    .inr (g.frameWord (off := 56) (by rw [fs];decide) (by decide))
  have r4 := atInit4 e f4 e.live p4 al4
    (f4.write e _ _ (by rw [a4]; exact ok4_0))
    (f4.write e _ _ (by rw [h4]; exact ok4_1))
  change Path engine os.profile a.b [⟨a.b.entry + 16,4,[(.write,u4.sp+48,16)]⟩] u4 u5 at r4
  rw [a4] at r4
  let mid4 := {u4 with mem := u4.mem.write64 (cell os.profile a.b 48) (reg a.initial 23)}
  obtain ⟨midF4,m6⟩ := store_at e f4 (t := mid4) (w := reg a.initial 23) ok4_0 rfl
  have b7 := b6.push g (i := 48) (by rw [fs];decide) (by decide) (by simp) m6
  obtain ⟨f5,m7⟩ := store_at e midF4 (t := u5) (w := reg a.initial 24) ok4_1 (by dsimp only [mid4];rw [← a4,← h4];rfl)
  have b8 := b7.push g (i := 56) (by rw [fs];decide) (by decide) (by simp) m7
  have p5 : u5.pc = a.b.entry + 20 := by
    change u4.pc + 4 = _
    rw [p4,BitVec.add_assoc]; rfl
  let u6 := init5 u5
  have a5 : u5.sp+64 = cell os.profile a.b 64 := by
    change a.initial.sp-256+64 = _
    rw [e.stack,cell,Buffers.fp,fs]; rfl
  have al5 : u5.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    exact (show u5.sp = a.b.fp os.profile from sp1) ▸ g.fp_aligned
  have h5 : u5.sp+64+8 = cell os.profile a.b 72 := by
    rw [a5,cell,cell,BitVec.add_assoc]; rfl
  have ok5_0 : writes os.profile a.b (cell os.profile a.b 64) 8 :=
    .inr (g.frameWord (off := 64) (by rw [fs];decide) (by decide))
  have ok5_1 : writes os.profile a.b (cell os.profile a.b 72) 8 :=
    .inr (g.frameWord (off := 72) (by rw [fs];decide) (by decide))
  have r5 := atInit5 e f5 e.live p5 al5
    (f5.write e _ _ (by rw [a5]; exact ok5_0))
    (f5.write e _ _ (by rw [h5]; exact ok5_1))
  change Path engine os.profile a.b [⟨a.b.entry + 20,4,[(.write,u5.sp+64,16)]⟩] u5 u6 at r5
  rw [a5] at r5
  let mid5 := {u5 with mem := u5.mem.write64 (cell os.profile a.b 64) (reg a.initial 25)}
  obtain ⟨midF5,m8⟩ := store_at e f5 (t := mid5) (w := reg a.initial 25) ok5_0 rfl
  have b9 := b8.push g (i := 64) (by rw [fs];decide) (by decide) (by simp) m8
  obtain ⟨f6,m9⟩ := store_at e midF5 (t := u6) (w := reg a.initial 26) ok5_1 (by dsimp only [mid5];rw [← a5,← h5];rfl)
  have b10 := b9.push g (i := 72) (by rw [fs];decide) (by decide) (by simp) m9
  have p6 : u6.pc = a.b.entry + 24 := by
    change u5.pc + 4 = _
    rw [p5,BitVec.add_assoc]; rfl
  let u7 := init6 u6
  have a6 : u6.sp+80 = cell os.profile a.b 80 := by
    change a.initial.sp-256+80 = _
    rw [e.stack,cell,Buffers.fp,fs]; rfl
  have al6 : u6.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    exact (show u6.sp = a.b.fp os.profile from sp1) ▸ g.fp_aligned
  have h6 : u6.sp+80+8 = cell os.profile a.b 88 := by
    rw [a6,cell,cell,BitVec.add_assoc]; rfl
  have ok6_0 : writes os.profile a.b (cell os.profile a.b 80) 8 :=
    .inr (g.frameWord (off := 80) (by rw [fs];decide) (by decide))
  have ok6_1 : writes os.profile a.b (cell os.profile a.b 88) 8 :=
    .inr (g.frameWord (off := 88) (by rw [fs];decide) (by decide))
  have r6 := atInit6 e f6 e.live p6 al6
    (f6.write e _ _ (by rw [a6]; exact ok6_0))
    (f6.write e _ _ (by rw [h6]; exact ok6_1))
  change Path engine os.profile a.b [⟨a.b.entry + 24,4,[(.write,u6.sp+80,16)]⟩] u6 u7 at r6
  rw [a6] at r6
  let mid6 := {u6 with mem := u6.mem.write64 (cell os.profile a.b 80) (reg a.initial 27)}
  obtain ⟨midF6,m10⟩ := store_at e f6 (t := mid6) (w := reg a.initial 27) ok6_0 rfl
  have b11 := b10.push g (i := 80) (by rw [fs];decide) (by decide) (by simp) m10
  obtain ⟨f7,m11⟩ := store_at e midF6 (t := u7) (w := reg a.initial 28) ok6_1 (by dsimp only [mid6];rw [← a6,← h6];rfl)
  have b12 := b11.push g (i := 88) (by rw [fs];decide) (by decide) (by simp) m11
  have p7 : u7.pc = a.b.entry + 28 := by
    change u6.pc + 4 = _
    rw [p6,BitVec.add_assoc]; rfl
  let u8 := init7 u7
  have r7 := atInit7 e f7 e.live p7
  change Path engine os.profile a.b [⟨a.b.entry + 28,4,[]⟩] u7 u8 at r7
  have f8 : Framed a u8 := f7
  have p8 : u8.pc = a.b.entry + 32 := by
    change u7.pc + 4 = _
    rw [p7,BitVec.add_assoc]; rfl
  let u9 := init8 u8
  have r8 := atInit8 e f8 e.live p8
  change Path engine os.profile a.b [⟨a.b.entry + 32,4,[]⟩] u8 u9 at r8
  have f9 : Framed a u9 := f8
  have p9 : u9.pc = a.b.entry + 36 := by
    change u8.pc + 4 = _
    rw [p8,BitVec.add_assoc]; rfl
  let u10 := init9 u9
  have r9 := atInit9 e f9 e.live p9
  change Path engine os.profile a.b [⟨a.b.entry + 36,4,[]⟩] u9 u10 at r9
  have f10 : Framed a u10 := f9
  have p10 : u10.pc = a.b.entry + 40 := by
    change u9.pc + 4 = _
    rw [p9,BitVec.add_assoc]; rfl
  let u11 := init10 u10
  have a10 : u10.sp+160 = cell os.profile a.b 160 := by
    change a.initial.sp-256+160 = _
    rw [e.stack,cell,Buffers.fp,fs]; rfl
  have al10 : u10.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    exact (show u10.sp = a.b.fp os.profile from sp1) ▸ g.fp_aligned
  have ok10_0 : writes os.profile a.b (cell os.profile a.b 160) 8 :=
    .inr (g.frameWord (off := 160) (by rw [fs];decide) (by decide))
  have r10 := atInit10 e f10 e.live p10 al10
    (f10.write e _ _ (by rw [a10]; exact ok10_0))
  change Path engine os.profile a.b [⟨a.b.entry + 40,4,[(.write,u10.sp+160,8)]⟩] u10 u11 at r10
  rw [a10] at r10
  obtain ⟨f11,m12⟩ := store_at e f10 (t := u11) (w := 0) ok10_0 (by rw [← a10];rfl)
  have b13 := b12.push g (i := 160) (by rw [fs];decide) (by decide) (by simp) m12
  have p11 : u11.pc = a.b.entry + 44 := by
    change u10.pc + 4 = _
    rw [p10,BitVec.add_assoc]; rfl
  let u12 := init11 u11
  have r11 := atInit11 e f11 e.live p11
  change Path engine os.profile a.b [⟨a.b.entry + 44,4,[]⟩] u11 u12 at r11
  have f12 : Framed a u12 := f11
  have p12 : u12.pc = a.b.entry + 48 := by
    change u11.pc + 4 = _
    rw [p11,BitVec.add_assoc]; rfl
  let u13 := init12 u12
  have a12 : u12.sp+168 = cell os.profile a.b 168 := by
    change a.initial.sp-256+168 = _
    rw [e.stack,cell,Buffers.fp,fs]; rfl
  have al12 : u12.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    exact (show u12.sp = a.b.fp os.profile from sp1) ▸ g.fp_aligned
  have ok12_0 : writes os.profile a.b (cell os.profile a.b 168) 8 :=
    .inr (g.frameWord (off := 168) (by rw [fs];decide) (by decide))
  have r12 := atInit12 e f12 e.live p12 al12
    (f12.write e _ _ (by rw [a12]; exact ok12_0))
  change Path engine os.profile a.b [⟨a.b.entry + 48,4,[(.write,u12.sp+168,8)]⟩] u12 u13 at r12
  rw [a12] at r12
  obtain ⟨f13,m13⟩ := store_at e f12 (t := u13) (w := 65527) ok12_0 (by rw [← a12];rfl)
  have b14 := b13.push g (i := 168) (by rw [fs];decide) (by decide) (by simp) m13
  have p13 : u13.pc = a.b.entry + 52 := by
    change u12.pc + 4 = _
    rw [p12,BitVec.add_assoc]; rfl
  let u14 := init13 u13
  have a13 : u13.sp+176 = cell os.profile a.b 176 := by
    change a.initial.sp-256+176 = _
    rw [e.stack,cell,Buffers.fp,fs]; rfl
  have al13 : u13.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    exact (show u13.sp = a.b.fp os.profile from sp1) ▸ g.fp_aligned
  have ok13_0 : writes os.profile a.b (cell os.profile a.b 176) 8 :=
    .inr (g.frameWord (off := 176) (by rw [fs];decide) (by decide))
  have r13 := atInit13 e f13 e.live p13 al13
    (f13.write e _ _ (by rw [a13]; exact ok13_0))
  change Path engine os.profile a.b [⟨a.b.entry + 52,4,[(.write,u13.sp+176,8)]⟩] u13 u14 at r13
  rw [a13] at r13
  obtain ⟨f14,m14⟩ := store_at e f13 (t := u14) (w := 0) ok13_0 (by rw [← a13];rfl)
  have b15 := b14.push g (i := 176) (by rw [fs];decide) (by decide) (by simp) m14
  have p14 : u14.pc = a.b.entry + 56 := by
    change u13.pc + 4 = _
    rw [p13,BitVec.add_assoc]; rfl
  let u15 := init14 u14
  have a14 : u14.sp+184 = cell os.profile a.b 184 := by
    change a.initial.sp-256+184 = _
    rw [e.stack,cell,Buffers.fp,fs]; rfl
  have al14 : u14.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    exact (show u14.sp = a.b.fp os.profile from sp1) ▸ g.fp_aligned
  have ok14_0 : writes os.profile a.b (cell os.profile a.b 184) 8 :=
    .inr (g.frameWord (off := 184) (by rw [fs];decide) (by decide))
  have r14 := atInit14 e f14 e.live p14 al14
    (f14.write e _ _ (by rw [a14]; exact ok14_0))
  change Path engine os.profile a.b [⟨a.b.entry + 56,4,[(.write,u14.sp+184,8)]⟩] u14 u15 at r14
  rw [a14] at r14
  obtain ⟨f15,m15⟩ := store_at e f14 (t := u15) (w := 0) ok14_0 (by rw [← a14];rfl)
  have b16 := b15.push g (i := 184) (by rw [fs];decide) (by decide) (by simp) m15
  have p15 : u15.pc = a.b.entry + 60 := by
    change u14.pc + 4 = _
    rw [p14,BitVec.add_assoc]; rfl
  let u16 := init15 u15
  have a15 : u15.sp+192 = cell os.profile a.b 192 := by
    change a.initial.sp-256+192 = _
    rw [e.stack,cell,Buffers.fp,fs]; rfl
  have al15 : u15.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    exact (show u15.sp = a.b.fp os.profile from sp1) ▸ g.fp_aligned
  have ok15_0 : writes os.profile a.b (cell os.profile a.b 192) 8 :=
    .inr (g.frameWord (off := 192) (by rw [fs];decide) (by decide))
  have r15 := atInit15 e f15 e.live p15 al15
    (f15.write e _ _ (by rw [a15]; exact ok15_0))
  change Path engine os.profile a.b [⟨a.b.entry + 60,4,[(.write,u15.sp+192,8)]⟩] u15 u16 at r15
  rw [a15] at r15
  obtain ⟨f16,m16⟩ := store_at e f15 (t := u16) (w := 0) ok15_0 (by rw [← a15];rfl)
  have b17 := b16.push g (i := 192) (by rw [fs];decide) (by decide) (by simp) m16
  have p16 : u16.pc = a.b.entry + 64 := by
    change u15.pc + 4 = _
    rw [p15,BitVec.add_assoc]; rfl
  let u17 := init16 u16
  have a16 : u16.sp+200 = cell os.profile a.b 200 := by
    change a.initial.sp-256+200 = _
    rw [e.stack,cell,Buffers.fp,fs]; rfl
  have al16 : u16.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    exact (show u16.sp = a.b.fp os.profile from sp1) ▸ g.fp_aligned
  have ok16_0 : writes os.profile a.b (cell os.profile a.b 200) 8 :=
    .inr (g.frameWord (off := 200) (by rw [fs];decide) (by decide))
  have r16 := atInit16 e f16 e.live p16 al16
    (f16.write e _ _ (by rw [a16]; exact ok16_0))
  change Path engine os.profile a.b [⟨a.b.entry + 64,4,[(.write,u16.sp+200,8)]⟩] u16 u17 at r16
  rw [a16] at r16
  obtain ⟨f17,m17⟩ := store_at e f16 (t := u17) (w := 0) ok16_0 (by rw [← a16];rfl)
  have b18 := b17.push g (i := 200) (by rw [fs];decide) (by decide) (by simp) m17
  have p17 : u17.pc = a.b.entry + 68 := by
    change u16.pc + 4 = _
    rw [p16,BitVec.add_assoc]; rfl
  let u18 := init17 u17
  have r17 := atInit17 e f17 e.live p17
  change Path engine os.profile a.b [⟨a.b.entry + 68,4,[]⟩] u17 u18 at r17
  have f18 : Framed a u18 := f17
  have p18 : u18.pc = a.b.entry + 72 := by
    change u17.pc + 4 = _
    rw [p17,BitVec.add_assoc]; rfl
  let u19 := init18 u18
  have a18 : u18.sp+208 = cell os.profile a.b 208 := by
    change a.initial.sp-256+208 = _
    rw [e.stack,cell,Buffers.fp,fs]; rfl
  have al18 : u18.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    exact (show u18.sp = a.b.fp os.profile from sp1) ▸ g.fp_aligned
  have ok18_0 : writes os.profile a.b (cell os.profile a.b 208) 8 :=
    .inr (g.frameWord (off := 208) (by rw [fs];decide) (by decide))
  have r18 := atInit18 e f18 e.live p18 al18
    (f18.write e _ _ (by rw [a18]; exact ok18_0))
  change Path engine os.profile a.b [⟨a.b.entry + 72,4,[(.write,u18.sp+208,8)]⟩] u18 u19 at r18
  rw [a18] at r18
  obtain ⟨f19,m18⟩ := store_at e f18 (t := u19) (w := 3) ok18_0 (by rw [← a18];rfl)
  have b19 := b18.push g (i := 208) (by rw [fs];decide) (by decide) (by simp) m18
  have p19 : u19.pc = a.b.entry + 76 := by
    change u18.pc + 4 = _
    rw [p18,BitVec.add_assoc]; rfl
  let u20 := init19 u19
  have r19 := atInit19 e f19 e.live p19
  change Path engine os.profile a.b [⟨a.b.entry + 76,4,[]⟩] u19 u20 at r19
  have f20 : Framed a u20 := f19
  have p20 : u20.pc = a.b.entry + 80 := by
    change u19.pc + 4 = _
    rw [p19,BitVec.add_assoc]; rfl
  let u21 := init20 u20
  have a20 : u20.sp+216 = cell os.profile a.b 216 := by
    change a.initial.sp-256+216 = _
    rw [e.stack,cell,Buffers.fp,fs]; rfl
  have al20 : u20.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    exact (show u20.sp = a.b.fp os.profile from sp1) ▸ g.fp_aligned
  have ok20_0 : writes os.profile a.b (cell os.profile a.b 216) 8 :=
    .inr (g.frameWord (off := 216) (by rw [fs];decide) (by decide))
  have r20 := atInit20 e f20 e.live p20 al20
    (f20.write e _ _ (by rw [a20]; exact ok20_0))
  change Path engine os.profile a.b [⟨a.b.entry + 80,4,[(.write,u20.sp+216,8)]⟩] u20 u21 at r20
  rw [a20] at r20
  obtain ⟨f21,m19⟩ := store_at e f20 (t := u21) (w := 25000) ok20_0 (by rw [← a20];rfl)
  have b20 := b19.push g (i := 216) (by rw [fs];decide) (by decide) (by simp) m19
  have p21 : u21.pc = a.b.entry + 84 := by
    change u20.pc + 4 = _
    rw [p20,BitVec.add_assoc]; rfl
  let u22 := init21 u21
  have r21 := atInit21 e f21 e.live p21
  change Path engine os.profile a.b [⟨a.b.entry + 84,4,[]⟩] u21 u22 at r21
  have f22 : Framed a u22 := f21
  have p22 : u22.pc = a.b.entry + 88 := by
    change u21.pc + 4 = _
    rw [p21,BitVec.add_assoc]; rfl
  let u23 := init22 u22
  have a22 : u22.sp+224 = cell os.profile a.b 224 := by
    change a.initial.sp-256+224 = _
    rw [e.stack,cell,Buffers.fp,fs]; rfl
  have al22 : u22.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    exact (show u22.sp = a.b.fp os.profile from sp1) ▸ g.fp_aligned
  have ok22_0 : writes os.profile a.b (cell os.profile a.b 224) 8 :=
    .inr (g.frameWord (off := 224) (by rw [fs];decide) (by decide))
  have r22 := atInit22 e f22 e.live p22 al22
    (f22.write e _ _ (by rw [a22]; exact ok22_0))
  change Path engine os.profile a.b [⟨a.b.entry + 88,4,[(.write,u22.sp+224,8)]⟩] u22 u23 at r22
  rw [a22] at r22
  obtain ⟨f23,m20⟩ := store_at e f22 (t := u23) (w := 2) ok22_0 (by rw [← a22];rfl)
  have b21 := b20.push g (i := 224) (by rw [fs];decide) (by decide) (by simp) m20
  have p23 : u23.pc = a.b.entry + 92 := by
    change u22.pc + 4 = _
    rw [p22,BitVec.add_assoc]; rfl
  have tail : Path engine os.profile a.b (initLog os.profile a.b) u1 u23 :=
    r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7.append (r8.append (r9.append (r10.append (r11.append (r12.append (r13.append (r14.append (r15.append (r16.append (r17.append (r18.append (r19.append (r20.append (r21.append (r22)))))))))))))))))))))
  refine ⟨u23,.append r0 (.block tail (initScope e)),f23,b21,sp1,p23,e.connection,e.start,e.stop,rfl,e.live,rfl,rfl⟩

end Quic.TPRead.ARM64
