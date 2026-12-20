import Proofs.QuicOnClientHelloARM64Init
import Proofs.QuicOnClientHelloInstalled

namespace Quic.OnClientHello.ARM64
open Quic.Baseline Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

def saved (s : Arm64.State) : List (Nat × Address) :=
  [(152,reg s 28),(144,reg s 27),(136,reg s 26),(128,reg s 25),(120,reg s 24),(112,reg s 23),(104,reg s 22),(96,reg s 21),(88,reg s 20),(80,reg s 19),(72,reg s 30),(64,reg s 29)]

def initialSlots (s : Arm64.State) : List (Nat × Address) :=
  saved s

def initLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry + 4,4,[]⟩,
   ⟨b.entry + 8,4,[(.write,cell p b 80,16)]⟩,
   ⟨b.entry + 12,4,[(.write,cell p b 96,16)]⟩,
   ⟨b.entry + 16,4,[(.write,cell p b 112,16)]⟩,
   ⟨b.entry + 20,4,[(.write,cell p b 128,16)]⟩,
   ⟨b.entry + 24,4,[(.write,cell p b 144,16)]⟩,
   ⟨b.entry + 28,4,[]⟩,
   ⟨b.entry + 32,4,[]⟩,
   ⟨b.entry + 36,4,[]⟩]

theorem initScope (e : Loaded l a) : Scoped os.profile a.b (initLog os.profile a.b) := by
  have g := e.geometry
  have fs : frame os.profile = 160 := by cases os <;> rfl
  unfold initLog
  refine Scoped.cons (g.observed (d := 4) (w := 4) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 8) (w := 4) (by rw [size os];decide) (by decide) (singleAccess
    (x := (.write,cell os.profile a.b 80,16))
    (show writes os.profile a.b (cell os.profile a.b 80) 16 from
      .inr (.inl (g.frameWord (off := 80) (by rw [fs];decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 12) (w := 4) (by rw [size os];decide) (by decide) (singleAccess
    (x := (.write,cell os.profile a.b 96,16))
    (show writes os.profile a.b (cell os.profile a.b 96) 16 from
      .inr (.inl (g.frameWord (off := 96) (by rw [fs];decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 16) (w := 4) (by rw [size os];decide) (by decide) (singleAccess
    (x := (.write,cell os.profile a.b 112,16))
    (show writes os.profile a.b (cell os.profile a.b 112) 16 from
      .inr (.inl (g.frameWord (off := 112) (by rw [fs];decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 20) (w := 4) (by rw [size os];decide) (by decide) (singleAccess
    (x := (.write,cell os.profile a.b 128,16))
    (show writes os.profile a.b (cell os.profile a.b 128) 16 from
      .inr (.inl (g.frameWord (off := 128) (by rw [fs];decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 24) (w := 4) (by rw [size os];decide) (by decide) (singleAccess
    (x := (.write,cell os.profile a.b 144,16))
    (show writes os.profile a.b (cell os.profile a.b 144) 16 from
      .inr (.inl (g.frameWord (off := 144) (by rw [fs];decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 28) (w := 4) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 32) (w := 4) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 36) (w := 4) (by rw [size os];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem prologue (e : Loaded l a) (c : Children Arm64.State) :
    ∃ t, Route engine os.profile a.b c
      (.step (firstEvent a.b) :: (initLog os.profile a.b).map Observation.step) a.initial t ∧
    Framed a t ∧ Installed os.profile a.b (bytes a.initial.mem) (bytes t.mem) (initialSlots a.initial) ∧
    t.sp = a.b.fp os.profile ∧ t.pc = a.b.entry + 40 ∧
    reg t 19 = a.b.connection ∧ reg t 0 = a.b.start ∧ reg t 1 = a.b.stop ∧ reg t 22 = a.b.stop ∧
    reg t 28 = a.b.work ∧ reg t 20 = a.b.tls ∧ reg t 27 = a.b.stateBase ∧ reg t 23 = 0 ∧ t.status = .Running ∧
    t.vregs = a.initial.vregs ∧ reg t 18 = reg a.initial 18 := by
  let u1 := opa9ba7bfd a.initial
  have g := e.geometry
  have fs : frame os.profile = 160 := by cases os <;> rfl
  have b0 := Installed.start os.profile a.b (bytes a.initial.mem)
  obtain ⟨r0,f1,sp1,p1,m0⟩ := beginFrame e c
  change Framed a u1 at f1
  change u1.pc = a.b.entry + 4 at p1
  let mid := Quic.StreamFree.Registered.written (bytes a.initial.mem)
    (a.b.fp os.profile + 64) (reg a.initial 29)
  have z0 : a.b.fp os.profile + 64 = cell os.profile a.b 64 := rfl
  have z1 : a.b.fp os.profile + 64 + 8 = cell os.profile a.b 72 := by unfold cell; bv_omega
  have b1 := b0.push g (i := 64) (w := reg a.initial 29) (u := mid)
    (by rw [fs];decide) (by decide) (by simp) (by rw [← z0])
  have b2 := b1.push g (i := 72) (w := reg a.initial 30) (u := bytes u1.mem)
    (by rw [fs];decide) (by decide) (by simp) (by rw [← z1]; exact m0)
  let u2 := init1 u1
  have r1 := atInit1 e f1 e.live p1
  change Path engine os.profile a.b [⟨a.b.entry + 4,4,[]⟩] u1 u2 at r1
  have f2 : Framed a u2 := f1
  have p2 : u2.pc = a.b.entry + 8 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := init2 u2
  have a2 : u2.sp+16 = cell os.profile a.b 80 := by
    change a.initial.sp-96+16 = _
    rw [e.stack,cell,Buffers.fp,fs]; bv_omega
  have al2 : u2.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    change (a.initial.sp-96).toNat % 16 = 0
    rw [e.stack,BitVec.toNat_sub,show (96 : BitVec 64).toNat = 96 by decide]
    have h : a.b.sp.toNat % 16 = 0 := g.stackAlign.trans (by cases os <;> rfl)
    omega
  have h2 : u2.sp+16+8 = cell os.profile a.b 88 := by
    rw [a2,cell,cell,BitVec.add_assoc]; rfl
  have ok2_0 : writes os.profile a.b (cell os.profile a.b 80) 8 :=
    .inr (.inl (g.frameWord (off := 80) (by rw [fs];decide) (by decide)))
  have ok2_1 : writes os.profile a.b (cell os.profile a.b 88) 8 :=
    .inr (.inl (g.frameWord (off := 88) (by rw [fs];decide) (by decide)))
  have r2 := atInit2 e f2 e.live p2 al2
    (f2.write e _ _ (by rw [a2]; exact ok2_0))
    (f2.write e _ _ (by rw [h2]; exact ok2_1))
  change Path engine os.profile a.b [⟨a.b.entry + 8,4,[(.write,u2.sp+16,16)]⟩] u2 u3 at r2
  rw [a2] at r2
  let mid2 := {u2 with mem := u2.mem.write64 (cell os.profile a.b 80) (reg a.initial 19)}
  obtain ⟨midF2,m2⟩ := store_at e f2 (t := mid2) (w := reg a.initial 19) ok2_0 rfl
  have b3 := b2.push g (i := 80) (by rw [fs];decide) (by decide) (by simp) m2
  obtain ⟨f3,m3⟩ := store_at e midF2 (t := u3) (w := reg a.initial 20) ok2_1 (by dsimp only [mid2];rw [← a2,← h2];rfl)
  have b4 := b3.push g (i := 88) (by rw [fs];decide) (by decide) (by simp) m3
  have p3 : u3.pc = a.b.entry + 12 := by
    change u2.pc + 4 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := init3 u3
  have a3 : u3.sp+32 = cell os.profile a.b 96 := by
    change a.initial.sp-96+32 = _
    rw [e.stack,cell,Buffers.fp,fs]; bv_omega
  have al3 : u3.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    change (a.initial.sp-96).toNat % 16 = 0
    rw [e.stack,BitVec.toNat_sub,show (96 : BitVec 64).toNat = 96 by decide]
    have h : a.b.sp.toNat % 16 = 0 := g.stackAlign.trans (by cases os <;> rfl)
    omega
  have h3 : u3.sp+32+8 = cell os.profile a.b 104 := by
    rw [a3,cell,cell,BitVec.add_assoc]; rfl
  have ok3_0 : writes os.profile a.b (cell os.profile a.b 96) 8 :=
    .inr (.inl (g.frameWord (off := 96) (by rw [fs];decide) (by decide)))
  have ok3_1 : writes os.profile a.b (cell os.profile a.b 104) 8 :=
    .inr (.inl (g.frameWord (off := 104) (by rw [fs];decide) (by decide)))
  have r3 := atInit3 e f3 e.live p3 al3
    (f3.write e _ _ (by rw [a3]; exact ok3_0))
    (f3.write e _ _ (by rw [h3]; exact ok3_1))
  change Path engine os.profile a.b [⟨a.b.entry + 12,4,[(.write,u3.sp+32,16)]⟩] u3 u4 at r3
  rw [a3] at r3
  let mid3 := {u3 with mem := u3.mem.write64 (cell os.profile a.b 96) (reg a.initial 21)}
  obtain ⟨midF3,m4⟩ := store_at e f3 (t := mid3) (w := reg a.initial 21) ok3_0 rfl
  have b5 := b4.push g (i := 96) (by rw [fs];decide) (by decide) (by simp) m4
  obtain ⟨f4,m5⟩ := store_at e midF3 (t := u4) (w := reg a.initial 22) ok3_1 (by dsimp only [mid3];rw [← a3,← h3];rfl)
  have b6 := b5.push g (i := 104) (by rw [fs];decide) (by decide) (by simp) m5
  have p4 : u4.pc = a.b.entry + 16 := by
    change u3.pc + 4 = _
    rw [p3,BitVec.add_assoc]; rfl
  let u5 := init4 u4
  have a4 : u4.sp+48 = cell os.profile a.b 112 := by
    change a.initial.sp-96+48 = _
    rw [e.stack,cell,Buffers.fp,fs]; bv_omega
  have al4 : u4.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    change (a.initial.sp-96).toNat % 16 = 0
    rw [e.stack,BitVec.toNat_sub,show (96 : BitVec 64).toNat = 96 by decide]
    have h : a.b.sp.toNat % 16 = 0 := g.stackAlign.trans (by cases os <;> rfl)
    omega
  have h4 : u4.sp+48+8 = cell os.profile a.b 120 := by
    rw [a4,cell,cell,BitVec.add_assoc]; rfl
  have ok4_0 : writes os.profile a.b (cell os.profile a.b 112) 8 :=
    .inr (.inl (g.frameWord (off := 112) (by rw [fs];decide) (by decide)))
  have ok4_1 : writes os.profile a.b (cell os.profile a.b 120) 8 :=
    .inr (.inl (g.frameWord (off := 120) (by rw [fs];decide) (by decide)))
  have r4 := atInit4 e f4 e.live p4 al4
    (f4.write e _ _ (by rw [a4]; exact ok4_0))
    (f4.write e _ _ (by rw [h4]; exact ok4_1))
  change Path engine os.profile a.b [⟨a.b.entry + 16,4,[(.write,u4.sp+48,16)]⟩] u4 u5 at r4
  rw [a4] at r4
  let mid4 := {u4 with mem := u4.mem.write64 (cell os.profile a.b 112) (reg a.initial 23)}
  obtain ⟨midF4,m6⟩ := store_at e f4 (t := mid4) (w := reg a.initial 23) ok4_0 rfl
  have b7 := b6.push g (i := 112) (by rw [fs];decide) (by decide) (by simp) m6
  obtain ⟨f5,m7⟩ := store_at e midF4 (t := u5) (w := reg a.initial 24) ok4_1 (by dsimp only [mid4];rw [← a4,← h4];rfl)
  have b8 := b7.push g (i := 120) (by rw [fs];decide) (by decide) (by simp) m7
  have p5 : u5.pc = a.b.entry + 20 := by
    change u4.pc + 4 = _
    rw [p4,BitVec.add_assoc]; rfl
  let u6 := init5 u5
  have a5 : u5.sp+64 = cell os.profile a.b 128 := by
    change a.initial.sp-96+64 = _
    rw [e.stack,cell,Buffers.fp,fs]; bv_omega
  have al5 : u5.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    change (a.initial.sp-96).toNat % 16 = 0
    rw [e.stack,BitVec.toNat_sub,show (96 : BitVec 64).toNat = 96 by decide]
    have h : a.b.sp.toNat % 16 = 0 := g.stackAlign.trans (by cases os <;> rfl)
    omega
  have h5 : u5.sp+64+8 = cell os.profile a.b 136 := by
    rw [a5,cell,cell,BitVec.add_assoc]; rfl
  have ok5_0 : writes os.profile a.b (cell os.profile a.b 128) 8 :=
    .inr (.inl (g.frameWord (off := 128) (by rw [fs];decide) (by decide)))
  have ok5_1 : writes os.profile a.b (cell os.profile a.b 136) 8 :=
    .inr (.inl (g.frameWord (off := 136) (by rw [fs];decide) (by decide)))
  have r5 := atInit5 e f5 e.live p5 al5
    (f5.write e _ _ (by rw [a5]; exact ok5_0))
    (f5.write e _ _ (by rw [h5]; exact ok5_1))
  change Path engine os.profile a.b [⟨a.b.entry + 20,4,[(.write,u5.sp+64,16)]⟩] u5 u6 at r5
  rw [a5] at r5
  let mid5 := {u5 with mem := u5.mem.write64 (cell os.profile a.b 128) (reg a.initial 25)}
  obtain ⟨midF5,m8⟩ := store_at e f5 (t := mid5) (w := reg a.initial 25) ok5_0 rfl
  have b9 := b8.push g (i := 128) (by rw [fs];decide) (by decide) (by simp) m8
  obtain ⟨f6,m9⟩ := store_at e midF5 (t := u6) (w := reg a.initial 26) ok5_1 (by dsimp only [mid5];rw [← a5,← h5];rfl)
  have b10 := b9.push g (i := 136) (by rw [fs];decide) (by decide) (by simp) m9
  have p6 : u6.pc = a.b.entry + 24 := by
    change u5.pc + 4 = _
    rw [p5,BitVec.add_assoc]; rfl
  let u7 := init6 u6
  have a6 : u6.sp+80 = cell os.profile a.b 144 := by
    change a.initial.sp-96+80 = _
    rw [e.stack,cell,Buffers.fp,fs]; bv_omega
  have al6 : u6.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    change (a.initial.sp-96).toNat % 16 = 0
    rw [e.stack,BitVec.toNat_sub,show (96 : BitVec 64).toNat = 96 by decide]
    have h : a.b.sp.toNat % 16 = 0 := g.stackAlign.trans (by cases os <;> rfl)
    omega
  have h6 : u6.sp+80+8 = cell os.profile a.b 152 := by
    rw [a6,cell,cell,BitVec.add_assoc]; rfl
  have ok6_0 : writes os.profile a.b (cell os.profile a.b 144) 8 :=
    .inr (.inl (g.frameWord (off := 144) (by rw [fs];decide) (by decide)))
  have ok6_1 : writes os.profile a.b (cell os.profile a.b 152) 8 :=
    .inr (.inl (g.frameWord (off := 152) (by rw [fs];decide) (by decide)))
  have r6 := atInit6 e f6 e.live p6 al6
    (f6.write e _ _ (by rw [a6]; exact ok6_0))
    (f6.write e _ _ (by rw [h6]; exact ok6_1))
  change Path engine os.profile a.b [⟨a.b.entry + 24,4,[(.write,u6.sp+80,16)]⟩] u6 u7 at r6
  rw [a6] at r6
  let mid6 := {u6 with mem := u6.mem.write64 (cell os.profile a.b 144) (reg a.initial 27)}
  obtain ⟨midF6,m10⟩ := store_at e f6 (t := mid6) (w := reg a.initial 27) ok6_0 rfl
  have b11 := b10.push g (i := 144) (by rw [fs];decide) (by decide) (by simp) m10
  obtain ⟨f7,m11⟩ := store_at e midF6 (t := u7) (w := reg a.initial 28) ok6_1 (by dsimp only [mid6];rw [← a6,← h6];rfl)
  have b12 := b11.push g (i := 152) (by rw [fs];decide) (by decide) (by simp) m11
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
  have tail : Path engine os.profile a.b (initLog os.profile a.b) u1 u10 :=
    r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7.append (r8.append r9)))))))
  have done : u10.sp = a.b.fp os.profile := by
    change a.initial.sp - 96 - 64 = _
    rw [e.stack,Buffers.fp,fs]
    bv_omega
  exact ⟨u10,.append r0 (.block tail (initScope e)),f10,b12,done,p10,
    e.connection,e.start,e.stop,e.stop,e.work,e.tls,e.stateBase,rfl,e.live,rfl,rfl⟩

end Quic.OnClientHello.ARM64
