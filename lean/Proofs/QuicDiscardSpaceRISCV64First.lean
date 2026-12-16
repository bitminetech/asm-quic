import Proofs.QuicDiscardSpaceRISCV64Spill
import Proofs.QuicDiscardSpaceGeometry

noncomputable section
namespace Quic.DiscardSpace.Machine.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


def Scratch (s : RAMMachine) : Prop :=
  ∀ r ∈ [.x12, .x13, .x14, .x15, .x16, .x17, .x18, .x21, .x22, .x23, .x24, .x8, .x9, .x19, .x20, .x26, .x27], (s.regs.get? r).isSome

theorem Scratch.putReg (h : Scratch s) (r : Register) (v : RegisterType r) :
    Scratch (put s r v) := by
  intro q member
  by_cases test : q = r
  · subst q
    rw [read_put];rfl
  · rw [read_put_other _ _ _ _ test]
    exact h q member

theorem Scratch.regStep {base : Address} {off n : Nat} {v : Address} (h : Scratch s) :
    Scratch (regStep base off s n v) :=
  ((h.putReg _ _).putReg _ _).putReg _ _

theorem Scratch.storeStep {base dest : Address} {off w : Nat} {v : BitVec (8*w)} (h : Scratch s) :
    Scratch (storeStep base off s dest w v) := by
  unfold Quic.DiscardSpace.Machine.RISCV64.storeStep
  apply Scratch.putReg
  intro q member
  rw [patch_regs]
  exact h.putReg .nextPC _ q member

theorem Scratch.jumpStep {base dest : Address} {off : Nat} (h : Scratch s) :
    Scratch (jumpStep base off s dest) := ((h.putReg _ _).putReg _ _).putReg _ _

theorem Scratch.skipStep {base : Address} {off : Nat} (h : Scratch s) :
    Scratch (skipStep base off s) := (h.putReg _ _).putReg _ _

theorem HasWord.revalue {n : Nat} {v w : Address} (h : HasWord s n v)
    (eq : v = w) : HasWord s n w := eq ▸ h

structure Bank (a : Invocation) (s : RAMMachine) : Prop where
  scratch : Scratch s
  sp : HasWord s 2 (frame (buffers a))
  r1 : HasWord s 1 (reg a.initial .x1)
  r8 : HasWord s 8 (reg a.initial .x8)
  r9 : HasWord s 9 (reg a.initial .x9)
  r18 : HasWord s 18 (reg a.initial .x18)
  r19 : HasWord s 19 (reg a.initial .x19)
  r20 : HasWord s 20 (reg a.initial .x20)
  r21 : HasWord s 21 (reg a.initial .x21)
  r22 : HasWord s 22 (reg a.initial .x22)
  r23 : HasWord s 23 (reg a.initial .x23)
  r24 : HasWord s 24 (reg a.initial .x24)
  r25 : HasWord s 25 (reg a.initial .x25)
  r26 : HasWord s 26 (reg a.initial .x26)
  r27 : HasWord s 27 (reg a.initial .x27)
  r10 : HasWord s 10 (reg a.initial .x10)
  r11 : HasWord s 11 (reg a.initial .x11)

theorem buffer_entry (e : Loaded l a) : (buffers a).entry = l.actualEntry := by
  change a.caller.actualEntry = _
  rw [e.caller]

theorem buffer_return (e : Loaded l a) : (buffers a).ret = continuation l := by
  change reg a.initial .x1 = _
  rw [reg,e.returning]; rfl

theorem Bank.store {off w : Nat} {b dest : Address} {data : BitVec (8*w)} (h : Bank a s) :
    Bank a (storeStep b off s dest w data) :=
  ⟨h.scratch.storeStep,
   store_keeps h.sp (by decide) (by decide),
   store_keeps h.r1 (by decide) (by decide),
   store_keeps h.r8 (by decide) (by decide),
   store_keeps h.r9 (by decide) (by decide),
   store_keeps h.r18 (by decide) (by decide),
   store_keeps h.r19 (by decide) (by decide),
   store_keeps h.r20 (by decide) (by decide),
   store_keeps h.r21 (by decide) (by decide),
   store_keeps h.r22 (by decide) (by decide),
   store_keeps h.r23 (by decide) (by decide),
   store_keeps h.r24 (by decide) (by decide),
   store_keeps h.r25 (by decide) (by decide),
   store_keeps h.r26 (by decide) (by decide),
   store_keeps h.r27 (by decide) (by decide),
   store_keeps h.r10 (by decide) (by decide),
   store_keeps h.r11 (by decide) (by decide)⟩

theorem save_one (e : Loaded l a) {off src d : Nat} {m : Bytes}
    (h : At (a := a) l s off) (bank : Bank a s) (mem : bytes a s = m)
    (site : off ∈ rvSites) (known : ReadableReg src) (v : Address) (hv : HasWord s src v)
    (fit : d+8 ≤ 128) (align : d%8 = 0)
    (imm : BitVec 12) (enc : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) =
      .STORE (imm,r (BitVec.ofNat 5 src),r 2,8))
    (eq : sign_extend (m := 64) imm = BitVec.ofNat 64 d)
    (offsets : off = 2 ∧ d = 0 ∨ off = 4 ∧ d = 8 ∨ off = 6 ∧ d = 16 ∨
        off = 8 ∧ d = 24 ∨ off = 10 ∧ d = 32 ∨ off = 12 ∧ d = 40 ∨ off = 14 ∧ d = 48 ∨
        off = 16 ∧ d = 56 ∨ off = 18 ∧ d = 64 ∨ off = 20 ∧ d = 72 ∨
        off = 22 ∧ d = 80 ∨ off = 24 ∧ d = 88 ∨ off = 26 ∧ d = 96) :
    let p := buffers a
    ∃ t, Steps l.actualEntry [event p off [(.write,slot p d,8)]] s t ∧
      At (a := a) l t (off + instructionWidth off) ∧ Bank a t ∧
      bytes a t = written m (slot p d) v := by
  let p := buffers a
  have scope := (stackScope e d fit align).2
  have step := one_store8 (base := 2) e h site (by decide) known (frame p) v
    (slot p d) bank.sp hv imm enc (by rw [eq]; rfl) scope scope.2.1
  have pc : p.entry = l.actualEntry := buffer_entry e
  have sp : reg s .x2 = frame p := by
    have atSP : s.regs.get? .x2 = some (frame p) := bank.sp
    rw [reg,atSP]; rfl
  have obs : observe (address l.actualEntry off) off s = event p off [(.write,slot p d,8)] := by
    unfold event
    rw [pc]
    have cases := offsets
    rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [observe,sp,slot]
  obtain ⟨ran,next⟩ := step
  rw [obs] at ran
  exact ⟨_,ran,next,bank.store,storeBytes e (stackFit e.geometry fit).2.2 scope off v mem⟩

def firstTrace (p : Buffers) :=
  [event p 0,
   event p 2 [(.write,slot p 0,8)],
   event p 4 [(.write,slot p 8,8)],
   event p 6 [(.write,slot p 16,8)],
   event p 8 [(.write,slot p 24,8)],
   event p 10 [(.write,slot p 32,8)],
   event p 12 [(.write,slot p 40,8)],
   event p 14 [(.write,slot p 48,8)],
   event p 16 [(.write,slot p 56,8)],
   event p 18 [(.write,slot p 64,8)],
   event p 20 [(.write,slot p 72,8)],
   event p 22 [(.write,slot p 80,8)],
   event p 24 [(.write,slot p 88,8)],
   event p 26 [(.write,slot p 96,8)]]

theorem first_run (e : Loaded l a) (present : Scratch a.initial) :
    let p := buffers a
    ∃ u, Steps l.actualEntry (firstTrace p) a.initial u ∧ At (a := a) l u 28 ∧
      Bank a u ∧ bytes a u = save p a.initial (bytes a a.initial) := by
  let p := buffers a
  have h : At (a := a) l a.initial 0 := ⟨by simpa [address] using e.pc,CallFrame.start _⟩
  have sp : HasWord a.initial 2 p.sp := mapReg _ .x2 (e.registers _ (by simp))
  obtain ⟨s0,r0,pc0,b0,m0⟩ : ∃ u, Steps l.actualEntry [event p 0] a.initial u ∧
      At (a := a) l u 2 ∧ Bank a u ∧ bytes a u = bytes a a.initial := by
    obtain ⟨path,pc⟩ := one_addi (src := 2) (dst := 2) e h (by decide) (by decide)
      (by decide) p.sp sp (-128) rfl
    have obs : observe (address l.actualEntry 0) 0 a.initial = event p 0 := by
      unfold event; rw [show p.entry = l.actualEntry from buffer_entry e]; rfl
    rw [obs] at path
    refine ⟨_,path,pc,?_,rfl⟩
    constructor
    · exact present.regStep
    · have adj : p.sp + sign_extend (m := 64) (-128 : BitVec 12) = frame p := by
        rw [frame,BitVec.sub_eq_add_neg]; rfl
      rw [show frame (buffers a) = p.sp + sign_extend (m := 64) (-128 : BitVec 12) from adj.symm]
      exact word_set (by decide) _
    · apply regStep_keeps _ (by decide) (by decide) (by decide)
      exact mapReg _ .x1 (by rw [e.returning]; rfl)
    · apply regStep_keeps _ (by decide) (by decide) (by decide)
      exact mapReg _ .x8 (e.registers _ (by simp))
    · apply regStep_keeps _ (by decide) (by decide) (by decide)
      exact mapReg _ .x9 (e.registers _ (by simp))
    · apply regStep_keeps _ (by decide) (by decide) (by decide)
      exact mapReg _ .x18 (e.registers _ (by simp))
    · apply regStep_keeps _ (by decide) (by decide) (by decide)
      exact mapReg _ .x19 (e.registers _ (by simp))
    · apply regStep_keeps _ (by decide) (by decide) (by decide)
      exact mapReg _ .x20 (e.registers _ (by simp))
    · apply regStep_keeps _ (by decide) (by decide) (by decide)
      exact mapReg _ .x21 (e.registers _ (by simp))
    · apply regStep_keeps _ (by decide) (by decide) (by decide)
      exact mapReg _ .x22 (e.registers _ (by simp))
    · apply regStep_keeps _ (by decide) (by decide) (by decide)
      exact mapReg _ .x23 (e.registers _ (by simp))
    · apply regStep_keeps _ (by decide) (by decide) (by decide)
      exact mapReg _ .x24 (e.registers _ (by simp))
    · apply regStep_keeps _ (by decide) (by decide) (by decide)
      exact mapReg _ .x25 (e.registers _ (by simp))
    · apply regStep_keeps _ (by decide) (by decide) (by decide)
      exact mapReg _ .x26 (e.registers _ (by simp))
    · apply regStep_keeps _ (by decide) (by decide) (by decide)
      exact mapReg _ .x27 (e.registers _ (by simp))
    · apply regStep_keeps _ (by decide) (by decide) (by decide)
      exact mapReg _ .x10 (e.registers _ (by simp))
    · apply regStep_keeps _ (by decide) (by decide) (by decide)
      exact mapReg _ .x11 (e.registers _ (by simp))
  obtain ⟨s1,r1,pc1,b1,m1⟩ := save_one (src := 1) (d := 0) e pc0 b0 m0
    (by decide) (by decide) _ b0.r1 (by decide) (by decide) 0 rfl rfl (by decide)
  obtain ⟨s2,r2,pc2,b2,m2⟩ := save_one (src := 8) (d := 8) e pc1 b1 m1
    (by decide) (by decide) _ b1.r8 (by decide) (by decide) 8 rfl rfl (by decide)
  obtain ⟨s3,r3,pc3,b3,m3⟩ := save_one (src := 9) (d := 16) e pc2 b2 m2
    (by decide) (by decide) _ b2.r9 (by decide) (by decide) 16 rfl rfl (by decide)
  obtain ⟨s4,r4,pc4,b4,m4⟩ := save_one (src := 18) (d := 24) e pc3 b3 m3
    (by decide) (by decide) _ b3.r18 (by decide) (by decide) 24 rfl rfl (by decide)
  obtain ⟨s5,r5,pc5,b5,m5⟩ := save_one (src := 19) (d := 32) e pc4 b4 m4
    (by decide) (by decide) _ b4.r19 (by decide) (by decide) 32 rfl rfl (by decide)
  obtain ⟨s6,r6,pc6,b6,m6⟩ := save_one (src := 20) (d := 40) e pc5 b5 m5
    (by decide) (by decide) _ b5.r20 (by decide) (by decide) 40 rfl rfl (by decide)
  obtain ⟨s7,r7,pc7,b7,m7⟩ := save_one (src := 21) (d := 48) e pc6 b6 m6
    (by decide) (by decide) _ b6.r21 (by decide) (by decide) 48 rfl rfl (by decide)
  obtain ⟨s8,r8,pc8,b8,m8⟩ := save_one (src := 22) (d := 56) e pc7 b7 m7
    (by decide) (by decide) _ b7.r22 (by decide) (by decide) 56 rfl rfl (by decide)
  obtain ⟨s9,r9,pc9,b9,m9⟩ := save_one (src := 23) (d := 64) e pc8 b8 m8
    (by decide) (by decide) _ b8.r23 (by decide) (by decide) 64 rfl rfl (by decide)
  obtain ⟨s10,r10,pc10,b10,m10⟩ := save_one (src := 24) (d := 72) e pc9 b9 m9
    (by decide) (by decide) _ b9.r24 (by decide) (by decide) 72 rfl rfl (by decide)
  obtain ⟨s11,r11,pc11,b11,m11⟩ := save_one (src := 25) (d := 80) e pc10 b10 m10
    (by decide) (by decide) _ b10.r25 (by decide) (by decide) 80 rfl rfl (by decide)
  obtain ⟨s12,r12,pc12,b12,m12⟩ := save_one (src := 26) (d := 88) e pc11 b11 m11
    (by decide) (by decide) _ b11.r26 (by decide) (by decide) 88 rfl rfl (by decide)
  obtain ⟨s13,r13,pc13,b13,m13⟩ := save_one (src := 27) (d := 96) e pc12 b12 m12
    (by decide) (by decide) _ b12.r27 (by decide) (by decide) 96 rfl rfl (by decide)
  exact ⟨_,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7.append (r8.append (r9.append (r10.append (r11.append (r12.append (r13))))))))))))),pc13,b13,m13⟩

end Quic.DiscardSpace.Machine.RISCV64
