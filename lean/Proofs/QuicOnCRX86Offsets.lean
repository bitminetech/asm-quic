import Proofs.QuicOnCRX86Events
namespace Quic.OnCR.X86_64

open X86
open Quic.Baseline Quic.OnCR.Registered
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}



open Quic.DerTime.X86_64 (different unsignedGE unsignedHi)

set_option linter.unusedVariables false

theorem doSize (e : Loaded load a) {c v : Nat}
    (h0 : a.b.first ≤ 131072)
    (h1 : a.b.stop ≤ 131072)
    (h2 : c ≤ 131072) :
    Follow a (.size c v) (if a.b.stop < a.b.first+1+c+2 then .reject else .length (a.b.first+1+c) (a.b.first+1+c+2) v) := by
  intro s state
  have p11 : At a s 43 := state.pc
  have f := state.fixed
  obtain ⟨rr11,rrax,rr9,rrsi⟩ : s.regs.r11 = BitVec.ofNat 64 c ∧
    s.regs.rax = BitVec.ofNat 64 v ∧
    s.regs.r9 = BitVec.ofNat 64 a.b.stop ∧
    s.regs.rsi = BitVec.ofNat 64 a.b.first := state.regs
  have r11op := site11 e p11
  let u12 := op4c01de s
  have p12 : At a u12 46 := by
    refine ⟨?_,by exact p11.live,by exact Framed.extend (t := u12) p11.frame (MemoryFrame.refl _ _)⟩
    change s.rip + 3 = _
    rw [p11.pc,BitVec.add_assoc]
    rfl
  have word11 : u12.regs.rsi = BitVec.ofNat 64 (a.b.first+c) := by
    change s.regs.rsi + s.regs.r11 = _
    rw [(show s.regs.rsi = BitVec.ofNat 64 (a.b.first) from rrsi),(show s.regs.r11 = BitVec.ofNat 64 (c) from rr11)]
    simp only [BitVec.ofNat_add] <;> ac_rfl
  have r12op := site12 e p12
  let u13 := op4883c601 u12
  have p13 : At a u13 50 := by
    refine ⟨?_,by exact p12.live,by exact Framed.extend (t := u13) p12.frame (MemoryFrame.refl _ _)⟩
    change u12.rip + 4 = _
    rw [p12.pc,BitVec.add_assoc]
    rfl
  have word12 : u13.regs.rsi = BitVec.ofNat 64 (a.b.first+1+c) := by
    change u12.regs.rsi + BitVec.ofNat 64 (1) = _
    rw [(show u12.regs.rsi = BitVec.ofNat 64 (a.b.first+c) from word11)]
    simp only [BitVec.ofNat_add] <;> ac_rfl
  have r13op := site13 e p13
  let u14 := op4989f0 u13
  have p14 : At a u14 53 := by
    refine ⟨?_,by exact p13.live,by exact Framed.extend (t := u14) p13.frame (MemoryFrame.refl _ _)⟩
    change u13.rip + 3 = _
    rw [p13.pc,BitVec.add_assoc]
    rfl
  have r14op := site14 e p14
  let u15 := op4983c002 u14
  have p15 : At a u15 57 := by
    refine ⟨?_,by exact p14.live,by exact Framed.extend (t := u15) p14.frame (MemoryFrame.refl _ _)⟩
    change u14.rip + 4 = _
    rw [p14.pc,BitVec.add_assoc]
    rfl
  have word14 : u15.regs.r8 = BitVec.ofNat 64 (a.b.first+1+c+2) := by
    change u14.regs.r8 + BitVec.ofNat 64 (2) = _
    rw [(show u14.regs.r8 = BitVec.ofNat 64 (a.b.first+1+c) from word12)]
    simp only [BitVec.ofNat_add] <;> ac_rfl
  have r15op := site15 e p15
  let u16 := op4d39c8 u15
  have p16 : At a u16 60 := by
    refine ⟨?_,by exact p15.live,by exact Framed.extend (t := u16) p15.frame (MemoryFrame.refl _ _)⟩
    change u15.rip + 3 = _
    rw [p15.pc,BitVec.add_assoc]
    rfl
  have r16op := site16 e p16
  have run := r11op.append (r12op.append (r13op.append (r14op.append (r15op.append (r16op)))))
  have bit : Cc.a.eval u16.flags = decide (a.b.stop < a.b.first+1+c+2) := by
    change Cc.a.eval (Flags.sub .q (u15.regs.r8) (u15.regs.r9) u15.flags) = _
    rw [unsignedHi,(show u15.regs.r8 = BitVec.ofNat 64 (a.b.first+1+c+2) from word14),(show u15.regs.r9 = BitVec.ofNat 64 (a.b.stop) from rr9)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rw [value (by omega),value (by omega)]
  let t := {u16 with rip := (buffers a).entry + BitVec.ofNat 64 (if a.b.stop < a.b.first+1+c+2 then 450 else 66)}
  have eq : op0f8780010000 u16 = t := by
    unfold op0f8780010000 t
    rw [bit,p16.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 60 + 6+(384) =
        a.b.entry + BitVec.ofNat 64 450 := by rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    simp only [dst,Cpu.setRipChecked,canonicalAt e (i := 450) (by decide),if_true]
    by_cases b : a.b.stop < a.b.first+1+c+2 <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,?_⟩
  · simpa only [observe,events,List.cons_append,List.nil_append,p11.pc,p12.pc,p13.pc,p14.pc,p15.pc,p16.pc] using run
  by_cases b : a.b.stop < a.b.first+1+c+2
  · rw [if_pos b]
    refine ⟨⟨?_,p16.live,p16.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.other,f.r12,f.r13,f.r14,f.r15⟩,trivial⟩
    change (buffers a).entry + BitVec.ofNat 64 (if a.b.stop < a.b.first+1+c+2 then 450 else 66) = _
    rw [if_pos b]
    rfl
  · rw [if_neg b]
    refine ⟨⟨?_,p16.live,p16.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.other,f.r12,f.r13,f.r14,f.r15⟩,⟨word12,word14,rrax,rr9⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if a.b.stop < a.b.first+1+c+2 then 450 else 66) = _
    rw [if_neg b]
    rfl

theorem doTest (e : Loaded load a) {i z base v : Nat}
    (h0 : i ≤ 131072)
    (h1 : z ≤ 131072) :
    Follow a (.test i z base v) (if z < i+4 then .reject else .field i z base v) := by
  intro s state
  have p31 : At a s 123 := state.pc
  have f := state.fixed
  obtain ⟨rrsi,rr9,rr8,rrax⟩ : s.regs.rsi = BitVec.ofNat 64 i ∧
    s.regs.r9 = BitVec.ofNat 64 z ∧
    s.regs.r8 = BitVec.ofNat 64 base ∧
    s.regs.rax = BitVec.ofNat 64 v := state.regs
  have r31op := site31 e p31
  let u32 := op4989f2 s
  have p32 : At a u32 126 := by
    refine ⟨?_,by exact p31.live,by exact Framed.extend (t := u32) p31.frame (MemoryFrame.refl _ _)⟩
    change s.rip + 3 = _
    rw [p31.pc,BitVec.add_assoc]
    rfl
  have r32op := site32 e p32
  let u33 := op4983c204 u32
  have p33 : At a u33 130 := by
    refine ⟨?_,by exact p32.live,by exact Framed.extend (t := u33) p32.frame (MemoryFrame.refl _ _)⟩
    change u32.rip + 4 = _
    rw [p32.pc,BitVec.add_assoc]
    rfl
  have word32 : u33.regs.r10 = BitVec.ofNat 64 (i+4) := by
    change u32.regs.r10 + BitVec.ofNat 64 (4) = _
    rw [(show u32.regs.r10 = BitVec.ofNat 64 (i) from rrsi)]
    simp only [BitVec.ofNat_add] <;> ac_rfl
  have r33op := site33 e p33
  let u34 := op4d39ca u33
  have p34 : At a u34 133 := by
    refine ⟨?_,by exact p33.live,by exact Framed.extend (t := u34) p33.frame (MemoryFrame.refl _ _)⟩
    change u33.rip + 3 = _
    rw [p33.pc,BitVec.add_assoc]
    rfl
  have r34op := site34 e p34
  have run := r31op.append (r32op.append (r33op.append (r34op)))
  have bit : Cc.a.eval u34.flags = decide (z < i+4) := by
    change Cc.a.eval (Flags.sub .q (u33.regs.r10) (u33.regs.r9) u33.flags) = _
    rw [unsignedHi,(show u33.regs.r10 = BitVec.ofNat 64 (i+4) from word32),(show u33.regs.r9 = BitVec.ofNat 64 (z) from rr9)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rw [value (by omega),value (by omega)]
  let t := {u34 with rip := (buffers a).entry + BitVec.ofNat 64 (if z < i+4 then 450 else 139)}
  have eq : op0f8737010000 u34 = t := by
    unfold op0f8737010000 t
    rw [bit,p34.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 133 + 6+(311) =
        a.b.entry + BitVec.ofNat 64 450 := by rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    simp only [dst,Cpu.setRipChecked,canonicalAt e (i := 450) (by decide),if_true]
    by_cases b : z < i+4 <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,?_⟩
  · simpa only [observe,events,List.cons_append,List.nil_append,p31.pc,p32.pc,p33.pc,p34.pc] using run
  by_cases b : z < i+4
  · rw [if_pos b]
    refine ⟨⟨?_,p34.live,p34.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.other,f.r12,f.r13,f.r14,f.r15⟩,trivial⟩
    change (buffers a).entry + BitVec.ofNat 64 (if z < i+4 then 450 else 139) = _
    rw [if_pos b]
    rfl
  · rw [if_neg b]
    refine ⟨⟨?_,p34.live,p34.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.other,f.r12,f.r13,f.r14,f.r15⟩,⟨rrsi,rr9,rr8,rrax,word32⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if z < i+4 then 450 else 139) = _
    rw [if_neg b]
    rfl

theorem doSig (e : Loaded load a) {i z base n : Nat}
    (h0 : i ≤ 131072)
    (h1 : n ≤ 131072) :
    Follow a (.sig i z base n) (if n < i+8 then .next z base malformed n else .sigLen i z base n) := by
  intro s state
  have p75 : At a s 313 := state.pc
  have f := state.fixed
  obtain ⟨rrsi,rr9,rr8,rr10⟩ : s.regs.rsi = BitVec.ofNat 64 i ∧
    s.regs.r9 = BitVec.ofNat 64 z ∧
    s.regs.r8 = BitVec.ofNat 64 base ∧
    s.regs.r10 = BitVec.ofNat 64 n := state.regs
  have r75op := site75 e p75
  let u76 := op48c7c032010000 s
  have p76 : At a u76 320 := by
    refine ⟨?_,by exact p75.live,by exact Framed.extend (t := u76) p75.frame (MemoryFrame.refl _ _)⟩
    change s.rip + 7 = _
    rw [p75.pc,BitVec.add_assoc]
    rfl
  have r76op := site76 e p76
  let u77 := op4889f5 u76
  have p77 : At a u77 323 := by
    refine ⟨?_,by exact p76.live,by exact Framed.extend (t := u77) p76.frame (MemoryFrame.refl _ _)⟩
    change u76.rip + 3 = _
    rw [p76.pc,BitVec.add_assoc]
    rfl
  have r77op := site77 e p77
  let u78 := op4883c508 u77
  have p78 : At a u78 327 := by
    refine ⟨?_,by exact p77.live,by exact Framed.extend (t := u78) p77.frame (MemoryFrame.refl _ _)⟩
    change u77.rip + 4 = _
    rw [p77.pc,BitVec.add_assoc]
    rfl
  have word77 : u78.regs.rbp = BitVec.ofNat 64 (i+8) := by
    change u77.regs.rbp + BitVec.ofNat 64 (8) = _
    rw [(show u77.regs.rbp = BitVec.ofNat 64 (i) from rrsi)]
    simp only [BitVec.ofNat_add] <;> ac_rfl
  have r78op := site78 e p78
  let u79 := op4c39d5 u78
  have p79 : At a u79 330 := by
    refine ⟨?_,by exact p78.live,by exact Framed.extend (t := u79) p78.frame (MemoryFrame.refl _ _)⟩
    change u78.rip + 3 = _
    rw [p78.pc,BitVec.add_assoc]
    rfl
  have r79op := site79 e p79
  have run := r75op.append (r76op.append (r77op.append (r78op.append (r79op))))
  have bit : Cc.a.eval u79.flags = decide (n < i+8) := by
    change Cc.a.eval (Flags.sub .q (u78.regs.rbp) (u78.regs.r10) u78.flags) = _
    rw [unsignedHi,(show u78.regs.rbp = BitVec.ofNat 64 (i+8) from word77),(show u78.regs.r10 = BitVec.ofNat 64 (n) from rr10)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rw [value (by omega),value (by omega)]
  let t := {u79 with rip := (buffers a).entry + BitVec.ofNat 64 (if n < i+8 then 436 else 332)}
  have eq : op7768 u79 = t := by
    unfold op7768 t
    rw [bit,p79.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 330 + 2+(104) =
        a.b.entry + BitVec.ofNat 64 436 := by rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    simp only [dst,Cpu.setRipChecked,canonicalAt e (i := 436) (by decide),if_true]
    by_cases b : n < i+8 <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,?_⟩
  · simpa only [observe,events,List.cons_append,List.nil_append,p75.pc,p76.pc,p77.pc,p78.pc,p79.pc] using run
  by_cases b : n < i+8
  · rw [if_pos b]
    refine ⟨⟨?_,p79.live,p79.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.other,f.r12,f.r13,f.r14,f.r15⟩,⟨rr9,rr8,rfl,rr10⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if n < i+8 then 436 else 332) = _
    rw [if_pos b]
    rfl
  · rw [if_neg b]
    refine ⟨⟨?_,p79.live,p79.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.other,f.r12,f.r13,f.r14,f.r15⟩,⟨rrsi,rr9,rr8,rr10,rfl⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if n < i+8 then 436 else 332) = _
    rw [if_neg b]
    rfl

theorem doSigCheck (e : Loaded load a) {i z base n h : Nat}
    (h0 : i ≤ 131072)
    (h1 : n ≤ 131072)
    (h2 : h ≤ 131072) :
    Follow a (.sigCheck i z base n h) (if i+6+h ≠ n then .next z base malformed n else .miss z base n (i+6)) := by
  intro s state
  have p86 : At a s 360 := state.pc
  have f := state.fixed
  obtain ⟨rrsi,rr9,rr8,rr10,rr11,rrax⟩ : s.regs.rsi = BitVec.ofNat 64 i ∧
    s.regs.r9 = BitVec.ofNat 64 z ∧
    s.regs.r8 = BitVec.ofNat 64 base ∧
    s.regs.r10 = BitVec.ofNat 64 n ∧
    s.regs.r11 = BitVec.ofNat 64 h ∧
    s.regs.rax = BitVec.ofNat 64 malformed := state.regs
  have r86op := site86 e p86
  let u87 := op4889f5 s
  have p87 : At a u87 363 := by
    refine ⟨?_,by exact p86.live,by exact Framed.extend (t := u87) p86.frame (MemoryFrame.refl _ _)⟩
    change s.rip + 3 = _
    rw [p86.pc,BitVec.add_assoc]
    rfl
  have r87op := site87 e p87
  let u88 := op4883c506 u87
  have p88 : At a u88 367 := by
    refine ⟨?_,by exact p87.live,by exact Framed.extend (t := u88) p87.frame (MemoryFrame.refl _ _)⟩
    change u87.rip + 4 = _
    rw [p87.pc,BitVec.add_assoc]
    rfl
  have word87 : u88.regs.rbp = BitVec.ofNat 64 (i+6) := by
    change u87.regs.rbp + BitVec.ofNat 64 (6) = _
    rw [(show u87.regs.rbp = BitVec.ofNat 64 (i) from rrsi)]
    simp only [BitVec.ofNat_add] <;> ac_rfl
  have r88op := site88 e p88
  let u89 := op4901eb u88
  have p89 : At a u89 370 := by
    refine ⟨?_,by exact p88.live,by exact Framed.extend (t := u89) p88.frame (MemoryFrame.refl _ _)⟩
    change u88.rip + 3 = _
    rw [p88.pc,BitVec.add_assoc]
    rfl
  have word88 : u89.regs.r11 = BitVec.ofNat 64 (i+6+h) := by
    change u88.regs.r11 + u88.regs.rbp = _
    rw [(show u88.regs.r11 = BitVec.ofNat 64 (h) from rr11),(show u88.regs.rbp = BitVec.ofNat 64 (i+6) from word87)]
    simp only [BitVec.ofNat_add] <;> ac_rfl
  have r89op := site89 e p89
  let u90 := op4d39d3 u89
  have p90 : At a u90 373 := by
    refine ⟨?_,by exact p89.live,by exact Framed.extend (t := u90) p89.frame (MemoryFrame.refl _ _)⟩
    change u89.rip + 3 = _
    rw [p89.pc,BitVec.add_assoc]
    rfl
  have r90op := site90 e p90
  have run := r86op.append (r87op.append (r88op.append (r89op.append (r90op))))
  have bit : Cc.ne.eval u90.flags = decide (i+6+h ≠ n) := by
    change Cc.ne.eval (Flags.sub .q (u89.regs.r11) (u89.regs.r10) u89.flags) = _
    rw [different,(show u89.regs.r11 = BitVec.ofNat 64 (i+6+h) from word88),(show u89.regs.r10 = BitVec.ofNat 64 (n) from rr10)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,ne_eq,same]
    rw [value (by omega),value (by omega)]
  let t := {u90 with rip := (buffers a).entry + BitVec.ofNat 64 (if i+6+h ≠ n then 436 else 375)}
  have eq : op753d u90 = t := by
    unfold op753d t
    rw [bit,p90.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 373 + 2+(61) =
        a.b.entry + BitVec.ofNat 64 436 := by rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    simp only [dst,Cpu.setRipChecked,canonicalAt e (i := 436) (by decide),if_true]
    by_cases b : i+6+h ≠ n <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,?_⟩
  · simpa only [observe,events,List.cons_append,List.nil_append,p86.pc,p87.pc,p88.pc,p89.pc,p90.pc] using run
  by_cases b : i+6+h ≠ n
  · rw [if_pos b]
    refine ⟨⟨?_,p90.live,p90.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.other,f.r12,f.r13,f.r14,f.r15⟩,⟨rr9,rr8,rrax,rr10⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if i+6+h ≠ n then 436 else 375) = _
    rw [if_pos b]
    rfl
  · rw [if_neg b]
    refine ⟨⟨?_,p90.live,p90.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.other,f.r12,f.r13,f.r14,f.r15⟩,⟨rr9,rr8,rr10,word87⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if i+6+h ≠ n then 436 else 375) = _
    rw [if_neg b]
    rfl

theorem doMore (e : Loaded load a) {z base n p : Nat}
    (h0 : p ≤ 131072)
    (h1 : n ≤ 131072) :
    Follow a (.more z base n p) (if p+2 ≠ n then .scheme z base n (p+2) else .last z base n) := by
  intro s state
  have p98 : At a s 409 := state.pc
  have f := state.fixed
  obtain ⟨rr9,rr8,rr10,rrbp,rrax⟩ : s.regs.r9 = BitVec.ofNat 64 z ∧
    s.regs.r8 = BitVec.ofNat 64 base ∧
    s.regs.r10 = BitVec.ofNat 64 n ∧
    s.regs.rbp = BitVec.ofNat 64 p ∧
    s.regs.rax = BitVec.ofNat 64 mismatch := state.regs
  have r98op := site98 e p98
  let u99 := op4883c502 s
  have p99 : At a u99 413 := by
    refine ⟨?_,by exact p98.live,by exact Framed.extend (t := u99) p98.frame (MemoryFrame.refl _ _)⟩
    change s.rip + 4 = _
    rw [p98.pc,BitVec.add_assoc]
    rfl
  have word98 : u99.regs.rbp = BitVec.ofNat 64 (p+2) := by
    change s.regs.rbp + BitVec.ofNat 64 (2) = _
    rw [(show s.regs.rbp = BitVec.ofNat 64 (p) from rrbp)]
    simp only [BitVec.ofNat_add] <;> ac_rfl
  have r99op := site99 e p99
  let u100 := op4c39d5 u99
  have p100 : At a u100 416 := by
    refine ⟨?_,by exact p99.live,by exact Framed.extend (t := u100) p99.frame (MemoryFrame.refl _ _)⟩
    change u99.rip + 3 = _
    rw [p99.pc,BitVec.add_assoc]
    rfl
  have r100op := site100 e p100
  have run := r98op.append (r99op.append (r100op))
  have bit : Cc.ne.eval u100.flags = decide (p+2 ≠ n) := by
    change Cc.ne.eval (Flags.sub .q (u99.regs.rbp) (u99.regs.r10) u99.flags) = _
    rw [different,(show u99.regs.rbp = BitVec.ofNat 64 (p+2) from word98),(show u99.regs.r10 = BitVec.ofNat 64 (n) from rr10)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,ne_eq,same]
    rw [value (by omega),value (by omega)]
  let t := {u100 with rip := (buffers a).entry + BitVec.ofNat 64 (if p+2 ≠ n then 382 else 418)}
  have eq : op75dc u100 = t := by
    unfold op75dc t
    rw [bit,p100.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 416 + 2+(-36) =
        a.b.entry + BitVec.ofNat 64 382 := by rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    simp only [dst,Cpu.setRipChecked,canonicalAt e (i := 382) (by decide),if_true]
    by_cases b : p+2 ≠ n <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,?_⟩
  · simpa only [observe,events,List.cons_append,List.nil_append,p98.pc,p99.pc,p100.pc] using run
  by_cases b : p+2 ≠ n
  · rw [if_pos b]
    refine ⟨⟨?_,p100.live,p100.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.other,f.r12,f.r13,f.r14,f.r15⟩,⟨rr9,rr8,rr10,word98,rrax⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if p+2 ≠ n then 382 else 418) = _
    rw [if_pos b]
    rfl
  · rw [if_neg b]
    refine ⟨⟨?_,p100.live,p100.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.other,f.r12,f.r13,f.r14,f.r15⟩,⟨rr9,rr8,rr10,rrax⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if p+2 ≠ n then 382 else 418) = _
    rw [if_neg b]
    rfl

end Quic.OnCR.X86_64
