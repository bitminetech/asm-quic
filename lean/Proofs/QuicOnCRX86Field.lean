import Proofs.QuicOnCRX86Events
namespace Quic.OnCR.X86_64

open X86
open Quic.Baseline Quic.OnCR.Registered
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 10500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}



open Quic.DerTime.X86_64 (different unsignedGE unsignedHi)

set_option linter.unusedVariables false

theorem doField (e : Loaded load a) {other : Bytes} {i z base v k d : Nat}
    (h0 : i ≤ 131072)
    (h1 : z ≤ 131072)
    (h2 : two a.b.stop (wire a) other i k)
    (h3 : two a.b.stop (wire a) other (i+2) d) :
    Follow a (.field i z base v) (if z < i+4+d then .reject else .skip i z base v k (i+4+d)) := by
  intro s state
  have p35 : At a s 139 := state.pc
  have f := state.fixed
  obtain ⟨rrsi,rr9,rr8,rrax,rr10⟩ : s.regs.rsi = BitVec.ofNat 64 i ∧
    s.regs.r9 = BitVec.ofNat 64 z ∧
    s.regs.r8 = BitVec.ofNat 64 base ∧
    s.regs.rax = BitVec.ofNat 64 v ∧
    s.regs.r10 = BitVec.ofNat 64 (i+4) := state.regs
  have boundk := h2.1
  have readk := h2.2.1
  have smallk := pair_small (wire a) i
  rw [readk] at smallk
  have boundd := h3.1
  have readd := h3.2.1
  have smalld := pair_small (wire a) (i+2)
  rw [readd] at smalld
  have ok35 : i < a.b.stop := by omega
  have src35 : s.regs.rdi = a.b.packet := f.src
  have adr35 : s.regs.rdi + s.regs.rsi = ptr a.b (i) := by
    rw [src35,(show s.regs.rsi = BitVec.ofNat 64 (i) from rrsi)]
    rfl
  have r35op := site35 e p35
  let u36 := op480fb60c37 s
  have p36 : At a u36 144 := by
    refine ⟨?_,by exact p35.live,by exact Framed.extend (t := u36) p35.frame (MemoryFrame.refl _ _)⟩
    change s.rip + 5 = _
    rw [p35.pc,BitVec.add_assoc]
    rfl
  have word35 : u36.regs.rcx = ((wire a (i)).toBitVec.zeroExtend 64) := by
    change Value.trunc .b (s.mem.readSize .b (s.regs.rdi + s.regs.rsi)) = _
    rw [adr35,getByte e p35.frame ok35]
  have r36op := site36 e p36
  let u37 := op48c1e108 u36
  have p37 : At a u37 148 := by
    refine ⟨?_,by exact p36.live,by exact Framed.extend (t := u37) p36.frame (MemoryFrame.refl _ _)⟩
    change u36.rip + 4 = _
    rw [p36.pc,BitVec.add_assoc]
    rfl
  have word36 : u37.regs.rcx = ((wire a (i)).toBitVec.zeroExtend 64) <<< 8 := by
    change u36.regs.rcx <<< 8 = _
    rw [word35]
  have ok37 : i+1 < a.b.stop := by omega
  have src37 : u37.regs.rdi = a.b.packet := f.src
  have adr37 : u37.regs.rdi + u37.regs.rsi + 1#64 = ptr a.b (i+1) := by
    rw [src37,(show u37.regs.rsi = BitVec.ofNat 64 (i) from rrsi)]
    simp only [ptr,BitVec.ofNat_add,BitVec.add_assoc]
  have r37op := site37 e p37
  let u38 := op480fb65c3701 u37
  have p38 : At a u38 154 := by
    refine ⟨?_,by exact p37.live,by exact Framed.extend (t := u38) p37.frame (MemoryFrame.refl _ _)⟩
    change u37.rip + 6 = _
    rw [p37.pc,BitVec.add_assoc]
    rfl
  have word37 : u38.regs.rbx = ((wire a (i+1)).toBitVec.zeroExtend 64) := by
    change Value.trunc .b (u37.mem.readSize .b (u37.regs.rdi + u37.regs.rsi + 1#64)) = _
    rw [adr37,getByte e p37.frame ok37]
  have r38op := site38 e p38
  let u39 := op4801d9 u38
  have p39 : At a u39 157 := by
    refine ⟨?_,by exact p38.live,by exact Framed.extend (t := u39) p38.frame (MemoryFrame.refl _ _)⟩
    change u38.rip + 3 = _
    rw [p38.pc,BitVec.add_assoc]
    rfl
  have word38 : u39.regs.rcx = BitVec.ofNat 64 (k) := by
    change u38.regs.rcx + u38.regs.rbx = _
    rw [(show u38.regs.rcx = ((wire a (i)).toBitVec.zeroExtend 64) <<< 8 from word36),word37]
    exact (assemble (wire a) (i)).trans (congrArg (BitVec.ofNat 64) readk)
  have ok39 : i+2 < a.b.stop := by omega
  have src39 : u39.regs.rdi = a.b.packet := f.src
  have adr39 : u39.regs.rdi + u39.regs.rsi + 2#64 = ptr a.b (i+2) := by
    rw [src39,(show u39.regs.rsi = BitVec.ofNat 64 (i) from rrsi)]
    simp only [ptr,BitVec.ofNat_add,BitVec.add_assoc]
  have r39op := site39 e p39
  let u40 := op4c0fb65c3702 u39
  have p40 : At a u40 163 := by
    refine ⟨?_,by exact p39.live,by exact Framed.extend (t := u40) p39.frame (MemoryFrame.refl _ _)⟩
    change u39.rip + 6 = _
    rw [p39.pc,BitVec.add_assoc]
    rfl
  have word39 : u40.regs.r11 = ((wire a (i+2)).toBitVec.zeroExtend 64) := by
    change Value.trunc .b (u39.mem.readSize .b (u39.regs.rdi + u39.regs.rsi + 2#64)) = _
    rw [adr39,getByte e p39.frame ok39]
  have r40op := site40 e p40
  let u41 := op49c1e308 u40
  have p41 : At a u41 167 := by
    refine ⟨?_,by exact p40.live,by exact Framed.extend (t := u41) p40.frame (MemoryFrame.refl _ _)⟩
    change u40.rip + 4 = _
    rw [p40.pc,BitVec.add_assoc]
    rfl
  have word40 : u41.regs.r11 = ((wire a (i+2)).toBitVec.zeroExtend 64) <<< 8 := by
    change u40.regs.r11 <<< 8 = _
    rw [word39]
  have ok41 : i+3 < a.b.stop := by omega
  have src41 : u41.regs.rdi = a.b.packet := f.src
  have adr41 : u41.regs.rdi + u41.regs.rsi + 3#64 = ptr a.b (i+3) := by
    rw [src41,(show u41.regs.rsi = BitVec.ofNat 64 (i) from rrsi)]
    simp only [ptr,BitVec.ofNat_add,BitVec.add_assoc]
  have r41op := site41 e p41
  let u42 := op480fb65c3703 u41
  have p42 : At a u42 173 := by
    refine ⟨?_,by exact p41.live,by exact Framed.extend (t := u42) p41.frame (MemoryFrame.refl _ _)⟩
    change u41.rip + 6 = _
    rw [p41.pc,BitVec.add_assoc]
    rfl
  have word41 : u42.regs.rbx = ((wire a (i+3)).toBitVec.zeroExtend 64) := by
    change Value.trunc .b (u41.mem.readSize .b (u41.regs.rdi + u41.regs.rsi + 3#64)) = _
    rw [adr41,getByte e p41.frame ok41]
  have r42op := site42 e p42
  let u43 := op4901db u42
  have p43 : At a u43 176 := by
    refine ⟨?_,by exact p42.live,by exact Framed.extend (t := u43) p42.frame (MemoryFrame.refl _ _)⟩
    change u42.rip + 3 = _
    rw [p42.pc,BitVec.add_assoc]
    rfl
  have word42 : u43.regs.r11 = BitVec.ofNat 64 (d) := by
    change u42.regs.r11 + u42.regs.rbx = _
    rw [(show u42.regs.r11 = ((wire a (i+2)).toBitVec.zeroExtend 64) <<< 8 from word40),word41]
    exact (assemble (wire a) (i+2)).trans (congrArg (BitVec.ofNat 64) readd)
  have r43op := site43 e p43
  let u44 := op4d01da u43
  have p44 : At a u44 179 := by
    refine ⟨?_,by exact p43.live,by exact Framed.extend (t := u44) p43.frame (MemoryFrame.refl _ _)⟩
    change u43.rip + 3 = _
    rw [p43.pc,BitVec.add_assoc]
    rfl
  have word43 : u44.regs.r10 = BitVec.ofNat 64 (i+4+d) := by
    change u43.regs.r10 + u43.regs.r11 = _
    rw [(show u43.regs.r10 = BitVec.ofNat 64 ((i+4)) from rr10),(show u43.regs.r11 = BitVec.ofNat 64 (d) from word42)]
    simp only [BitVec.ofNat_add] <;> ac_rfl
  have r44op := site44 e p44
  let u45 := op4d39ca u44
  have p45 : At a u45 182 := by
    refine ⟨?_,by exact p44.live,by exact Framed.extend (t := u45) p44.frame (MemoryFrame.refl _ _)⟩
    change u44.rip + 3 = _
    rw [p44.pc,BitVec.add_assoc]
    rfl
  have r45op := site45 e p45
  have run := r35op.append (r36op.append (r37op.append (r38op.append (r39op.append (r40op.append (r41op.append (r42op.append (r43op.append (r44op.append (r45op))))))))))
  have bit : Cc.a.eval u45.flags = decide (z < i+4+d) := by
    change Cc.a.eval (Flags.sub .q (u44.regs.r10) (u44.regs.r9) u44.flags) = _
    rw [unsignedHi,(show u44.regs.r10 = BitVec.ofNat 64 (i+4+d) from word43),(show u44.regs.r9 = BitVec.ofNat 64 (z) from rr9)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rw [value (by omega),value (by omega)]
  let t := {u45 with rip := (buffers a).entry + BitVec.ofNat 64 (if z < i+4+d then 450 else 188)}
  have eq : op0f8706010000 u45 = t := by
    unfold op0f8706010000 t
    rw [bit,p45.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 182 + 6+(262) =
        a.b.entry + BitVec.ofNat 64 450 := by rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    simp only [dst,Cpu.setRipChecked,canonicalAt e (i := 450) (by decide),if_true]
    by_cases b : z < i+4+d <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,?_⟩
  · simpa [Ea.addr,Ea.offset,Regs.get,Scale.toVal,Size.bytes,ptr,BitVec.ofNat_add,BitVec.add_assoc,observe,events,List.cons_append,List.nil_append,p35.pc,p36.pc,p37.pc,p38.pc,p39.pc,p40.pc,p41.pc,p42.pc,p43.pc,p44.pc,p45.pc,src35,(show s.regs.rsi = BitVec.ofNat 64 (i) from rrsi),src37,(show u37.regs.rsi = BitVec.ofNat 64 (i) from rrsi),src39,(show u39.regs.rsi = BitVec.ofNat 64 (i) from rrsi),src41,(show u41.regs.rsi = BitVec.ofNat 64 (i) from rrsi)] using run
  by_cases b : z < i+4+d
  · rw [if_pos b]
    refine ⟨⟨?_,p45.live,by exact Framed.extend (t := t) p45.frame (MemoryFrame.refl _ _)⟩,⟨f.src,f.dst,f.mem,f.sp,f.other,f.r12,f.r13,f.r14,f.r15⟩,trivial⟩
    change (buffers a).entry + BitVec.ofNat 64 (if z < i+4+d then 450 else 188) = _
    rw [if_pos b]
    rfl
  · rw [if_neg b]
    refine ⟨⟨?_,p45.live,by exact Framed.extend (t := t) p45.frame (MemoryFrame.refl _ _)⟩,⟨f.src,f.dst,f.mem,f.sp,f.other,f.r12,f.r13,f.r14,f.r15⟩,⟨rrsi,rr9,rr8,rrax,word38,word43⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if z < i+4+d then 450 else 188) = _
    rw [if_neg b]
    rfl

end Quic.OnCR.X86_64
