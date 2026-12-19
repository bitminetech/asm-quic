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

theorem doPast (e : Loaded load a) {other : Bytes} {i z base v k n p d : Nat}
    (h0 : two a.b.stop (wire a) other (p+2) d) :
    Follow a (.past i z base v k n p) (.scan i z base v k n (p+4+d)) := by
  intro s state
  have p57 : At a s 235 := state.pc
  have f := state.fixed
  obtain ⟨rrsi,rr9,rr8,rrax,rrcx,rr10,rrbp⟩ : s.regs.rsi = BitVec.ofNat 64 i ∧
    s.regs.r9 = BitVec.ofNat 64 z ∧
    s.regs.r8 = BitVec.ofNat 64 base ∧
    s.regs.rax = BitVec.ofNat 64 v ∧
    s.regs.rcx = BitVec.ofNat 64 k ∧
    s.regs.r10 = BitVec.ofNat 64 n ∧
    s.regs.rbp = BitVec.ofNat 64 p := state.regs
  have boundd := h0.1
  have readd := h0.2.1
  have smalld := pair_small (wire a) (p+2)
  rw [readd] at smalld
  have ok57 : p+2 < a.b.stop := by omega
  have src57 : s.regs.rdi = a.b.packet := f.src
  have adr57 : s.regs.rdi + s.regs.rbp + 2#64 = ptr a.b (p+2) := by
    rw [src57,(show s.regs.rbp = BitVec.ofNat 64 (p) from rrbp)]
    simp only [ptr,BitVec.ofNat_add,BitVec.add_assoc]
  have r57op := site57 e p57
  let u58 := op4c0fb65c2f02 s
  have p58 : At a u58 241 := by
    refine ⟨?_,by exact p57.live,by exact Framed.extend (t := u58) p57.frame (MemoryFrame.refl _ _)⟩
    change s.rip + 6 = _
    rw [p57.pc,BitVec.add_assoc]
    rfl
  have word57 : u58.regs.r11 = ((wire a (p+2)).toBitVec.zeroExtend 64) := by
    change Value.trunc .b (s.mem.readSize .b (s.regs.rdi + s.regs.rbp + 2#64)) = _
    rw [adr57,getByte e p57.frame ok57]
  have r58op := site58 e p58
  let u59 := op49c1e308 u58
  have p59 : At a u59 245 := by
    refine ⟨?_,by exact p58.live,by exact Framed.extend (t := u59) p58.frame (MemoryFrame.refl _ _)⟩
    change u58.rip + 4 = _
    rw [p58.pc,BitVec.add_assoc]
    rfl
  have word58 : u59.regs.r11 = ((wire a (p+2)).toBitVec.zeroExtend 64) <<< 8 := by
    change u58.regs.r11 <<< 8 = _
    rw [word57]
  have ok59 : p+3 < a.b.stop := by omega
  have src59 : u59.regs.rdi = a.b.packet := f.src
  have adr59 : u59.regs.rdi + u59.regs.rbp + 3#64 = ptr a.b (p+3) := by
    rw [src59,(show u59.regs.rbp = BitVec.ofNat 64 (p) from rrbp)]
    simp only [ptr,BitVec.ofNat_add,BitVec.add_assoc]
  have r59op := site59 e p59
  let u60 := op480fb65c2f03 u59
  have p60 : At a u60 251 := by
    refine ⟨?_,by exact p59.live,by exact Framed.extend (t := u60) p59.frame (MemoryFrame.refl _ _)⟩
    change u59.rip + 6 = _
    rw [p59.pc,BitVec.add_assoc]
    rfl
  have word59 : u60.regs.rbx = ((wire a (p+3)).toBitVec.zeroExtend 64) := by
    change Value.trunc .b (u59.mem.readSize .b (u59.regs.rdi + u59.regs.rbp + 3#64)) = _
    rw [adr59,getByte e p59.frame ok59]
  have r60op := site60 e p60
  let u61 := op4901db u60
  have p61 : At a u61 254 := by
    refine ⟨?_,by exact p60.live,by exact Framed.extend (t := u61) p60.frame (MemoryFrame.refl _ _)⟩
    change u60.rip + 3 = _
    rw [p60.pc,BitVec.add_assoc]
    rfl
  have word60 : u61.regs.r11 = BitVec.ofNat 64 (d) := by
    change u60.regs.r11 + u60.regs.rbx = _
    rw [(show u60.regs.r11 = ((wire a (p+2)).toBitVec.zeroExtend 64) <<< 8 from word58),word59]
    exact (assemble (wire a) (p+2)).trans (congrArg (BitVec.ofNat 64) readd)
  have r61op := site61 e p61
  let u62 := op4c01dd u61
  have p62 : At a u62 257 := by
    refine ⟨?_,by exact p61.live,by exact Framed.extend (t := u62) p61.frame (MemoryFrame.refl _ _)⟩
    change u61.rip + 3 = _
    rw [p61.pc,BitVec.add_assoc]
    rfl
  have word61 : u62.regs.rbp = BitVec.ofNat 64 (p+d) := by
    change u61.regs.rbp + u61.regs.r11 = _
    rw [(show u61.regs.rbp = BitVec.ofNat 64 (p) from rrbp),(show u61.regs.r11 = BitVec.ofNat 64 (d) from word60)]
    simp only [BitVec.ofNat_add] <;> ac_rfl
  have r62op := site62 e p62
  let u63 := op4883c504 u62
  have p63 : At a u63 261 := by
    refine ⟨?_,by exact p62.live,by exact Framed.extend (t := u63) p62.frame (MemoryFrame.refl _ _)⟩
    change u62.rip + 4 = _
    rw [p62.pc,BitVec.add_assoc]
    rfl
  have word62 : u63.regs.rbp = BitVec.ofNat 64 (p+4+d) := by
    change u62.regs.rbp + BitVec.ofNat 64 (4) = _
    rw [(show u62.regs.rbp = BitVec.ofNat 64 (p+d) from word61)]
    simp only [BitVec.ofNat_add] <;> ac_rfl
  have r63op := site63 e p63 (by rw [p63.pc,BitVec.add_assoc,BitVec.add_assoc]; exact canonicalAt e (i := 203) (by decide))
  let u64 := opebc4 u63
  have p64 : At a u64 203 := by
    refine ⟨?_,by exact p63.live,by exact Framed.extend (t := u64) p63.frame (MemoryFrame.refl _ _)⟩
    change u63.rip+2+(-60) = _
    rw [p63.pc,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  have run := r57op.append (r58op.append (r59op.append (r60op.append (r61op.append (r62op.append (r63op))))))
  refine ⟨u64,?_,p64,⟨f.src,f.dst,f.mem,f.sp,f.other,f.r12,f.r13,f.r14,f.r15⟩,⟨rrsi,rr9,rr8,rrax,rrcx,rr10,word62⟩⟩
  simpa [Ea.addr,Ea.offset,Regs.get,Scale.toVal,Size.bytes,ptr,BitVec.ofNat_add,BitVec.add_assoc,observe,events,List.cons_append,List.nil_append,p57.pc,p58.pc,p59.pc,p60.pc,p61.pc,p62.pc,p63.pc,src57,(show s.regs.rbp = BitVec.ofNat 64 (p) from rrbp),src59,(show u59.regs.rbp = BitVec.ofNat 64 (p) from rrbp)] using run

theorem doScheme (e : Loaded load a) {other : Bytes} {z base n p u : Nat}
    (h0 : two a.b.stop (wire a) other p u) :
    Follow a (.scheme z base n p) (if u = 1027 then .found z base n else .more z base n p) := by
  intro s state
  have p92 : At a s 382 := state.pc
  have f := state.fixed
  obtain ⟨rr9,rr8,rr10,rrbp,rrax⟩ : s.regs.r9 = BitVec.ofNat 64 z ∧
    s.regs.r8 = BitVec.ofNat 64 base ∧
    s.regs.r10 = BitVec.ofNat 64 n ∧
    s.regs.rbp = BitVec.ofNat 64 p ∧
    s.regs.rax = BitVec.ofNat 64 mismatch := state.regs
  have boundu := h0.1
  have readu := h0.2.1
  have smallu := pair_small (wire a) p
  rw [readu] at smallu
  have ok92 : p < a.b.stop := by omega
  have src92 : s.regs.rdi = a.b.packet := f.src
  have adr92 : s.regs.rdi + s.regs.rbp = ptr a.b (p) := by
    rw [src92,(show s.regs.rbp = BitVec.ofNat 64 (p) from rrbp)]
    rfl
  have r92op := site92 e p92
  let u93 := op4c0fb61c2f s
  have p93 : At a u93 387 := by
    refine ⟨?_,by exact p92.live,by exact Framed.extend (t := u93) p92.frame (MemoryFrame.refl _ _)⟩
    change s.rip + 5 = _
    rw [p92.pc,BitVec.add_assoc]
    rfl
  have word92 : u93.regs.r11 = ((wire a (p)).toBitVec.zeroExtend 64) := by
    change Value.trunc .b (s.mem.readSize .b (s.regs.rdi + s.regs.rbp)) = _
    rw [adr92,getByte e p92.frame ok92]
  have r93op := site93 e p93
  let u94 := op49c1e308 u93
  have p94 : At a u94 391 := by
    refine ⟨?_,by exact p93.live,by exact Framed.extend (t := u94) p93.frame (MemoryFrame.refl _ _)⟩
    change u93.rip + 4 = _
    rw [p93.pc,BitVec.add_assoc]
    rfl
  have word93 : u94.regs.r11 = ((wire a (p)).toBitVec.zeroExtend 64) <<< 8 := by
    change u93.regs.r11 <<< 8 = _
    rw [word92]
  have ok94 : p+1 < a.b.stop := by omega
  have src94 : u94.regs.rdi = a.b.packet := f.src
  have adr94 : u94.regs.rdi + u94.regs.rbp + 1#64 = ptr a.b (p+1) := by
    rw [src94,(show u94.regs.rbp = BitVec.ofNat 64 (p) from rrbp)]
    simp only [ptr,BitVec.ofNat_add,BitVec.add_assoc]
  have r94op := site94 e p94
  let u95 := op480fb65c2f01 u94
  have p95 : At a u95 397 := by
    refine ⟨?_,by exact p94.live,by exact Framed.extend (t := u95) p94.frame (MemoryFrame.refl _ _)⟩
    change u94.rip + 6 = _
    rw [p94.pc,BitVec.add_assoc]
    rfl
  have word94 : u95.regs.rbx = ((wire a (p+1)).toBitVec.zeroExtend 64) := by
    change Value.trunc .b (u94.mem.readSize .b (u94.regs.rdi + u94.regs.rbp + 1#64)) = _
    rw [adr94,getByte e p94.frame ok94]
  have r95op := site95 e p95
  let u96 := op4901db u95
  have p96 : At a u96 400 := by
    refine ⟨?_,by exact p95.live,by exact Framed.extend (t := u96) p95.frame (MemoryFrame.refl _ _)⟩
    change u95.rip + 3 = _
    rw [p95.pc,BitVec.add_assoc]
    rfl
  have word95 : u96.regs.r11 = BitVec.ofNat 64 (u) := by
    change u95.regs.r11 + u95.regs.rbx = _
    rw [(show u95.regs.r11 = ((wire a (p)).toBitVec.zeroExtend 64) <<< 8 from word93),word94]
    exact (assemble (wire a) (p)).trans (congrArg (BitVec.ofNat 64) readu)
  have r96op := site96 e p96
  let u97 := op4981fb03040000 u96
  have p97 : At a u97 407 := by
    refine ⟨?_,by exact p96.live,by exact Framed.extend (t := u97) p96.frame (MemoryFrame.refl _ _)⟩
    change u96.rip + 7 = _
    rw [p96.pc,BitVec.add_assoc]
    rfl
  have r97op := site97 e p97
  have run := r92op.append (r93op.append (r94op.append (r95op.append (r96op.append (r97op)))))
  have bit : Cc.e.eval u97.flags = decide (u = 1027) := by
    change Cc.e.eval (Flags.sub .q (u96.regs.r11) (BitVec.ofNat 64 (1027)) u96.flags) = _
    rw [eqCompare,(show u96.regs.r11 = BitVec.ofNat 64 (u) from word95)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,same]
    rw [value (by omega),value (by omega)]
  let t := {u97 with rip := (buffers a).entry + BitVec.ofNat 64 (if u = 1027 then 420 else 409)}
  have eq : op740b u97 = t := by
    unfold op740b t
    rw [bit,p97.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 407 + 2+(11) =
        a.b.entry + BitVec.ofNat 64 420 := by rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    simp only [dst,Cpu.setRipChecked,canonicalAt e (i := 420) (by decide),if_true]
    by_cases b : u = 1027 <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,?_⟩
  · simpa [Ea.addr,Ea.offset,Regs.get,Scale.toVal,Size.bytes,ptr,BitVec.ofNat_add,BitVec.add_assoc,observe,events,List.cons_append,List.nil_append,p92.pc,p93.pc,p94.pc,p95.pc,p96.pc,p97.pc,src92,(show s.regs.rbp = BitVec.ofNat 64 (p) from rrbp),src94,(show u94.regs.rbp = BitVec.ofNat 64 (p) from rrbp)] using run
  by_cases b : u = 1027
  · rw [if_pos b]
    refine ⟨⟨?_,p97.live,by exact Framed.extend (t := t) p97.frame (MemoryFrame.refl _ _)⟩,⟨f.src,f.dst,f.mem,f.sp,f.other,f.r12,f.r13,f.r14,f.r15⟩,⟨rr9,rr8,rr10⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if u = 1027 then 420 else 409) = _
    rw [if_pos b]
    rfl
  · rw [if_neg b]
    refine ⟨⟨?_,p97.live,by exact Framed.extend (t := t) p97.frame (MemoryFrame.refl _ _)⟩,⟨f.src,f.dst,f.mem,f.sp,f.other,f.r12,f.r13,f.r14,f.r15⟩,⟨rr9,rr8,rr10,rrbp,rrax⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if u = 1027 then 420 else 409) = _
    rw [if_neg b]
    rfl

end Quic.OnCR.X86_64
