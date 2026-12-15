import Proofs.QuicHeapAllocX86Split

namespace Quic.HeapAlloc.X86_64
open X86 Quic.Baseline Registered
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

variable {l : Load profile} {a : Invocation} {p : Buffers} {s t : Cpu} {m : Bytes} {off : Nat}

theorem allocate (c : Context p) {start offset want used : Nat}
    (bound : want < 64) (header : fixedBytes ≤ start)
    (fits : start+offset+24 ≤ p.extent) (value : packed p m heapUsedField = used)
    (h : Hold p a (.splitting start offset want want) m s) :
    Goes p a s (.allocate (start+offset)) (.publish (start+offset+16))
      (commit p m (allocationWrites (start+offset) want used)) := by
  obtain ⟨g,pc,base,idx,ptr,req,order,power⟩ := h
  let s126 := retire p.entry s 126
  have t126 := g.tick c (off := 126) (by decide) pc
  have g126 : Good p a s126 m := g.next (off := 126) (by decide) rfl
  let s129 := retire p.entry s126 129
  have t129 := g126.tick c (off := 129) (by decide) rfl
  have g129 : Good p a s129 m := g126.next (off := 129) (by decide) rfl

  have cont : s129.rip = addr p.entry 182 := by
    change addr p.entry (if (cmp s .q s.regs.rcx s.regs.r9).flags.zf then 182 else 131) = _
    rw [checkZF,order,req,if_pos (by simp)]
  have trunc : Value.trunc .d s.regs.r9 = BitVec.ofNat 64 want := by
    rw [req,truncOrder bound]
  have addr4 : s.regs.rsi+4 = p.state + BitVec.ofNat 64 (start+offset+4) := by
    rw [ptr]; exact stateAdd _ _ _
  let s182 := retire p.entry s129 182
  have t182 := g129.tick c (off := 182) (by decide) cont
  have obs182 : observe p.entry 182 s129 = ⟨p.entry + 182,3,some (.write,p.state + BitVec.ofNat 64 (start+offset),4)⟩ := by
    rw [← ptr]; rfl
  rw [obs182] at t182
  have g182 := g129.write (t := s182) (off := 185) c .d (by decide)
    (start+offset) (want) (show (start+offset)+4 ≤ p.extent from by omega)
    (by rw [← ptr]; rw [← trunc]; rfl)
  let s185 := retire p.entry s182 185
  have t185 := g182.tick c (off := 185) (by decide) rfl
  have obs185 : observe p.entry 185 s182 = ⟨p.entry + 185,7,some (.write,p.state + BitVec.ofNat 64 (start+offset+4),4)⟩ := by
    rw [← addr4]; rfl
  rw [obs185] at t185
  have g185 := g182.write (t := s185) (off := 192) c .d (by decide)
    (start+offset+4) (0) (show (start+offset+4)+4 ≤ p.extent from by omega)
    (by rw [← addr4]; rfl)

  let mem := commit p m [⟨start+offset,4,want⟩,⟨start+offset+4,4,0⟩]
  have stable : packed p mem heapUsedField = used :=
    (usedStable p m _ want (by omega)).trans value
  have slot : s185.regs.rdi+960 = p.state+BitVec.ofNat 64 heapUsedField := by rw [g185.state]; rfl
  have room : heapUsedField+8 ≤ p.extent := by unfold heapUsedField; unfold fixedBytes at header; omega
  let s192 := retire p.entry s185 192
  have t192 := g185.tick c (off := 192) (by decide) rfl
  have g192 : Good p a s192 mem := g185.next (off := 192) (by decide) rfl
  let s199 := retire p.entry s192 199
  have t199 := g192.tick c (off := 199) (by decide) rfl
  have g199 : Good p a s199 mem := g192.next (off := 199) (by decide) rfl

  have obs192 : observe p.entry 192 s185 = ⟨p.entry+192,7,some (.read,p.state+BitVec.ofNat 64 heapUsedField,8)⟩ := by
    rw [← slot]; rfl
  rw [obs192] at t192
  have old : s192.regs.rax = BitVec.ofNat 64 used := by
    change s185.mem.readSize .q (s185.regs.rdi+960) = _
    rw [slot,g185.read c room]; exact congrArg (BitVec.ofNat 64) stable
  have total : s199.regs.rax = BitVec.ofNat 64 (used + blockBytes want) := by
    change s192.regs.rax+s.regs.r10 = _
    rw [old,power,BitVec.ofNat_add]
  let s202 := retire p.entry s199 202
  have t202 := g199.tick c (off := 202) (by decide) rfl
  have obs202 : observe p.entry 202 s199 = ⟨p.entry + 202,7,some (.write,p.state + BitVec.ofNat 64 (heapUsedField),8)⟩ := by
    rw [← slot]; rfl
  rw [obs202] at t202
  have g202 := g199.write (t := s202) (off := 209) c .q (by decide)
    (heapUsedField) (used+blockBytes want) (show (heapUsedField)+8 ≤ p.extent from room)
    (by rw [← slot]; rw [← total]; rfl)

  let out := commit p m (allocationWrites (start+offset) want used)
  let s209 := retire p.entry s202 209
  have t209 := g202.tick c (off := 209) (by decide) rfl
  have g209 : Good p a s209 out := g202.next (off := 209) (by decide) rfl
  let s212 := retire p.entry s209 212
  have t212 := g209.tick c (off := 212) (by decide) rfl
  have g212 : Good p a s212 out := g209.next (off := 212) (by decide) rfl
  let s216 := retire p.entry s212 216
  have t216 := g212.tick c (off := 216) (by decide) rfl
  have g216 : Good p a s216 out := g212.next (off := 216) (by decide) rfl

  have payload : s216.regs.rsi = BitVec.ofNat 64 (start+offset+16) := by
    change s.regs.rsi - s.regs.rdi + 16 = _
    rw [ptr,g.state,BitVec.add_comm p.state,BitVec.add_sub_cancel,BitVec.ofNat_add (n := 64) (start+offset) 16] <;> rfl
  exact ⟨s216,steps_append t126 (steps_append t129 (steps_append t182 (steps_append t185 (steps_append t192 (steps_append t199 (steps_append t202 (steps_append t209 (steps_append t212 (t216))))))))),g216,rfl,payload⟩

end Quic.HeapAlloc.X86_64
