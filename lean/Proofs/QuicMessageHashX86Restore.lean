import Proofs.QuicMessageHashX86Write

namespace Quic.MessageHash.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {link : LinkProfile} {base : Val} {s t u : Cpu} {a : Val}

theorem dec139 : decode ((x86Image.drop 139).take (width 139)) = some ⟨.pop .q (.reg .r15), 2⟩ := by
  rw [show ((x86Image.drop 139).take (width 139)) = [0x41,0x5f] by decide +kernel]
  rfl

theorem dec141 : decode ((x86Image.drop 141).take (width 141)) = some ⟨.pop .q (.reg .r14), 2⟩ := by
  rw [show ((x86Image.drop 141).take (width 141)) = [0x41,0x5e] by decide +kernel]
  rfl

theorem dec143 : decode ((x86Image.drop 143).take (width 143)) = some ⟨.pop .q (.reg .r13), 2⟩ := by
  rw [show ((x86Image.drop 143).take (width 143)) = [0x41,0x5d] by decide +kernel]
  rfl

theorem dec145 : decode ((x86Image.drop 145).take (width 145)) = some ⟨.pop .q (.reg .r12), 2⟩ := by
  rw [show ((x86Image.drop 145).take (width 145)) = [0x41,0x5c] by decide +kernel]
  rfl

theorem dec147 : decode ((x86Image.drop 147).take (width 147)) = some ⟨.pop .q (.reg .rbp), 1⟩ := by
  rw [show ((x86Image.drop 147).take (width 147)) = [0x5d] by decide +kernel]
  rfl

theorem dec148 : decode ((x86Image.drop 148).take (width 148)) = some ⟨.pop .q (.reg .rbx), 1⟩ := by
  rw [show ((x86Image.drop 148).take (width 148)) = [0x5b] by decide +kernel]
  rfl

theorem dec149 : decode ((x86Image.drop 149).take (width 149)) = some ⟨.ret, 1⟩ := by
  rw [show ((x86Image.drop 149).take (width 149)) = [0xc3] by decide +kernel]
  rfl


def popLog (base sp : Val) : List Event :=
  [⟨base+135,4,[]⟩,
   ⟨base+139,2,[(.read,sp-48,8)]⟩,
   ⟨base+141,2,[(.read,sp-40,8)]⟩,
   ⟨base+143,2,[(.read,sp-32,8)]⟩,
   ⟨base+145,2,[(.read,sp-24,8)]⟩,
   ⟨base+147,1,[(.read,sp-16,8)]⟩,
   ⟨base+148,1,[(.read,sp-8,8)]⟩,
   ⟨base+149,1,[(.read,sp,8)]⟩]

theorem restorePath (e : Entry link base s) (h : Written base s t) :
    ∃ v, Path base t (popLog base s.regs.rsp) v ∧ v.mem = t.mem ∧
      v.regs.rsp = s.regs.rsp + 8 ∧ v.rip = returnPC s ∧ v.ms = none ∧
      nonvolatile v = nonvolatile s := by
  have first := single135 (s:=t) h.code h.pc h.live
  let t0 := op135 t
  have sp0 : t0.regs.rsp = s.regs.rsp - 48 := by
    change t.regs.rsp + 56 = _
    rw [h.sp,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
  have pc0 : t0.rip = base+139 := by
    change t.rip+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  let t1 := {t0 with regs := {t0.regs with rsp := s.regs.rsp - 40, r15 := s.regs.r15}, rip := base+141}
  have step0 : step ⟨.pop .q (.reg .r15), 2⟩ t0 = t1 := by
    rw [pop_effect t0 _ _ h.live,sp0,pc0]
    have read : t0.mem.readSize .q (s.regs.rsp-48) = s.regs.r15 := h.stack.1 5 (by decide)
    rw [read,show s.regs.rsp-48+8#64 = s.regs.rsp-40 by
      rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl,BitVec.add_assoc]
    rfl
  have h0 := one (s:=t0) (off:=139) h.code (by decide +kernel) pc0 h.live dec139 step0
  unfold observe at h0
  rw [pc0,sp0] at h0
  have pc1 : t1.rip = base+141 := rfl
  have sp1 : t1.regs.rsp = s.regs.rsp - 40 := rfl
  let t2 := {t1 with regs := {t1.regs with rsp := s.regs.rsp - 32, r14 := s.regs.r14}, rip := base+143}
  have step1 : step ⟨.pop .q (.reg .r14), 2⟩ t1 = t2 := by
    rw [pop_effect t1 _ _ h.live,sp1,pc1]
    have read : t1.mem.readSize .q (s.regs.rsp-40) = s.regs.r14 := h.stack.1 4 (by decide)
    rw [read,show s.regs.rsp-40+8#64 = s.regs.rsp-32 by
      rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl,BitVec.add_assoc]
    rfl
  have h1 := one (s:=t1) (off:=141) h.code (by decide +kernel) pc1 h.live dec141 step1
  unfold observe at h1
  rw [pc1,sp1] at h1
  have pc2 : t2.rip = base+143 := rfl
  have sp2 : t2.regs.rsp = s.regs.rsp - 32 := rfl
  let t3 := {t2 with regs := {t2.regs with rsp := s.regs.rsp - 24, r13 := s.regs.r13}, rip := base+145}
  have step2 : step ⟨.pop .q (.reg .r13), 2⟩ t2 = t3 := by
    rw [pop_effect t2 _ _ h.live,sp2,pc2]
    have read : t2.mem.readSize .q (s.regs.rsp-32) = s.regs.r13 := h.stack.1 3 (by decide)
    rw [read,show s.regs.rsp-32+8#64 = s.regs.rsp-24 by
      rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl,BitVec.add_assoc]
    rfl
  have h2 := one (s:=t2) (off:=143) h.code (by decide +kernel) pc2 h.live dec143 step2
  unfold observe at h2
  rw [pc2,sp2] at h2
  have pc3 : t3.rip = base+145 := rfl
  have sp3 : t3.regs.rsp = s.regs.rsp - 24 := rfl
  let t4 := {t3 with regs := {t3.regs with rsp := s.regs.rsp - 16, r12 := s.regs.r12}, rip := base+147}
  have step3 : step ⟨.pop .q (.reg .r12), 2⟩ t3 = t4 := by
    rw [pop_effect t3 _ _ h.live,sp3,pc3]
    have read : t3.mem.readSize .q (s.regs.rsp-24) = s.regs.r12 := h.stack.1 2 (by decide)
    rw [read,show s.regs.rsp-24+8#64 = s.regs.rsp-16 by
      rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl,BitVec.add_assoc]
    rfl
  have h3 := one (s:=t3) (off:=145) h.code (by decide +kernel) pc3 h.live dec145 step3
  unfold observe at h3
  rw [pc3,sp3] at h3
  have pc4 : t4.rip = base+147 := rfl
  have sp4 : t4.regs.rsp = s.regs.rsp - 16 := rfl
  let t5 := {t4 with regs := {t4.regs with rsp := s.regs.rsp - 8, rbp := s.regs.rbp}, rip := base+148}
  have step4 : step ⟨.pop .q (.reg .rbp), 1⟩ t4 = t5 := by
    rw [pop_effect t4 _ _ h.live,sp4,pc4]
    have read : t4.mem.readSize .q (s.regs.rsp-16) = s.regs.rbp := h.stack.1 1 (by decide)
    rw [read,show s.regs.rsp-16+8#64 = s.regs.rsp-8 by
      rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl,BitVec.add_assoc]
    rfl
  have h4 := one (s:=t4) (off:=147) h.code (by decide +kernel) pc4 h.live dec147 step4
  unfold observe at h4
  rw [pc4,sp4] at h4
  have pc5 : t5.rip = base+148 := rfl
  have sp5 : t5.regs.rsp = s.regs.rsp - 8 := rfl
  let t6 := {t5 with regs := {t5.regs with rsp := s.regs.rsp, rbx := s.regs.rbx}, rip := base+149}
  have step5 : step ⟨.pop .q (.reg .rbx), 1⟩ t5 = t6 := by
    rw [pop_effect t5 _ _ h.live,sp5,pc5]
    have read : t5.mem.readSize .q (s.regs.rsp-8) = s.regs.rbx := h.stack.1 0 (by decide)
    rw [read,show s.regs.rsp-8+8#64 = s.regs.rsp by
      exact BitVec.sub_add_cancel _ _,BitVec.add_assoc]
    rfl
  have h5 := one (s:=t5) (off:=148) h.code (by decide +kernel) pc5 h.live dec148 step5
  unfold observe at h5
  rw [pc5,sp5] at h5
  have pc6 : t6.rip = base+149 := rfl
  have sp6 : t6.regs.rsp = s.regs.rsp := rfl
  let v := (t6.setReg .q .rsp (s.regs.rsp+8#64)).setRip (returnPC s)
  have ret : continuation t6 = returnPC s := h.stack.2
  have exec : step ⟨.ret,1⟩ t6 = v := by
    rw [return_effect t6 h.live (by rw [ret];exact e.ret),ret,sp6]
  have last := one (s:=t6) (off:=149) h.code (by decide +kernel) pc6 h.live dec149 exec
  unfold observe at last
  rw [pc6,sp6] at last
  exact ⟨v,first.trans (h0.trans (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans last)))))),
    rfl,rfl,rfl,h.live,rfl⟩

#print axioms restorePath
end Quic.MessageHash.X86_64
