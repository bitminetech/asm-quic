import Proofs.QuicShellSockaddrRISCV64
import Proofs.QuicShellWaitTimeout
import Proofs.QuicShellWaitRISCV64Slot
import Proofs.QuicShellWaitFlow

noncomputable section
namespace Quic.ShellTime.RISCV64.WaitProof
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM hiding Address
open Quic.RISCV64.WordRAM
open Quic.ShellInit.RISCV64 (r Holds alignedOffset wordRegs read2 write2 add_immediate
  read5 read6 read9 read10 read11 read18 write5 write6 write9 write10 write11 write18
  executeLoad run_store_word)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {c : Layout} {p : Key} {l : Load .linuxRV} {s t u : RAMMachine} {n k : Nat}




open Quic.ShellWait (delay)




open Quic.ShellWait (Resources)




open Quic.ShellSockaddr.RISCV64 (read patch patchLookup patchOutside)







def request (w : Resources) (us : Nat) := Query.ppoll w.sockets (us/1000000) (us%1000000*1000)

theorem holdsWord (a x : Word) (h : Holds t a x) : word t a = x :=
  (wordCongr (a := a) (t := t) (s := patchWord t a x) (fun i hi =>
    (h i hi).trans (patchWord_byte t a x i hi).symm)).trans (wordWrite _ _ _)

theorem pollQuery (e : Loaded c l p s) {w : Resources} {us : Nat}
    (h : Loop c p s w us w.sockets.length 162 u) :
    ∃ t, Segment (engine c p) p.ret u (Wait.setupPlan p .linuxRV) t ∧
      At c p s t 13 176 ∧ Ready c p t .kernel (request w us) ∧
      (args t).a1 = BitVec.ofNat 64 w.sockets.length := by
  let frame := p.frame .wait .linuxRV
  let n := BitVec.ofNat 64 w.sockets.length
  obtain ⟨seg1,at1⟩ := step162 e h.toAt frame h.sp
  let t1 := update p u 162 2 .x10 (frame+112)
  have r2at1 : t1.regs.get? .x2 = some frame :=
    (updateOther p u 162 2 .x10 .x2 (frame+112) (by decide) (by decide) (by decide)).trans h.sp
  have r19at1 : t1.regs.get? .x19 = some n :=
    (updateOther p u 162 2 .x10 .x19 (frame+112) (by decide) (by decide) (by decide)).trans h.count
  have r10at1 : t1.regs.get? .x10 = some (frame+112) :=
    updateHit p u 162 2 .x10 (frame+112) (by decide)
  obtain ⟨seg2,at2⟩ := step164 e at1 n r19at1
  let t2 := update p t1 164 2 .x11 n
  have r2at2 : t2.regs.get? .x2 = some frame :=
    (updateOther p t1 164 2 .x11 .x2 n (by decide) (by decide) (by decide)).trans r2at1
  have r19at2 : t2.regs.get? .x19 = some n :=
    (updateOther p t1 164 2 .x11 .x19 n (by decide) (by decide) (by decide)).trans r19at1
  have r10at2 : t2.regs.get? .x10 = some (frame+112) :=
    (updateOther p t1 164 2 .x11 .x10 n (by decide) (by decide) (by decide)).trans r10at1
  have r11at2 : t2.regs.get? .x11 = some n :=
    updateHit p t1 164 2 .x11 n (by decide)
  obtain ⟨seg3,at3⟩ := step166 e at2 frame r2at2
  let t3 := update p t2 166 2 .x12 (frame+144)
  have r2at3 : t3.regs.get? .x2 = some frame :=
    (updateOther p t2 166 2 .x12 .x2 (frame+144) (by decide) (by decide) (by decide)).trans r2at2
  have r19at3 : t3.regs.get? .x19 = some n :=
    (updateOther p t2 166 2 .x12 .x19 (frame+144) (by decide) (by decide) (by decide)).trans r19at2
  have r10at3 : t3.regs.get? .x10 = some (frame+112) :=
    (updateOther p t2 166 2 .x12 .x10 (frame+144) (by decide) (by decide) (by decide)).trans r10at2
  have r11at3 : t3.regs.get? .x11 = some n :=
    (updateOther p t2 166 2 .x12 .x11 (frame+144) (by decide) (by decide) (by decide)).trans r11at2
  have r12at3 : t3.regs.get? .x12 = some (frame+144) :=
    updateHit p t2 166 2 .x12 (frame+144) (by decide)
  obtain ⟨seg4,at4⟩ := step168 e at3
  let t4 := update p t3 168 2 .x13 0
  have r2at4 : t4.regs.get? .x2 = some frame :=
    (updateOther p t3 168 2 .x13 .x2 0 (by decide) (by decide) (by decide)).trans r2at3
  have r19at4 : t4.regs.get? .x19 = some n :=
    (updateOther p t3 168 2 .x13 .x19 0 (by decide) (by decide) (by decide)).trans r19at3
  have r10at4 : t4.regs.get? .x10 = some (frame+112) :=
    (updateOther p t3 168 2 .x13 .x10 0 (by decide) (by decide) (by decide)).trans r10at3
  have r11at4 : t4.regs.get? .x11 = some n :=
    (updateOther p t3 168 2 .x13 .x11 0 (by decide) (by decide) (by decide)).trans r11at3
  have r12at4 : t4.regs.get? .x12 = some (frame+144) :=
    (updateOther p t3 168 2 .x13 .x12 0 (by decide) (by decide) (by decide)).trans r12at3
  have r13at4 : t4.regs.get? .x13 = some 0 :=
    updateHit p t3 168 2 .x13 0 (by decide)
  obtain ⟨seg5,at5⟩ := step170 e at4
  let t5 := update p t4 170 2 .x14 8
  have r2at5 : t5.regs.get? .x2 = some frame :=
    (updateOther p t4 170 2 .x14 .x2 8 (by decide) (by decide) (by decide)).trans r2at4
  have r19at5 : t5.regs.get? .x19 = some n :=
    (updateOther p t4 170 2 .x14 .x19 8 (by decide) (by decide) (by decide)).trans r19at4
  have r10at5 : t5.regs.get? .x10 = some (frame+112) :=
    (updateOther p t4 170 2 .x14 .x10 8 (by decide) (by decide) (by decide)).trans r10at4
  have r11at5 : t5.regs.get? .x11 = some n :=
    (updateOther p t4 170 2 .x14 .x11 8 (by decide) (by decide) (by decide)).trans r11at4
  have r12at5 : t5.regs.get? .x12 = some (frame+144) :=
    (updateOther p t4 170 2 .x14 .x12 8 (by decide) (by decide) (by decide)).trans r12at4
  have r13at5 : t5.regs.get? .x13 = some 0 :=
    (updateOther p t4 170 2 .x14 .x13 8 (by decide) (by decide) (by decide)).trans r13at4
  have r14at5 : t5.regs.get? .x14 = some 8 :=
    updateHit p t4 170 2 .x14 8 (by decide)
  obtain ⟨seg6,at6⟩ := step172 e at5
  let t6 := update p t5 172 4 .x17 73
  have r2at6 : t6.regs.get? .x2 = some frame :=
    (updateOther p t5 172 4 .x17 .x2 73 (by decide) (by decide) (by decide)).trans r2at5
  have r19at6 : t6.regs.get? .x19 = some n :=
    (updateOther p t5 172 4 .x17 .x19 73 (by decide) (by decide) (by decide)).trans r19at5
  have r10at6 : t6.regs.get? .x10 = some (frame+112) :=
    (updateOther p t5 172 4 .x17 .x10 73 (by decide) (by decide) (by decide)).trans r10at5
  have r11at6 : t6.regs.get? .x11 = some n :=
    (updateOther p t5 172 4 .x17 .x11 73 (by decide) (by decide) (by decide)).trans r11at5
  have r12at6 : t6.regs.get? .x12 = some (frame+144) :=
    (updateOther p t5 172 4 .x17 .x12 73 (by decide) (by decide) (by decide)).trans r12at5
  have r13at6 : t6.regs.get? .x13 = some 0 :=
    (updateOther p t5 172 4 .x17 .x13 73 (by decide) (by decide) (by decide)).trans r13at5
  have r14at6 : t6.regs.get? .x14 = some 8 :=
    (updateOther p t5 172 4 .x17 .x14 73 (by decide) (by decide) (by decide)).trans r14at5
  have r17at6 : t6.regs.get? .x17 = some 73 :=
    updateHit p t5 172 4 .x17 73 (by decide)
  have count : (args t6).a1 = n := by simp [args,r11at6]
  have ptr : (args t6).a0 = Wait.arrayBase .linuxRV p := by simp [args,r10at6];rfl
  have dest : (args t6).a2 = Wait.timeout .linuxRV p := by simp [args,r12at6];rfl
  have lo : c.locate p (args t6).a2 = plus c.stack 144 := by
    rw [dest]
    change c.stack + (frame+144-frame) = c.stack+144
    bv_omega
  have hi : c.locate p ((args t6).a2+8) = plus c.stack 152 := by
    rw [dest]
    change c.stack + (frame+144+8-frame) = c.stack+152
    bv_omega
  refine ⟨t6,(seg1.append (seg2.append (seg3.append (seg4.append (seg5.append (seg6)))))),at6,?_,count⟩
  refine ⟨(at6.stable.controls .cur_privilege (by decide)).trans e.privilege,at6.pc,at6.sp,
    by rw [r17at6];rfl,by rw [r10at6];rfl,by rw [r11at6];rfl,
    fun _ => by rw [r12at6,r13at6,r14at6];exact ⟨rfl,rfl,rfl⟩,
    rfl,rfl,?_,ptr,count,dest,?_,?_,?_,?_,?_⟩
  · simp [args,r17at6];rfl
  · simp [args,r13at6]
  · simp [args,r14at6]
  · change word t6 (c.locate p (args t6).a2) = _
    rw [lo];exact holdsWord (t := t6) _ _ h.timed.1
  · change word t6 (c.locate p ((args t6).a2+8)) = _
    rw [hi];exact holdsWord (t := t6) _ _ h.timed.2
  · intro j hj
    have rowEq : c.locate p (plus (args t6).a0 (Wait.stride .linux*j)) = row c j := by
      rw [ptr]
      change c.stack + (frame+112+BitVec.ofNat 64 (8*j)-frame) = c.stack+BitVec.ofNat 64 (112+8*j)
      rw [BitVec.ofNat_add];bv_omega
    have nextEq : c.locate p (plus (args t6).a0 (Wait.stride .linux*j)+4) = row c j+4 := by
      rw [ptr]
      change c.stack + (frame+112+BitVec.ofNat 64 (8*j)+4-frame) = c.stack+BitVec.ofNat 64 (112+8*j)+4
      rw [BitVec.ofNat_add];bv_omega
    rw [Wait.Row,if_neg (by decide)]
    rw [rowEq,nextEq]
    exact h.rows j hj hj

end Quic.ShellTime.RISCV64.WaitProof
