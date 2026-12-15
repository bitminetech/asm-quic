import Expected.QuicHistoryReserveX86_64
import Proofs.QuicHistoryReserveX86Load
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveX86Return

namespace Quic.HistoryReserve.X86_64
open X86 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : Cpu}


open Quic.Rd8.X86_64 (allOnes)

structure Saving (c : Call os) (j pc : Nat) (s : Cpu) : Prop where
  view : View c c.d.a.readByte j s
  live : s.ms = none
  sp : s.regs.rsp = Offset (frame c.d.b).base (128-8*j)
  pcAt : s.rip = Offset c.d.b.entry pc

def save (c : Call os) (s : Cpu) (j pc : Nat) :=
  {s with regs := {s.regs with rsp := Offset (frame c.d.b).base (120-8*j)},mem := s.mem.writeSize .q (savedAt c.d j) (savedValue c.s j),rip := Offset c.d.b.entry pc}

theorem pushReg (s : Cpu) (g : GPR) (n : Nat) (live : s.ms = none) :
    step ⟨.push .q (.reg g),n⟩ s =
      {s with regs := {s.regs with rsp := s.regs.rsp-8},mem := s.mem.writeSize .q (s.regs.rsp-8) (s.regs.get g),rip := s.rip+BitVec.ofNat 64 n} := by
  simp [step,Cpu.stopped,live,Op.lockIllegal,Cpu.push,Cpu.readOperand,Cpu.writeMem,Cpu.getReg,
    Cpu.setReg,Cpu.setRip,Value.trunc,Size.bytes,Size.mask,allOnes,Value.writeView,Regs.set,Regs.get]

theorem saveOne (j pc w : Nat) (r : GPR) (h : Saving c j pc s) (hj : j < 6)
    (hi : j < encodings.length) (pos : off ⟨j,hi⟩ = pc)
    (dec : inst ⟨j,hi⟩ = ⟨.push .q (.reg r),w⟩) (v : s.regs.get r = savedValue c.s j) :
    Route c s [cpu c.d.key pc w none (some (Offset (frame c.d.b).base (120-8*j),8))] (save c s j (pc+w)) ∧
    Saving c (j+1) (pc+w) (save c s j (pc+w)) := by
  subst pc
  have lt : j < saveCount os.profile := by cases os <;> exact hj
  have eq : s.regs.rsp - 8 = Offset (frame c.d.b).base (120-8*j) := by
    rw [h.sp,show 128-8*j = 120-8*j+8 by omega];unfold Offset
    rw [BitVec.ofNat_add];bv_omega
  refine ⟨tick hi h.pcAt h.live h.view.images.caller dec ?_ ?_ ?_,?_,h.live,?_,rfl⟩
  · change (s.rip,w,none,some (s.regs.rsp-8,8)) = (_ : Access)
    rw [h.pcAt,eq];rfl
  · refine ⟨(fun _ z => by cases z),fun _ z => ?_⟩
    cases z
    exact .inr (HeapAlloc.Registered.inside_offset (r := frame c.d.b)
      (by rw [← frameIs os];exact frameValid c.d) (by change 120-8*j+8 ≤ 128;omega) (by change 0 < 8;decide))
  · rw [pushReg s _ _ h.live,v,eq,h.pcAt]
    unfold save
    rw [saveAddr];simp only [Offset,BitVec.ofNat_add,BitVec.add_assoc]
  · unfold View
    change MemoryView _ _ _ _ _ (bytes (s.mem.writeSize .q _ _))
    rw [putView _ _ _ (savedFits c.d lt)]
    exact h.view.save lt
  · rw [show 128-8*(j+1) = 120-8*j by omega];rfl

end Quic.HistoryReserve.X86_64
