import Expected.QuicHistoryReserveX86_64
import Proofs.QuicHistoryReserveX86Load
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveX86Pressure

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

theorem saveAddr (c : Call os) (j : Nat) :
    savedAt c.d j = Offset (frame c.d.b).base (120-8*j) := by
  unfold savedAt slot
  rw [stackFrame,show savePos os.profile j = 120-8*j by cases os <;> rfl];rfl

theorem onStack (c : Call os) {i : Nat} (hi : i+8 ≤ 136) :
    inside (stack c.d.b) (Offset (frame c.d.b).base i) 8 :=
  HeapAlloc.Registered.inside_offset (r := stack c.d.b)
    (by rw [← stackFrame os];exact c.d.valid.frame) hi (by decide)

structure Popping (c : Call os) (data : Bytes) (j n : Nat) (s : Cpu) : Prop where
  view : View c data 6 s
  live : s.ms = none
  sp : s.regs.rsp = Offset (frame c.d.b).base j
  pc : s.rip = Offset c.d.b.entry n

def recover (c : Call os) (s : Cpu) (r : GPR) (j n : Nat) :=
  {s with regs := ({s.regs with rsp := Offset (frame c.d.b).base (120-8*j+8)}).set r (savedValue c.s j), rip := Offset c.d.b.entry n}

theorem popReg (s : Cpu) (g : GPR) (n : Nat) (live : s.ms = none) :
    step ⟨.pop .q (.reg g), n⟩ s =
      {s with regs := ({s.regs with rsp := s.regs.rsp + 8}).set g (s.mem.readSize .q s.regs.rsp), rip := s.rip + BitVec.ofNat 64 n} := by
  simp [step,Cpu.stopped,live,Op.lockIllegal,Cpu.popValue,Cpu.readMem,Cpu.writeOperand,Cpu.getReg,
    Cpu.setReg,Cpu.setRip,Value.trunc,Size.bytes,Size.mask,allOnes,Value.writeView,Regs.set,Regs.get]

theorem popAt {data : Bytes} {n : Nat} (j : Nat) (r : GPR) (w idx : Nat)
    (h : Popping c data (120-8*j) n s) (hj : j < 6)
    (hi : idx < encodings.length) (pc : off ⟨idx,hi⟩ = n)
    (dec : inst ⟨idx,hi⟩ = ⟨.pop .q (.reg r),w⟩)
    (keep : (recover c s r j (n+w)).regs.rsp = Offset (frame c.d.b).base (120-8*j+8)) :
    Route c s [cpu c.d.key n w (some (Offset (frame c.d.b).base (120-8*j),8)) none] (recover c s r j (n+w)) ∧
    Popping c data (120-8*j+8) (n+w) (recover c s r j (n+w)) := by
  subst n
  refine ⟨tick hi h.pc h.live h.view.images.caller dec ?_ ?_ ?_,h.view,h.live,keep,rfl⟩
  · change (s.rip,w,some (s.regs.rsp,8),none) = (_ : Access)
    rw [h.pc,h.sp];rfl
  · exact ⟨fun _ z => by cases z;exact .inr (.inr (onStack c (by omega))),fun _ z => by cases z⟩
  · have e := h.view.saved hj
    rw [saveAddr] at e
    rw [popReg s r w h.live,h.pc,h.sp,e]
    unfold recover
    rw [show Offset (frame c.d.b).base (120-8*j) + 8 =
      Offset (frame c.d.b).base (120-8*j+8) from offPlus _ _ 8]
    simp only [Offset,BitVec.ofNat_add,BitVec.add_assoc]

end Quic.HistoryReserve.X86_64
