import Expected.QuicHistoryReserveX86_64
import Proofs.QuicHistoryReserveX86Load
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveX86ConnOps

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

attribute [local irreducible] word readLE

theorem oldAt {data : Bytes} (h : At c data 133 s) :
    let t := {s with regs := {s.regs with rax := s.regs.r15+s.regs.r13}, rip := Offset c.d.b.entry 137}
    Route c s [cpu c.d.key 133 4 none none] t ∧ At c data 137 t := by
  refine ⟨tick (i := 33) (op := ⟨.lea .q .rax {base := some .r15,index := some .r13},4⟩)
    (by decide) h.2 h.1.live h.1.code.caller rfl ?_ ?_ ?_,
    ⟨h.1.view,h.1.code,h.1.frame,h.1.live,h.1.sp,h.1.ambient⟩,rfl⟩
  · change (s.rip,4,none,none) = (_ : Access)
    rw [h.2];rfl
  · simp [Safe]
  · have inc : s.rip + 4#64 = Offset c.d.b.entry 137 := by rw [h.2];exact offPlus _ 133 4
    have mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
    simp [step,Cpu.stopped,h.1.live,Op.lockIllegal,Cpu.setReg,Cpu.setRip,Value.writeView,
      Value.trunc,Size.mask,Ea.addr,Ea.offset,Scale.toVal,Regs.get,Regs.set,mask,inc]

theorem initRing (h : Invariant c .pressure c.d.a.readByte s) :
    Reaches c s .ringInit (.ring 0) c.d.a.readByte := by
  obtain ⟨ready,pc,r₁,r₂,r₃,r₄,r₅,r₆,conn,base⟩ := h
  have hs : At c c.d.a.readByte 112 s := ⟨ready,pc⟩
  have hd := (connSpan c.d).part (w := 8) 2208 (by decide) (by decide)
  have ln := (connSpan c.d).part (w := 8) 2216 (by decide) (by decide)
  obtain ⟨p₁,h₁⟩ := loadAt .rbp .r10 2208 7 hs 29 (by decide) rfl rfl
    (by change s.regs.rbp + 2208 = _;rw [conn];exact offPlus _ _ 2208) hd rfl
  obtain ⟨p₂,h₂⟩ := loadAt .rbp .r11 2216 7 h₁ 30 (by decide) rfl rfl
    (by change s.regs.rbp + 2216 = _;rw [conn];exact offPlus _ _ 2216) ln rfl
  obtain ⟨p₃,h₃⟩ := scaleAt .r10 h₂ 31 (by decide) rfl rfl rfl
  obtain ⟨p₄,h₄⟩ := plusAt .r10 .r8 h₃ 32 (by decide) rfl rfl
    (x := Offset c.d.b.state (c.d.key.g.slot 0)) (by
      change (word c.d.a.readByte (c.d.key.g.connection+2208) <<< (7 : Nat)) + s.regs.r8 = _
      rw [base,ringHeadField,BitVec.add_comm];exact firstSlot c.d) rfl
  obtain ⟨p₅,h₅⟩ := oldAt h₄
  have f := localSlot os (i := 16) (by decide) (by decide)
  let v := Offset c.d.b.state c.d.key.g.old
  obtain ⟨p₆,h₆⟩ := spillAt .rax 16 h₅ 34 (by decide) rfl rfl f (x := v)
    (by change s.regs.r15 + s.regs.r13 = _;rw [r₁,r₄];rfl)
  rw [← offPlus c.d.b.state c.d.key.g.connection 2208] at p₁
  rw [← offPlus c.d.b.state c.d.key.g.connection 2216] at p₂
  have cap := (localOther c s v f (i := 0) (by decide) (by unfold Separate;decide)).trans r₅
  have len := (localOther c s v f (i := 8) (by decide) (by unfold Separate;decide)).trans r₆
  exact finishBlock ⟨h₆.1,h₆.2,r₁,r₂,r₃,r₄,cap,len,base,rfl,countField c.d,localWritten c s 16 v f⟩
    (p₁.cons (p₂.cons (p₃.cons (p₄.cons (p₅.cons p₆))))) trivial

end Quic.HistoryReserve.X86_64
