import Expected.QuicHistoryReserveX86_64
import Proofs.QuicHistoryReserveX86Load
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveX86Compare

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

theorem loadLocal {j : Nat} {data : Bytes} (r : GPR) (i n : Nat) (hi : i+8 ≤ 120)
    (h : At c data j s) (idx : Nat) (hj : idx < encodings.length)
    (offEq : off ⟨idx,hj⟩ = j) (dec : inst ⟨idx,hj⟩ = loadOp r .rsp (BitVec.ofNat 64 i) n)
    (keep : (s.regs.set r (localWord c s i)).rsp = s.regs.rsp) :
    let t := {s with regs := s.regs.set r (localWord c s i), rip := Offset c.d.b.entry (j+n)}
    Route c s [cpu c.d.key j n (some (Offset (frame c.d.b).base (8+i),8)) none] t ∧
    At c data (j+n) t := by
  subst j
  have step := loadWord s r .rsp (BitVec.ofNat 64 i) n h.1.live
  have adj : Offset (frame c.d.b).base (8+i) = Offset (fp c.d.b) i := by
    simp only [Offset,frame,fp,BitVec.ofNat_add];bv_omega
  rw [adj]
  rw [show s.regs.get .rsp = fp c.d.b from h.1.sp,h.2,show ∀ k, Offset c.d.b.entry k + BitVec.ofNat 64 n =
      Offset c.d.b.entry (k+n) by intro k;exact offPlus _ _ _] at step
  refine ⟨tick hj h.2 h.1.live h.1.code.caller dec ?_ ?_ step,
    ⟨h.1.view,h.1.code,h.1.frame,h.1.live,keep.trans h.1.sp,h.1.ambient⟩,rfl⟩
  · simp [observe,loadOp,Ea.addr,Ea.offset,Regs.get,h.1.sp,h.2,Offset]
    try rfl
  · exact ⟨fun _ z => by cases z; exact Or.inr (Or.inr (localSafe c hi)),fun _ z => by cases z⟩

variable {data : Bytes} {dest cap : Nat}

theorem compareBlock (plan : CopyPlan c.d.a data dest)
    (h : Invariant c (.compare dest cap) data s) :
    ∃ t, At c data (if dest = Registered.saved c.d.l then 390 else 345) t ∧
      Registers c t (.setup dest cap) ∧ Route c s (events os c.d.key .compare) t := by
  obtain ⟨ready,pc,regs⟩ := h
  obtain ⟨r₁,r₂,r₃,r₄,r₅,r₆,src⟩ := regs
  have hs : At c data 327 s := ⟨ready,pc⟩
  let a := {s with regs := s.regs.set .rdi (localWord c s 24), rip := Offset c.d.b.entry 332}
  obtain ⟨p₁,h₁⟩ := loadLocal .rdi 24 5 (by decide) hs 82 (by decide) rfl rfl rfl
  let b := {a with regs := {a.regs with rdi := a.regs.rdi+a.regs.r15}, flags := Flags.add .q a.regs.rdi a.regs.r15 a.flags, rip := a.rip+3}
  have p₂ : Route c a [cpu c.d.key 332 3 none none] b := by
    refine tick (i := 83) (op := ⟨.bin .add .q (.reg .rdi) (.reg .r15),3⟩)
      (by decide) rfl ready.live ready.code.caller rfl rfl ?_ ?_
    · simp [Safe]
    · have live : a.ms = none := ready.live
      have mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
      simp [b,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
        Cpu.writeOperand,Cpu.setReg,Cpu.getReg,Cpu.setFlags,Cpu.setRip,Value.writeView,
        Regs.get,Regs.set,Value.trunc,Size.mask,mask,Flags.addResult]
  have h₂ : At c data 335 b := by
    refine ⟨⟨ready.view,ready.code,ready.frame,ready.live,ready.sp,ready.ambient⟩,?_⟩
    change Offset c.d.b.entry 332 + 3 = _
    unfold Offset;bv_omega
  have dst : b.regs.rdi = Offset c.d.b.state dest := by
    change localWord c s 24 + s.regs.r15 = _
    rw [r₅,r₁,BitVec.add_comm];rfl
  obtain ⟨p₃,h₃⟩ := loadLocal .rsi 16 5 (by decide) h₂ 84 (by decide) rfl rfl rfl
  obtain ⟨p₄,h₄⟩ := branchEq (yes := 390) .rsi .rdi 45 (dest = Registered.saved c.d.l) h₃ 85
    (by decide) (by decide) rfl rfl rfl rfl (by unfold Offset;bv_omega) (by decide)
    (by change localWord c s 16 = b.regs.rdi ↔ _;rw [src,dst];exact eq_comm.trans (pointerEq plan))
  exact ⟨_,h₄,⟨r₁,r₂,r₃,r₄,r₅,r₆,src,dst⟩,p₁.cons (p₂.cons (p₃.cons p₄))⟩

theorem skipCopy (plan : CopyPlan c.d.a data dest) (same : dest = Registered.saved c.d.l)
    (h : Invariant c (.compare dest cap) data s) :
    Reaches c s .compare (.publishing dest cap) (compact c.d.a data dest) := by
  obtain ⟨t,ht,rt,path⟩ := compareBlock plan h
  rw [if_pos same] at ht
  obtain ⟨r₁,r₂,r₃,r₄,r₅,r₆,_⟩ := rt
  rw [skipCompact plan same]
  exact finishBlock ⟨ht.1,ht.2,r₁,r₂,r₃,r₄,r₅,r₆⟩ path trivial

theorem needCopy (plan : CopyPlan c.d.a data dest) (ne : dest ≠ Registered.saved c.d.l)
    (h : Invariant c (.compare dest cap) data s) :
    Reaches c s .compare (.setup dest cap) data := by
  obtain ⟨t,ht,rt,path⟩ := compareBlock plan h
  rw [if_neg ne] at ht
  exact finishBlock ⟨ht.1,ht.2,rt⟩ path trivial


end Quic.HistoryReserve.X86_64
