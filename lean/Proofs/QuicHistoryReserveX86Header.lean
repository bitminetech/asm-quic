import Expected.QuicHistoryReserveX86_64
import Proofs.QuicHistoryReserveX86Load
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveX86Answer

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

theorem localEq (c : Call os) (j : Nat) :
    Offset (fp c.d.b) j = slot c.d.b os.profile (8+j) := by
  unfold slot;rw [stackFrame];simp only [fp,stack,Offset,BitVec.ofNat_add];bv_omega

theorem localWritten (c : Call os) (s : Cpu) (j : Nat) (x : Val)
    (f : ScratchSlot os.profile (8+j)) : localWord c (spill c s (8+j) x) j = x := by
  unfold localWord
  rw [localEq,read8View _ _ (f.top c.d),spillRead c s f,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem localOther (c : Call os) (s : Cpu) {j i : Nat} (x : Val)
    (f : ScratchSlot os.profile (8+j)) (hi : i+8 ≤ 120) (apart : Separate (8+j) (8+i)) :
    localWord c (spill c s (8+j) x) i = localWord c s i := by
  have top : 8+i+8 ≤ stackLimit os.profile := by
    rw [show stackLimit os.profile = 136 by cases os <;> rfl];omega
  have fit : (slot c.d.b os.profile (8+i)).toNat + 8 ≤ 2^64 :=
    Nat.le_trans (slotWithin c.d top).2 c.d.valid.frame
  unfold localWord
  rw [localEq,read8View _ _ fit,read8View _ _ fit,spillView c s f,
    putApart (slotSeparate c.d (by have := f.stack;omega) (by omega) apart)]

theorem localSlot (os : OS) {i : Nat} (fit : i ≤ 48) (even : i % 8 = 0) :
    ScratchSlot os.profile (8+i) := by
  refine ⟨?_,by omega,?_⟩
  · rw [show frameSize os.profile = 128 by cases os <;> rfl];omega
  · intro k hk
    rw [show saveCount os.profile = 6 by cases os <;> rfl] at hk
    rw [show savePos os.profile k = 120-8*k by cases os <;> rfl]
    left;omega

variable {base want order : Nat}

def headerEvents (k : Public) (base : Nat) :=
  [cpu k 291 5 none (some ((Offset (frame k.b).base 32),8)),
           cpu k 296 5 (some ((Offset k.b.state (k.g.heap.start + base)),4)) none]

def capacityEvents (k : Public) :=
  [cpu k 301 5 none none,
           cpu k 306 3 none none,
           cpu k 309 4 none none,
           cpu k 313 2 none none,
           cpu k 315 5 none none,
           cpu k 320 3 none none,
           cpu k 323 4 none (some ((Offset (frame k.b).base 8),8))]

def Header (c : Call os) (s : Cpu) (want : Nat) :=
  s.regs.r15 = c.d.b.state ∧
  s.regs.r12 = Offset c.d.b.state (c.d.key.g.trailer) ∧
  s.regs.r13 = BitVec.ofNat 64 (c.d.key.g.old) ∧
  localWord c s 8 = BitVec.ofNat 64 (c.d.key.g.count) ∧
  localWord c s 24 = answer c.d ∧
  localWord c s 16 = Offset c.d.b.state (c.d.key.g.source) ∧
  s.regs.rcx = BitVec.ofNat 64 want

theorem readHeader (ok : selection c.d.l.resources = some (want,order,base))
    (h : At c ((response c.d.a).after c.d.a.readByte) 291 s)
    (regs : Registers c s .allocated)
    (arg : s.regs.rax = answer c.d) :
    ∃ t, At c ((response c.d.a).after c.d.a.readByte) 301 t ∧
      Header c t want ∧ Route c s (headerEvents c.d.key base) t := by
  obtain ⟨state,trailer,old,count,src,_⟩ := regs
  let idx := c.d.key.g.heap.start + base
  have fit : Span c.d idx 4 := answerSpan ok
  have f := localSlot os (i := 24) (by decide) (by decide)
  obtain ⟨p₁,h₁⟩ := spillAt .rax 24 h 73 (by decide) rfl rfl f (x := answer c.d) arg
  let a := {spill c s (8+24) (answer c.d) with rip := Offset c.d.b.entry 296}
  have ea : a.regs.r15 + a.regs.rax + 18446744073709551600#64 = Offset c.d.b.state idx := by
    change s.regs.r15 + s.regs.rax + _ = _
    rw [state,arg];exact headerAddress ok
  have read : a.mem.readSize .d (Offset c.d.b.state idx) = BitVec.ofNat 64 want := by
    have eq : (a.mem.readSize .d (Offset c.d.b.state idx)).toNat = want :=
      (orderLoad h₁.1.view.state fit.fit).trans (headerValue ok)
    rw [← eq,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  let t := {a with regs := {a.regs with rcx := BitVec.ofNat 64 want}, rip := a.rip+5}
  have p₂ : Route c a [cpu c.d.key 296 5 (some (Offset c.d.b.state idx,4)) none] t := by
    refine tick (i := 74) (op := ⟨.mov .d (.reg .rcx)
      (.mem {base := some .r15,index := some .rax,disp := (-16)}),5⟩)
      (by decide) rfl h.1.live h₁.1.code.caller rfl ?_ ?_ ?_
    · simp [observe,Ea.addr,Ea.offset,Regs.get,Scale.toVal,ea]
      try rfl
    · exact ⟨(fun _ z => by cases z;exact Or.inl (fit.access (by decide))),(fun _ z => by cases z)⟩
    · have live : a.ms = none := h.1.live
      simp [t,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
        Cpu.writeOperand,Cpu.setReg,Cpu.getReg,Cpu.setRip,Value.writeView,Value.trunc,Size.mask,
        Ea.addr,Ea.offset,Regs.get,Regs.set,Scale.toVal,Cpu.readMem,ea,read]
      have bound := (headerRange ok).2
      have limited : ∀ k : Fin 41, BitVec.ofNat 64 k.val &&& 4294967295#64 = BitVec.ofNat 64 k.val :=
        by decide +kernel
      exact limited ⟨want,by omega⟩
  refine ⟨t,⟨⟨h₁.1.view,h₁.1.code,h₁.1.frame,h.1.live,h.1.sp,h.1.ambient⟩,?_⟩,
    ⟨state,trailer,old,(localOther c s (answer c.d) f (i := 8) (by decide) (by unfold Separate;decide)).trans count,
      localWritten c s 24 _ f,
      (localOther c s (answer c.d) f (i := 16) (by decide) (by unfold Separate;decide)).trans src,rfl⟩,p₁.cons p₂⟩
  change Offset c.d.b.entry 296 + 5 = _
  unfold Offset;bv_omega


end Quic.HistoryReserve.X86_64
