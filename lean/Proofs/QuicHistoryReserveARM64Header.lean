import Expected.QuicHistoryReserveARM64
import Proofs.QuicHistoryReserveARM64Access
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveARM64Answer

namespace Quic.HistoryReserve.ARM64
open Arm64 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : State}

variable {base want order : Nat}

def headerEvents (k : Public) (base : Nat) :=
  [cpu k 63 none,
           cpu k 64 none,
           cpu k 65 (some (.read,(Offset k.b.state (k.g.heap.start + base)),4))]

def capacityEvents (k : Public) :=
  [cpu k 66 none,
           cpu k 67 none,
           cpu k 68 none,
           cpu k 69 none,
           cpu k 70 none]

def Header (c : Call os) (s : State) (want : Nat) :=
  reg s 27 = c.d.b.state ∧
  reg s 21 = Offset c.d.b.state (c.d.key.g.trailer) ∧
  reg s 22 = BitVec.ofNat 64 (c.d.key.g.old) ∧
  reg s 24 = BitVec.ofNat 64 (c.d.key.g.count) ∧
  reg s 26 = answer c.d ∧
  reg s 25 = Offset c.d.b.state (c.d.key.g.source) ∧
  reg s 10 = BitVec.ofNat 64 want

theorem readHeader (ok : selection c.d.l.resources = some (want,order,base))
    (h : At c ((response c.d.a).after c.d.a.readByte) 63 s)
    (regs : Registers c s .allocated)
    (arg : reg s 0 = answer c.d) :
    ∃ t, At c ((response c.d.a).after c.d.a.readByte) 66 t ∧
      Header c t want ∧ Route c s (headerEvents c.d.key base) t := by
  obtain ⟨state,trailer,old,count,src,_⟩ := regs
  let idx := c.d.key.g.heap.start + base
  have fit : Span c.d idx 4 := answerSpan ok
  obtain ⟨p₁,h₁⟩ := moveAt 26 0 h (by decide) (by decide +kernel) arg rfl
  let a := (set s 26 (answer c.d)).advancePC
  let b := (set a 9 (c.d.b.state + answer c.d)).advancePC
  have p₂ : Route c a [cpu c.d.key 64 none] b := by
    refine tick (i := 64) (op := .addSubShift .W64 .ADD (.gpr 9) (.gpr 27) (.gpr 26) .LSL 0)
      (by decide) h₁.2 h.1.live h.1.permission.caller (by decide +kernel) ?_ trivial ?_
    · change Event.caller a.pc none = _
      rw [show a.pc = _ from h₁.2];rfl
    · have effect : (program c.d.b.entry).evalInst
          (.addSubShift .W64 .ADD (.gpr 9) (.gpr 27) (.gpr 26) .LSL 0) a =
          (set a 9 (reg a 27 + reg a 26)).advancePC := by
        simp [set,reg,HeapAlloc.ARM64.reg,program,Program.evalInst,execInstWithSvc,evalAddSub,
          State.readReg,State.writeReg,addCarry,shiftVal,shift64]
      rw [effect,show reg a 27 = _ from state,show reg a 26 = answer c.d from rfl]
  have pb : b.pc = address c.d.b.entry 65 := by
    change a.pc+4 = _
    rw [show a.pc = address c.d.b.entry 64 from h₁.2,nextAddress]
  have ea : reg b 9 + (-16) = Offset c.d.b.state idx := headerAddress ok
  have live := h.1.permission.ramRead _ _ (fit.access (by decide))
  have read : (b.mem.read32 (Offset c.d.b.state idx)).zeroExtend 64 = BitVec.ofNat 64 want := by
    have eq : (b.mem.read32 (Offset c.d.b.state idx)).toNat = want :=
      (orderLoad h.1.view.state fit.fit).trans (headerValue ok)
    rw [← eq,BitVec.ofNat_toNat]
  let t := (set b 10 (BitVec.ofNat 64 want)).advancePC
  have p₃ : Route c b [cpu c.d.key 65 (some (.read,Offset c.d.b.state idx,4))] t := by
    refine tick (i := 65) (by decide) pb h.1.live h.1.permission.caller orderField ?_
      (.inl (fit.access (by decide))) ?_
    · change Event.caller b.pc (some (.read,reg b 9 + (-16),4)) = _
      rw [pb,ea];rfl
    · have allow : b.mem.canRead (reg b 9 + (-16)) 4 = true := by rw [ea];exact live
      change (if !(b.mem.canRead (reg b 9 + (-16)) 4) then _ else _) = _
      rw [allow]
      change (b.writeReg .W32 (.gpr 10) (b.mem.readSized .W32 false (reg b 9 + (-16)))).advancePC = _
      rw [ea]
      simp only [State.writeReg,Memory.readSized,BitVec.setWidth_eq,BitVec.zeroExtend,BitVec.truncate,
        Bool.false_eq_true,if_false,BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)] at read ⊢
      rw [read];rfl
  refine ⟨t,⟨⟨h.1.view,h.1.permission,h.1.frame,h.1.live,h.1.sp,h.1.vectors,h.1.platform⟩,?_⟩,
    ⟨state,trailer,old,count,rfl,src,rfl⟩,p₁.cons (p₂.cons p₃)⟩
  change b.pc+4 = _
  rw [pb,nextAddress]


end Quic.HistoryReserve.ARM64
