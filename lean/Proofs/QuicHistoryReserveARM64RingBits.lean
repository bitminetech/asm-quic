import Expected.QuicHistoryReserveARM64
import Proofs.QuicHistoryReserveARM64Access
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveARM64RingEnd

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

theorem flagBits {data : Bytes} (h : At c data 30 s)
    (P : Prop) [Decidable P] (eq : bothBits (reg s 14) = 3 ↔ P) :
    ∃ t, At c data (if P then 34 else 36) t ∧
      (∀ r, r ≠ 14 → reg t r = reg s r) ∧
      Route c s [cpu c.d.key 30 none,cpu c.d.key 31 none,cpu c.d.key 32 none,cpu c.d.key 33 none] t := by
  let shifted := reg s 14 >>> (24 : Nat)
  let bits := bothBits (reg s 14)
  let a := (set s 14 shifted).advancePC
  let b := (set a 14 bits).advancePC
  let q := (b.setPState (cmpFlags bits 3)).advancePC
  let t := q.setPC (address c.d.b.entry (if P then 34 else 36))
  have p₁ : Route c s [cpu c.d.key 30 none] a := by
    refine tick (i := 30) (op := .bitfield .W64 .UBFM (.gpr 14) (.gpr 14) 24 63)
      (by decide) h.2 h.1.live h.1.permission.caller (by decide +kernel) ?_ trivial ?_
    · change Event.caller s.pc none = _
      rw [h.2];rfl
    · simp [a,set,reg,HeapAlloc.ARM64.reg,program,Program.evalInst,execInstWithSvc,evalBitfield,
        show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true by decide,State.readReg,State.writeReg,shifted]
  have pa : a.pc = address c.d.b.entry 31 := by
    change s.pc+4 = _;rw [h.2,nextAddress]
  have p₂ : Route c a [cpu c.d.key 31 none] b := by
    refine tick (i := 31) (op := .logicalImm .W64 .AND (.gpr 14) (.gpr 14) 3)
      (by decide) pa h.1.live h.1.permission.caller (by decide +kernel) ?_ trivial ?_
    · change Event.caller a.pc none = _
      rw [pa];rfl
    · simp [b,bits,bothBits,shifted,a,set,reg,HeapAlloc.ARM64.reg,program,Program.evalInst,
        execInstWithSvc,evalLogical,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
        State.advancePC,RegFile.read,RegFile.write]
  have pb : b.pc = address c.d.b.entry 32 := by
    change a.pc+4 = _;rw [pa,nextAddress]
  have p₃ : Route c b [cpu c.d.key 32 none] q := by
    refine tick (i := 32) (op := .addSubImm .W64 .SUBS .xzr (.gpr 14) 3 false)
      (by decide) pb h.1.live h.1.permission.caller (by decide +kernel) ?_ trivial rfl
    change Event.caller b.pc none = _
    rw [pb];rfl
  have pq : q.pc = address c.d.b.entry 33 := by
    change b.pc+4 = _;rw [pb,nextAddress]
  have p₄ : Route c q [cpu c.d.key 33 none] t := by
    refine tick (i := 33) (op := .bCond .NE 12)
      (by decide) pq h.1.live h.1.permission.caller (by decide +kernel) ?_ trivial ?_
    · change Event.caller q.pc none = _
      rw [pq];rfl
    · change (if !(cmpFlags bits 3).z then q.setPC (q.pc+12) else q.setPC (q.pc+4)) = _
      have z : (cmpFlags bits 3).z = true ↔ P := (cmpFlag _ _).trans eq
      have no : address c.d.b.entry 33 + 12 = address c.d.b.entry 36 := by unfold address;bv_omega
      by_cases ok : P
      · simp only [z.mpr ok,Bool.not_true,Bool.false_eq_true,if_false,pq,nextAddress,t,ok,if_true]
      · simp only [Bool.eq_false_iff.mpr (mt z.mp ok),Bool.not_false,if_true,pq,no,t,ok,if_false]
  refine ⟨t,⟨⟨h.1.view,h.1.permission,h.1.frame,h.1.live,h.1.sp,h.1.vectors,h.1.platform⟩,rfl⟩,
    ?_,p₁.cons (p₂.cons (p₃.cons p₄))⟩
  intro r ne
  change r ≠ 14#5 at ne
  simp [t,q,b,a,reg,HeapAlloc.ARM64.reg,set,State.setPC,State.setPState,State.advancePC,State.readReg64,
    State.writeReg64,RegFile.read,RegFile.write,ne,Ne.symm ne]

end Quic.HistoryReserve.ARM64
