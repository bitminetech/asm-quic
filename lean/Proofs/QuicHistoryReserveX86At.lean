import Expected.QuicHistoryReserveX86_64
import Proofs.QuicHistoryReserveX86Load
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveX86Word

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

def At (c : Call os) (data : Bytes) (i : Nat) (s : Cpu) :=
  Ready c data s ∧ s.rip = Offset c.d.b.entry i

theorem loadAt {j i : Nat} {data : Bytes} (b r : GPR) (o : Val) (n : Nat)
    (h : At c data j s) (idx : Nat) (hj : idx < encodings.length)
    (offEq : off ⟨idx,hj⟩ = j) (dec : inst ⟨idx,hj⟩ = loadOp r b o n)
    (eq : s.regs.get b + o = Offset c.d.b.state i) (fit : Span c.d i 8)
    (keep : (s.regs.set r (word data i)).rsp = s.regs.rsp) :
    Route c s [cpu c.d.key j n (some (Offset c.d.b.state i,8)) none]
      {s with regs := s.regs.set r (word data i), rip := Offset c.d.b.entry (j+n)} ∧
    At c data (j+n) {s with regs := s.regs.set r (word data i), rip := Offset c.d.b.entry (j+n)} := by
  subst j
  have step := loadWord s r b o n h.1.live
  rw [eq,stateLoad h.1.view.state fit.fit,h.2,show ∀ k, Offset c.d.b.entry k + BitVec.ofNat 64 n =
      Offset c.d.b.entry (k+n) by intro k;exact offPlus _ _ _] at step
  refine ⟨tick hj h.2 h.1.live h.1.code.caller dec ?_ ?_ step,?_,rfl⟩
  · simp [observe,loadOp,Ea.addr,Ea.offset,eq,h.2]
    try rfl
  · simp [Safe,fit.access (by decide)]
  · exact ⟨h.1.view,h.1.code,h.1.frame,h.1.live,keep.trans h.1.sp,h.1.ambient⟩

theorem storeAt {j i : Nat} {data : Bytes} (b r : GPR) (o : Val) (n : Nat)
    (h : At c data j s) (idx : Nat) (hj : idx < encodings.length)
    (offEq : off ⟨idx,hj⟩ = j) (dec : inst ⟨idx,hj⟩ = storeOp r b o n)
    (eq : s.regs.get b + o = Offset c.d.b.state i) (fit : Span c.d i 8)
    {x : Address} (src : s.regs.get r = x) :
    Route c s [cpu c.d.key j n none (some (Offset c.d.b.state i,8))]
      {ramPut c s i x with rip := Offset c.d.b.entry (j+n)} ∧
    At c ((Write.mk i 8 x.toNat).apply data) (j+n) {ramPut c s i x with rip := Offset c.d.b.entry (j+n)} := by
  subst j
  have step := storeWord s r b o n h.1.live
  rw [eq,src,h.2,show ∀ k, Offset c.d.b.entry k + BitVec.ofNat 64 n =
      Offset c.d.b.entry (k+n) by intro k;exact offPlus _ _ _] at step
  refine ⟨tick hj h.2 h.1.live h.1.code.caller dec ?_ ?_ step,?_,rfl⟩
  · simp [observe,storeOp,Ea.addr,Ea.offset,eq,h.2]
    try rfl
  · simp [Safe,fit.access (by decide)]
  · have done := h.1.store fit x
    exact ⟨done.view,done.code,done.frame,done.live,done.sp,done.ambient⟩


end Quic.HistoryReserve.X86_64
