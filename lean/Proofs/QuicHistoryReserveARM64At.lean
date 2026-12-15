import Expected.QuicHistoryReserveARM64
import Proofs.QuicHistoryReserveARM64Access
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveARM64Word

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

def At (c : Call os) (data : Bytes) (i : Nat) (s : State) :=
  Ready c data s ∧ s.pc = address c.d.b.entry i

theorem loadPairAt {j i : Nat} {data : Bytes} (b r r' : BitVec 5) (o : Address)
    (h : At c data j s) (hj : j < words.length)
    (dec : instruction j = .ldp .W64 false (.gpr r) (.gpr r') (.Offset (.gpr b) o))
    (eq : reg s b + o = Offset c.d.b.state i) (fit : Span c.d i 16)
    (keep : reg (set (set s r (word data i)) r' (word data (i+8))) 18 = reg s 18)
    (raw : (set (set s r (word data i)) r' (word data (i+8))).regs.read 31 = s.regs.read 31 := by rfl) :
    Route c s [cpu c.d.key j (some (.read,Offset c.d.b.state i,16))] (set (set s r (word data i)) r' (word data (i+8))).advancePC ∧
    At c data (j+1) (set (set s r (word data i)) r' (word data (i+8))).advancePC := by
  have one : Span c.d i 8 := fit.take (by decide)
  have two : Span c.d (i+8) 8 := fit.part 8 (by decide) (by decide)
  have eq' : reg s b + o + 8#64 = Offset c.d.b.state (i+8) := by
    rw [eq];exact offPlus _ _ 8
  have step := loadPair c.d.b.entry s b r r' o
    (h.1.permission.ramRead _ _ (by rw [eq];exact one.access (by decide)))
    (h.1.permission.ramRead _ _ (by rw [eq'];exact two.access (by decide)))
  rw [eq',eq,stateLoad h.1.view.state one.fit,stateLoad h.1.view.state two.fit] at step
  refine ⟨tick hj h.2 h.1.live h.1.permission.caller dec ?_ (.inl (fit.access (by decide))) step,?_,?_⟩
  · change Event.caller s.pc (some (.read,reg s b + o,16)) = _
    rw [h.2,eq];rfl
  · exact ⟨h.1.view,h.1.permission,h.1.frame,h.1.live,h.1.sp,h.1.vectors,⟨keep.trans h.1.platform.1,raw.trans h.1.platform.2⟩⟩
  · change s.pc+4 = _
    rw [h.2];simp only [address,Nat.mul_add,Nat.mul_one,BitVec.ofNat_add,BitVec.add_assoc];rfl

theorem loadWordAt {j i : Nat} {data : Bytes} (b r : BitVec 5) (o : Address)
    (h : At c data j s) (hj : j < words.length)
    (dec : instruction j = .ldr .W64 .X64 false (.gpr r) (.Offset (.gpr b) o))
    (eq : reg s b + o = Offset c.d.b.state i) (fit : Span c.d i 8)
    (keep : reg (set s r (word data i)) 18 = reg s 18)
    (raw : (set s r (word data i)).regs.read 31 = s.regs.read 31 := by rfl) :
    Route c s [cpu c.d.key j (some (.read,Offset c.d.b.state i,8))] (set s r (word data i)).advancePC ∧
    At c data (j+1) (set s r (word data i)).advancePC := by
  have step := loadWord c.d.b.entry s b r o
    (h.1.permission.ramRead _ _ (by rw [eq];exact fit.access (by decide)))
  rw [eq,stateLoad h.1.view.state fit.fit] at step
  refine ⟨tick hj h.2 h.1.live h.1.permission.caller dec ?_ (.inl (fit.access (by decide))) step,?_,?_⟩
  · change Event.caller s.pc (some (.read,reg s b + o,8)) = _
    rw [h.2,eq];rfl
  · exact ⟨h.1.view,h.1.permission,h.1.frame,h.1.live,h.1.sp,h.1.vectors,⟨keep.trans h.1.platform.1,raw.trans h.1.platform.2⟩⟩
  · change s.pc+4 = _
    rw [h.2];simp only [address,Nat.mul_add,Nat.mul_one,BitVec.ofNat_add,BitVec.add_assoc];rfl

theorem storePairAt {j i : Nat} {data : Bytes} (b r r' : BitVec 5) (o : Address)
    (h : At c data j s) (hj : j < words.length)
    (dec : instruction j = .stp .W64 (.gpr r) (.gpr r') (.Offset (.gpr b) o))
    (eq : reg s b + o = Offset c.d.b.state i) (fit : Span c.d i 16)
    {x y : Address} (src : reg s r = x) (src' : reg s r' = y) :
    Route c s [cpu c.d.key j (some (.write,Offset c.d.b.state i,16))] (ramPut c (ramPut c s i x) (i+8) y).advancePC ∧
    At c ((Write.mk (i+8) 8 y.toNat).apply ((Write.mk i 8 x.toNat).apply data)) (j+1) (ramPut c (ramPut c s i x) (i+8) y).advancePC := by
  have one : Span c.d i 8 := fit.take (by decide)
  have two : Span c.d (i+8) 8 := fit.part 8 (by decide) (by decide)
  have eq' : reg s b + o + 8#64 = Offset c.d.b.state (i+8) := by
    rw [eq];exact offPlus _ _ 8
  have step := storePair c.d.b.entry s b r r' o
    (h.1.permission.ramWrite _ _ (by rw [eq];exact one.access (by decide)))
    (h.1.permission.ramWrite _ _ (by rw [eq'];exact two.access (by decide)))
  rw [eq',eq,src,src'] at step
  refine ⟨tick hj h.2 h.1.live h.1.permission.caller dec ?_ (.inl (fit.access (by decide))) step,?_,?_⟩
  · change Event.caller s.pc (some (.write,reg s b + o,16)) = _
    rw [h.2,eq];rfl
  · have done := (h.1.store one x).store two y
    exact ⟨done.view,done.permission,done.frame,done.live,done.sp,done.vectors,done.platform⟩
  · change s.pc+4 = _
    rw [h.2];simp only [address,Nat.mul_add,Nat.mul_one,BitVec.ofNat_add,BitVec.add_assoc];rfl

theorem storeWordAt {j i : Nat} {data : Bytes} (b r : BitVec 5) (o : Address)
    (h : At c data j s) (hj : j < words.length)
    (dec : instruction j = .str .X64 (.gpr r) (.Offset (.gpr b) o))
    (eq : reg s b + o = Offset c.d.b.state i) (fit : Span c.d i 8)
    {x : Address} (src : reg s r = x) :
    Route c s [cpu c.d.key j (some (.write,Offset c.d.b.state i,8))] (ramPut c s i x).advancePC ∧
    At c ((Write.mk i 8 x.toNat).apply data) (j+1) (ramPut c s i x).advancePC := by
  have step := storeWord c.d.b.entry s b r o
    (h.1.permission.ramWrite _ _ (by rw [eq];exact fit.access (by decide)))
  rw [eq,src] at step
  refine ⟨tick hj h.2 h.1.live h.1.permission.caller dec ?_ (.inl (fit.access (by decide))) step,?_,?_⟩
  · change Event.caller s.pc (some (.write,reg s b + o,8)) = _
    rw [h.2,eq];rfl
  · have done := h.1.store fit x
    exact ⟨done.view,done.permission,done.frame,done.live,done.sp,done.vectors,done.platform⟩
  · change s.pc+4 = _
    rw [h.2];simp only [address,Nat.mul_add,Nat.mul_one,BitVec.ofNat_add,BitVec.add_assoc];rfl


end Quic.HistoryReserve.ARM64
