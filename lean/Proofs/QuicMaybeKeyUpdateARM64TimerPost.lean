import Proofs.QuicMaybeKeyUpdateARM64TimerMem

namespace Quic.MaybeKeyUpdate.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash (offset addOffset)
open Quic.HkdfExtract (within atByte inside)
open Quic.KeyUpdate (Outside Framed Covers writable)
open Quic.ExpandLabel.ARM64 (OS)
open Quic.TPWrite.ARM64.Access (Retained)
open Quic.NextRxKeys.ARM64 (wordRead)

set_option maxRecDepth 25000
set_option maxHeartbeats 450000
variable {base delta a p : Address} {s t u v x y : State} {os : OS} {k : Nat}

open Quic.PhaseStart.ARM64 (stackBase prefixMemory throughCallMemory expectedMemory nextPN snapshot ptoInputs Runs)
open Quic.PTOPeriodUncapped.ARM64 (ptr)
open Quic.TPWrite.ARM64.Access (store64)
open Quic.CrxTouches.Registered (read64)

theorem Called.timer (c : Called base s u v) (e : Entry base s) :
    Timer (bottom s) 1920 (reg s 19) (reg s 27) v.mem.read8 (expectedMemory v).read8 ∧
    ∀ a, ¬within (stackBase v) 48 a → ¬timerWrites (reg s 19) a →
      (expectedMemory v).cells a = v.mem.cells a := by
  let q := clock (reg s 19) (reg s 27) v.mem.read8
  let m := throughCallMemory v
  let b := reg s 19+2008
  let z := (clockUpdate q).previousUntil
  have result : expectedMemory v = m.write64 b z := by
    obtain ⟨pn,now,pto⟩ := c.values
    unfold expectedMemory
    rw [pn,now,pto,c.conn];rfl
  have fit : b.toNat+8 ≤ 2^64 := (e.layout.part (i:=2008) (k:=8) (by decide) (by decide)).bound
  rw [result]
  have cells : ∀ a, ¬within (stackBase v) 48 a → ¬timerWrites (reg s 19) a →
      (m.write64 b z).cells a = v.mem.cells a := fun x far off' =>
    (storeOutside m b x z fit (fun w => off' (.inl w))).trans (c.body e far (fun w => off' (.inr w)))
  refine ⟨⟨?_,?_,?_⟩,cells⟩
  · rw [←wordRead]
    have first := c.first e
    rw [c.conn,c.values.1] at first
    refine Eq.trans ?_ first
    apply read64_agrees
    intro i hi
    apply storeOutside _ _ _ _ fit
    have pos : b.toNat = (reg s 19).toNat+2008 := e.layout.loc (i:=2008) (by decide)
    have loc : (reg s 19+2024).toNat = (reg s 19).toNat+2024 := e.layout.loc (i:=2024) (by decide)
    have w : within (reg s 19+2024) 8 (reg s 19+2024+BitVec.ofNat 64 i) :=
      inside (e.layout.part (i:=2024) (k:=8) (by decide) (by decide)).bound hi
    unfold within at *
    omega
  · rw [←wordRead];exact word_roundtrip _ _ _
  · intro a far off'
    simp only [Memory.read8,cells a (fun w => far (c.cover e _ w)) off']

theorem Called.written (c : Called base s u v) (e : Entry base s) (h : Changed base s t u)
    {l} (exec : Runs (timerPC base) v x l) :
    Written base s x ∧ reg x 0 = 0 ∧ Timer (bottom s) 1920 (reg s 19) (reg s 27) v.mem.read8 x.mem.read8 := by
  obtain ⟨_,_,_,_,_,_,_,ip,sp,live,ok,_,_,_,_,mem,_⟩ := exec
  obtain ⟨timer,cells⟩ := c.timer e
  have valid : Retained s.mem v.mem := by rw [c.mem];exact h.keep
  refine ⟨⟨ip.trans c.link,sp.trans c.sp,live,?_,?_,?_⟩,ok,?_⟩
  · rw [mem];exact valid.trans (Called.permissions v)
  · rw [mem]
    apply keptImage e
    intro a f w n
    rw [cells a (fun j => (off e).mp f (c.cover e _ j)) n,c.mem,h.cells a f w]
  · intro i hi
    have far : ¬within (stackBase v) 48 (offset (stack s) i) := by
      unfold within
      rw [c.loc e,slotNat e hi]
      have := e.room
      omega
    have nt : ¬timerWrites (reg s 19) (offset (stack s) i) := by
      have atStack : within (bottom s) 1920 (offset (stack s) i) := by
        unfold within
        rw [bottomNat e,slotNat e hi]
        have := e.room
        omega
      rintro (w|w)
      · exact (e.layout.part (i:=2008) (k:=8) (by decide) (by decide)).apart _ w atStack
      · exact (e.layout.part (i:=2024) (k:=8) (by decide) (by decide)).apart _ w atStack
    rw [mem,cells _ far nt,c.mem,h.slots i hi]
  · rw [mem];exact timer

end Quic.MaybeKeyUpdate.ARM64
