import Proofs.QuicMaybeKeyUpdateX86TimerMem

namespace Quic.MaybeKeyUpdate.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.MaybeKeyUpdate.Registered
open Quic.MessageHash (offset)
open Quic.HkdfExtract (within atByte inside)
open Quic.KeyUpdate (Outside Framed Covers writable)
open Quic.NextRxKeys.X86_64 (wordRead writeAwayPart)
open Quic.ExpandLabel.X86_64 (OS)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {base : Val} {s t u : Cpu} {a : Val} {os : OS} {v x y : Cpu}


open Quic.PhaseStart.X86_64 (stackBase expectedMemory throughCallMemory nextPN snapshot ptoInputs Runs)
open Quic.CrxTouches.Registered (read64)

def words (q : Clock) : Quic.PTOPeriodUncapped.PublicWords := ⟨2,q.smooth,q.variance,q.maxDelay,q.count⟩

theorem Called.values (c : Called base s u v) :
    let q := clock s.regs.rbx s.regs.r15 v.mem.read
    nextPN v = q.nextPN ∧ snapshot v = q.now ∧ ptoInputs v = words q := by
  simp only [nextPN,snapshot,ptoInputs,c.conn,c.now,wordRead]
  exact ⟨rfl,rfl,rfl⟩

theorem Called.public (c : Called base s u v) (e : Start base s) :
    snapshot v = (timing s).now ∧ ptoInputs v = words (timing s) := by
  have same : clock s.regs.rbx s.regs.r15 v.mem.read = timing s :=
    clockEq (p:=pointers base s) e.layout (fun a f w => c.frame a (fun h => f (widen (by decide) h)) w)
  have h := c.values.2
  rw [same] at h
  exact h

theorem Called.timer (c : Called base s u v) (e : Start base s) :
    Timer (bottom s) 1864 s.regs.rbx s.regs.r15 v.mem.read (expectedMemory (timerPC base) v).read := by
  let q := clock s.regs.rbx s.regs.r15 v.mem.read
  let m := throughCallMemory (timerPC base) v
  let b := s.regs.rbx+2008
  let z := (clockUpdate q).previousUntil
  have result : expectedMemory (timerPC base) v = m.writeSize .q b z := by
    obtain ⟨pn,now,pto⟩ := c.values
    unfold expectedMemory
    rw [pn,now,pto,c.conn];rfl
  have fit : b.toNat+8 ≤ 2^64 := (e.layout.part (i:=2008) (k:=8) (by decide) (by decide)).bound
  rw [result]
  constructor
  · rw [←wordRead]
    have first := c.first e
    rw [c.conn,c.values.1] at first
    refine Eq.trans ?_ first
    apply read_word_unchanged
    intro i hi
    apply writeAwayPart _ _ _ fit
    have pos : b.toNat = s.regs.rbx.toNat+2008 := e.layout.loc (i:=2008) (by decide)
    have loc : (s.regs.rbx+2024).toNat = s.regs.rbx.toNat+2024 := e.layout.loc (i:=2024) (by decide)
    have w : within (s.regs.rbx+2024) 8 (s.regs.rbx+2024+BitVec.ofNat 64 i) :=
      inside (e.layout.part (i:=2024) (k:=8) (by decide) (by decide)).bound hi
    unfold within at *
    omega
  · rw [←wordRead];exact read_write_word _ _ _
  · intro x far off
    exact (writeAwayPart m b z fit x (fun w => off (.inl w))).trans
      (c.body e far (fun w => off (.inr w)))

theorem timerPair {u' v' : Cpu} {l j} (c : Called base s u v) (d : Called base t u' v')
    (e : Start base s) (f : Start base t) (pub : Public s t)
    (a : Runs (timerPC base) v x l) (b : Runs (timerPC base) v' y j) : l = j := by
  obtain ⟨sp,conn,st,_,time,_⟩ := pub
  obtain ⟨now,ws⟩ := c.public e
  obtain ⟨now',ws'⟩ := d.public f
  apply a.common b
  · rw [c.conn,d.conn,conn]
  · rw [c.now,d.now,st]
  · rw [c.stack,d.stack,inner,inner,sp]
  · rw [now,now',time]
  · rw [ws,ws',time]

end Quic.MaybeKeyUpdate.X86_64
