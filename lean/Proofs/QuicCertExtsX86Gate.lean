import Proofs.QuicCertExtsX86Round

namespace Quic.CertExts.X86_64

open X86
open Quic.Baseline Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


def fieldOffset : Site → Nat
  | .wrapper => 107
  | .item => 202
  | .oid => 282
  | .field => 522
  | .octets => 631

def gateLog (b : Buffers) : Site → List Event
  | .wrapper => [⟨b.entry + 98,3,[]⟩,
   ⟨b.entry + 101,6,[]⟩]
  | .item => [⟨b.entry + 193,3,[]⟩,
   ⟨b.entry + 196,6,[]⟩]
  | .oid => [⟨b.entry + 273,3,[]⟩,
   ⟨b.entry + 276,6,[]⟩]
  | .field => [⟨b.entry + 513,3,[]⟩,
   ⟨b.entry + 516,6,[]⟩]
  | .octets => [⟨b.entry + 622,3,[]⟩,
   ⟨b.entry + 625,6,[]⟩]

theorem gateScope (e : Loaded load a) (j : Site) :
    Scoped os.profile a.b (gateLog a.b j) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 903 := size os a.b
  cases j
  · refine Scoped.cons (g.observed (d := 98) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 101) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
    exact Scoped.empty
  · refine Scoped.cons (g.observed (d := 193) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 196) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
    exact Scoped.empty
  · refine Scoped.cons (g.observed (d := 273) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 276) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
    exact Scoped.empty
  · refine Scoped.cons (g.observed (d := 513) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 516) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
    exact Scoped.empty
  · refine Scoped.cons (g.observed (d := 622) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 625) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
    exact Scoped.empty

theorem canonicalSite (e : Loaded load a) (off : Nat) (lt : off < 903) :
    canonical (a.b.entry + BitVec.ofNat 64 off) = true := by
  exact (e.executable _ ⟨a.b.code os.profile,List.mem_cons_self,
    e.geometry.site (by rw [size];exact lt)⟩).2

theorem testZero (v : Address) (u : Bool) (f : Flags) :
    Cc.e.eval (Flags.logic .q v u f) = decide (v = 0) := by
  apply Bool.eq_iff_iff.mpr
  simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc_q]

def testOffset : Site → Nat
  | .wrapper => 101
  | .item => 196
  | .oid => 276
  | .field => 516
  | .octets => 625

theorem gate (e : Loaded load a) (j : Site) {i n : Nat} {value : Address}
    (c : Ready a s (returnOffset j) i n) (status : s.regs.rax = value) :
    ∃ t, Runs a (gateLog a.b j) s t ∧ Ready a t (if value ≠ 0 then 864 else fieldOffset j) i n ∧
      Kept s t ∧ bytes t.mem = bytes s.mem := by
  have h := c.active
  have p := h.atPC
  let u := op4885c0 s
  have test : Runs a [⟨s.rip,3,[]⟩] s u := by
    cases j
    · exact site24 e p
    · exact site46 e p
    · exact site65 e p
    · exact site124 e p
    · exact site149 e p
  have q : At a u (testOffset j) := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc];cases j <;> rfl
  have cond : Cc.ne.eval u.flags = decide (value ≠ 0) := by
    change (!Cc.e.eval (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)) = _
    rw [testZero,status]
    exact decide_not.symm
  let dest := a.b.entry + BitVec.ofNat 64 (if value ≠ 0 then 864 else fieldOffset j)
  let t := { u with rip := dest }
  have kept : Kept s t := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  refine ⟨t,?_,kept.ready c (kept.live h ⟨rfl,p.live,p.frame⟩ h.stack h.bank),kept,rfl⟩
  cases j
  · have step := site25 e q
    have eq : op0f85f5020000 u = t := by
      unfold op0f85f5020000 t dest
      rw [cond,q.pc]
      simp only [decide_eq_true_eq,buffers,testOffset,fieldOffset]
      split
      · rw [BitVec.add_assoc,BitVec.add_assoc]
        have canon := canonicalSite e 864 (by decide)
        unfold Cpu.setRipChecked
        change (if canonical (a.b.entry + BitVec.ofNat 64 864) then _ else _) = _
        rw [canon];rfl
      · rw [BitVec.add_assoc];rfl
    rw [eq] at step
    have path := test.append step
    simp only [observe,p.pc,q.pc,List.cons_append,List.nil_append] at path
    exact path
  · have step := site47 e q
    have eq : op0f8596020000 u = t := by
      unfold op0f8596020000 t dest
      rw [cond,q.pc]
      simp only [decide_eq_true_eq,buffers,testOffset,fieldOffset]
      split
      · rw [BitVec.add_assoc,BitVec.add_assoc]
        have canon := canonicalSite e 864 (by decide)
        unfold Cpu.setRipChecked
        change (if canonical (a.b.entry + BitVec.ofNat 64 864) then _ else _) = _
        rw [canon];rfl
      · rw [BitVec.add_assoc];rfl
    rw [eq] at step
    have path := test.append step
    simp only [observe,p.pc,q.pc,List.cons_append,List.nil_append] at path
    exact path
  · have step := site66 e q
    have eq : op0f8546020000 u = t := by
      unfold op0f8546020000 t dest
      rw [cond,q.pc]
      simp only [decide_eq_true_eq,buffers,testOffset,fieldOffset]
      split
      · rw [BitVec.add_assoc,BitVec.add_assoc]
        have canon := canonicalSite e 864 (by decide)
        unfold Cpu.setRipChecked
        change (if canonical (a.b.entry + BitVec.ofNat 64 864) then _ else _) = _
        rw [canon];rfl
      · rw [BitVec.add_assoc];rfl
    rw [eq] at step
    have path := test.append step
    simp only [observe,p.pc,q.pc,List.cons_append,List.nil_append] at path
    exact path
  · have step := site125 e q
    have eq : op0f8556010000 u = t := by
      unfold op0f8556010000 t dest
      rw [cond,q.pc]
      simp only [decide_eq_true_eq,buffers,testOffset,fieldOffset]
      split
      · rw [BitVec.add_assoc,BitVec.add_assoc]
        have canon := canonicalSite e 864 (by decide)
        unfold Cpu.setRipChecked
        change (if canonical (a.b.entry + BitVec.ofNat 64 864) then _ else _) = _
        rw [canon];rfl
      · rw [BitVec.add_assoc];rfl
    rw [eq] at step
    have path := test.append step
    simp only [observe,p.pc,q.pc,List.cons_append,List.nil_append] at path
    exact path
  · have step := site150 e q
    have eq : op0f85e9000000 u = t := by
      unfold op0f85e9000000 t dest
      rw [cond,q.pc]
      simp only [decide_eq_true_eq,buffers,testOffset,fieldOffset]
      split
      · rw [BitVec.add_assoc,BitVec.add_assoc]
        have canon := canonicalSite e 864 (by decide)
        unfold Cpu.setRipChecked
        change (if canonical (a.b.entry + BitVec.ofNat 64 864) then _ else _) = _
        rw [canon];rfl
      · rw [BitVec.add_assoc];rfl
    rw [eq] at step
    have path := test.append step
    simp only [observe,p.pc,q.pc,List.cons_append,List.nil_append] at path
    exact path

end Quic.CertExts.X86_64
