import Proofs.QuicOnAckX86CallSites

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 28000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

def callOffset : Call → Nat
  | .choose => 92
  | .lookup => 359
  | .retire => 549
  | .sample => 646
  | .detect => 690
  | .rescan => 736
  | .grow => 814
  | .tidy => 838
  | .evidence => 880
  | .timer => 922

def resume (b : Buffers) (j : Call) := b.entry + BitVec.ofNat 64 (callOffset j + 5)

theorem resume_eq (e : Loaded l a) (j : Call) :
    resume a.b j = continuation (a.calls (j.index os.profile)) :=
  j.resumed e.incoming.1 e.located e.link (next := callOffset j + 5)
    (by cases os <;> cases j <;> decide +kernel)

def callEvent (p : Profile) (b : Buffers) (j : Call) : Event :=
  ⟨b.entry + BitVec.ofNat 64 (callOffset j),5,[(.write,b.fp p-8,8)]⟩

theorem returnWord (e : Loaded l a) :
    writes os.profile a.b (a.b.fp os.profile-8) 8 := by
  have g := e.geometry
  have st : os.profile.stack = 8 := by cases os <;> rfl
  have n : (a.b.fp os.profile - 8).toNat = (a.b.fp os.profile).toNat - 8 := by
    have h := g.nested_sp
    rw [st] at h
    exact h
  have := g.below
  refine  .inr ?_
  simp only [Quic.HeapFree.Registered.inside,Buffers.scratch,n,g.stack_nat,g.fp_nat]
  unfold writable depth at *
  rw [st]
  omega

theorem callScope (e : Loaded l a) (j : Call) :
    Scoped os.profile a.b [callEvent os.profile a.b j] := by
  refine Scoped.cons (e.geometry.observed (d := callOffset j) (w := 5)
    (by rw [size os];cases j <;> decide) (by decide)
    (singleAccess (x := (.write,a.b.fp os.profile-8,8)) (returnWord e))) .empty

def invoke (b : Buffers) (j : Call) (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (resume b j), rip := b.child j.kind}

theorem invokePath (j : Call) (e : Loaded l a) {s : Cpu}
    (f : Framed a s) (pc : s.rip = a.b.entry + BitVec.ofNat 64 (callOffset j))
    (live : s.ms = none)
    (sp : s.regs.rsp = a.b.fp os.profile) (dest : canonical (a.b.child j.kind) = true) :
    Path engine os.profile a.b [callEvent os.profile a.b j] s (invoke a.b j s) := by
  cases j
  · have target : a.b.entry + (-3504) = a.b.child (Call.choose).kind :=
      Call.relocate .choose e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst92 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-3601) = a.b.child (Call.choose).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .choose := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst92 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-1584) = a.b.child (Call.lookup).kind :=
      Call.relocate .lookup e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst359 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-1948) = a.b.child (Call.lookup).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .lookup := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst359 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-1200) = a.b.child (Call.retire).kind :=
      Call.relocate .retire e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst549 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-1754) = a.b.child (Call.retire).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .retire := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst549 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (944) = a.b.child (Call.sample).kind :=
      Call.relocate .sample e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst646 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(293) = a.b.child (Call.sample).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .sample := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst646 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (1184) = a.b.child (Call.detect).kind :=
      Call.relocate .detect e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst690 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(489) = a.b.child (Call.detect).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .detect := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst690 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-1584) = a.b.child (Call.rescan).kind :=
      Call.relocate .rescan e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst736 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-2325) = a.b.child (Call.rescan).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .rescan := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst736 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (1904) = a.b.child (Call.grow).kind :=
      Call.relocate .grow e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst814 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(1085) = a.b.child (Call.grow).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .grow := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst814 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-928) = a.b.child (Call.tidy).kind :=
      Call.relocate .tidy e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst838 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-1771) = a.b.child (Call.tidy).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .tidy := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst838 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-3504) = a.b.child (Call.evidence).kind :=
      Call.relocate .evidence e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst880 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-4389) = a.b.child (Call.evidence).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .evidence := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst880 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (2080) = a.b.child (Call.timer).kind :=
      Call.relocate .timer e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst922 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(1153) = a.b.child (Call.timer).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .timer := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst922 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
end Quic.OnAck.X86_64
