import Proofs.QuicConnTellX86CallSites

namespace Quic.ConnTell.X86_64
open X86
open Quic.Baseline Quic.ConnTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 28000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

def callOffset : Call → Nat
  | .openRoom => 79
  | .openAction => 134
  | .openConn => 169
  | .copyAddress => 225
  | .copyKey => 262
  | .lookup => 338
  | .visit => 392
  | .failRoom => 456
  | .failAction => 509
  | .closeRoom => 555
  | .closeAction => 604
  | .closeConn => 635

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
  refine .inr (.inr ?_)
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
  · have target : a.b.entry + (-74176) = a.b.child (Call.openRoom).kind :=
      Call.relocate .openRoom e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst79 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-74260) = a.b.child (Call.openRoom).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .openRoom := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst79 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-74272) = a.b.child (Call.openAction).kind :=
      Call.relocate .openAction e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst134 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-74411) = a.b.child (Call.openAction).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .openAction := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst134 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-73776) = a.b.child (Call.openConn).kind :=
      Call.relocate .openConn e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst169 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-73950) = a.b.child (Call.openConn).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .openConn := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst169 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-75312) = a.b.child (Call.copyAddress).kind :=
      Call.relocate .copyAddress e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst225 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-75542) = a.b.child (Call.copyAddress).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .copyAddress := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst225 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-75312) = a.b.child (Call.copyKey).kind :=
      Call.relocate .copyKey e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst262 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-75579) = a.b.child (Call.copyKey).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .copyKey := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst262 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-73520) = a.b.child (Call.lookup).kind :=
      Call.relocate .lookup e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst338 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-73863) = a.b.child (Call.lookup).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .lookup := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst338 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-24208) = a.b.child (Call.visit).kind :=
      Call.relocate .visit e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst392 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-24605) = a.b.child (Call.visit).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .visit := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst392 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-74176) = a.b.child (Call.failRoom).kind :=
      Call.relocate .failRoom e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst456 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-74637) = a.b.child (Call.failRoom).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .failRoom := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst456 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-74272) = a.b.child (Call.failAction).kind :=
      Call.relocate .failAction e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst509 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-74786) = a.b.child (Call.failAction).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .failAction := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst509 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-74176) = a.b.child (Call.closeRoom).kind :=
      Call.relocate .closeRoom e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst555 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-74736) = a.b.child (Call.closeRoom).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .closeRoom := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst555 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-74272) = a.b.child (Call.closeAction).kind :=
      Call.relocate .closeAction e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst604 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-74881) = a.b.child (Call.closeAction).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .closeAction := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst604 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-73776) = a.b.child (Call.closeConn).kind :=
      Call.relocate .closeConn e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst635 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-74416) = a.b.child (Call.closeConn).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .closeConn := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst635 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path

end Quic.ConnTell.X86_64
