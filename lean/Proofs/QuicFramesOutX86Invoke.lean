import Proofs.QuicFramesOutX86CallSites

namespace Quic.FramesOut.X86_64
open X86
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

def callOffset : Call → Nat
  | .pending => 166
  | .ack => 231
  | .closeValue => 398
  | .appSpace => 496
  | .handshakeSpace => 561
  | .cryptoGate => 661
  | .cryptoOffset => 783
  | .cryptoLength => 840
  | .cryptoCopy => 926
  | .cryptoRecord => 1011
  | .cryptoMark => 1024
  | .application => 1107
  | .pingGate => 1194
  | .pingMark => 1225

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
  refine .inr (.inr (.inr (.inr ?_)))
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
  · have target : a.b.entry + (1920) = a.b.child (Call.pending).kind :=
      Call.relocate .pending e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst166 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(1749) = a.b.child (Call.pending).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .pending := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst166 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (1280) = a.b.child (Call.ack).kind :=
      Call.relocate .ack e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst231 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(1044) = a.b.child (Call.ack).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .ack := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst231 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-64336) = a.b.child (Call.closeValue).kind :=
      Call.relocate .closeValue e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst398 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-64739) = a.b.child (Call.closeValue).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .closeValue := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst398 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-26128) = a.b.child (Call.appSpace).kind :=
      Call.relocate .appSpace e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst496 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-26629) = a.b.child (Call.appSpace).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .appSpace := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst496 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-26128) = a.b.child (Call.handshakeSpace).kind :=
      Call.relocate .handshakeSpace e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst561 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-26694) = a.b.child (Call.handshakeSpace).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .handshakeSpace := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst561 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-240) = a.b.child (Call.cryptoGate).kind :=
      Call.relocate .cryptoGate e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst661 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-906) = a.b.child (Call.cryptoGate).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .cryptoGate := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst661 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-64336) = a.b.child (Call.cryptoOffset).kind :=
      Call.relocate .cryptoOffset e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst783 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-65124) = a.b.child (Call.cryptoOffset).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .cryptoOffset := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst783 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-64224) = a.b.child (Call.cryptoLength).kind :=
      Call.relocate .cryptoLength e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst840 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-65069) = a.b.child (Call.cryptoLength).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .cryptoLength := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst840 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-66256) = a.b.child (Call.cryptoCopy).kind :=
      Call.relocate .cryptoCopy e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst926 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-67187) = a.b.child (Call.cryptoCopy).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .cryptoCopy := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst926 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-48) = a.b.child (Call.cryptoRecord).kind :=
      Call.relocate .cryptoRecord e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst1011 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-1064) = a.b.child (Call.cryptoRecord).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .cryptoRecord := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst1011 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-64) = a.b.child (Call.cryptoMark).kind :=
      Call.relocate .cryptoMark e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst1024 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-1093) = a.b.child (Call.cryptoMark).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .cryptoMark := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst1024 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (2208) = a.b.child (Call.application).kind :=
      Call.relocate .application e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst1107 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(1096) = a.b.child (Call.application).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .application := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst1107 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-240) = a.b.child (Call.pingGate).kind :=
      Call.relocate .pingGate e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst1194 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-1439) = a.b.child (Call.pingGate).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .pingGate := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst1194 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-64) = a.b.child (Call.pingMark).kind :=
      Call.relocate .pingMark e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst1225 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-1294) = a.b.child (Call.pingMark).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .pingMark := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst1225 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
end Quic.FramesOut.X86_64
