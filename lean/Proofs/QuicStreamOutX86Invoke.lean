import Proofs.QuicStreamOutX86CallSites

namespace Quic.StreamOut.X86_64
open X86
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

def callOffset : Call → Nat
  | .lookup => 94
  | .resetGate => 179
  | .resetID => 227
  | .resetCode => 277
  | .resetFinal => 327
  | .resetRecord => 390
  | .resetMark => 399
  | .stopGate => 465
  | .stopID => 513
  | .stopCode => 563
  | .stopRecord => 626
  | .stopMark => 635
  | .creditGate => 715
  | .creditID => 763
  | .creditValue => 816
  | .creditRecord => 871
  | .creditMark => 880
  | .remove => 1004
  | .data => 1258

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
  · have target : a.b.entry + (-67776) = a.b.child (Call.lookup).kind :=
      Call.relocate .lookup e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst94 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-67875) = a.b.child (Call.lookup).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .lookup := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst94 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-3584) = a.b.child (Call.resetGate).kind :=
      Call.relocate .resetGate e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst179 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-3768) = a.b.child (Call.resetGate).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .resetGate := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst179 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-67680) = a.b.child (Call.resetID).kind :=
      Call.relocate .resetID e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst227 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-67912) = a.b.child (Call.resetID).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .resetID := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst227 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-67680) = a.b.child (Call.resetCode).kind :=
      Call.relocate .resetCode e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst277 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-67962) = a.b.child (Call.resetCode).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .resetCode := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst277 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-67680) = a.b.child (Call.resetFinal).kind :=
      Call.relocate .resetFinal e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst327 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-68012) = a.b.child (Call.resetFinal).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .resetFinal := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst327 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (1440) = a.b.child (Call.resetRecord).kind :=
      Call.relocate .resetRecord e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst390 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(1045) = a.b.child (Call.resetRecord).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .resetRecord := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst390 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-3408) = a.b.child (Call.resetMark).kind :=
      Call.relocate .resetMark e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst399 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-3812) = a.b.child (Call.resetMark).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .resetMark := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst399 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-3584) = a.b.child (Call.stopGate).kind :=
      Call.relocate .stopGate e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst465 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-4054) = a.b.child (Call.stopGate).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .stopGate := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst465 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-67680) = a.b.child (Call.stopID).kind :=
      Call.relocate .stopID e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst513 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-68198) = a.b.child (Call.stopID).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .stopID := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst513 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-67680) = a.b.child (Call.stopCode).kind :=
      Call.relocate .stopCode e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst563 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-68248) = a.b.child (Call.stopCode).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .stopCode := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst563 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (1440) = a.b.child (Call.stopRecord).kind :=
      Call.relocate .stopRecord e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst626 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(809) = a.b.child (Call.stopRecord).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .stopRecord := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst626 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-3408) = a.b.child (Call.stopMark).kind :=
      Call.relocate .stopMark e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst635 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-4048) = a.b.child (Call.stopMark).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .stopMark := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst635 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-3584) = a.b.child (Call.creditGate).kind :=
      Call.relocate .creditGate e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst715 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-4304) = a.b.child (Call.creditGate).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .creditGate := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst715 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-67680) = a.b.child (Call.creditID).kind :=
      Call.relocate .creditID e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst763 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-68448) = a.b.child (Call.creditID).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .creditID := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst763 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-67680) = a.b.child (Call.creditValue).kind :=
      Call.relocate .creditValue e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst816 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-68501) = a.b.child (Call.creditValue).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .creditValue := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst816 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (1440) = a.b.child (Call.creditRecord).kind :=
      Call.relocate .creditRecord e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst871 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(564) = a.b.child (Call.creditRecord).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .creditRecord := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst871 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-3408) = a.b.child (Call.creditMark).kind :=
      Call.relocate .creditMark e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst880 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-4293) = a.b.child (Call.creditMark).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .creditMark := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst880 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-20080) = a.b.child (Call.remove).kind :=
      Call.relocate .remove e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst1004 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-21089) = a.b.child (Call.remove).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .remove := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst1004 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (1504) = a.b.child (Call.data).kind :=
      Call.relocate .data e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst1258 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(241) = a.b.child (Call.data).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .data := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst1258 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path

end Quic.StreamOut.X86_64
