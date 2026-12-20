import Proofs.QuicOnClientHelloARM64Candidate

namespace Quic.OnClientHello.ARM64
open Quic.Baseline Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.TPRead (Wire)
open Arm64
variable {q : Offers} {mark cur : Address} {payload xs : Wire}

variable {groupId : Nat}

def x25519GateLog (b : Buffers) : List Event :=
  [⟨b.entry+1932,4,[]⟩]

theorem x25519GateScope (e : Loaded l a) : Scoped os.profile a.b (x25519GateLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1932)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem x25519Gate (e : Loaded l a) (c : Children Arm64.State)
    (h : Candidate a s mark payload q 1932 groupId) :
    ∃ t, Route engine os.profile a.b c ((x25519GateLog a.b).map Observation.step) s t ∧
      Candidate a t mark payload q (if q.x25519 then 1944 else 1936) groupId := by
  have g := h
  have f := g.exit
  have p0 : s.pc = a.b.entry + 1932 := f.pc
  have r0 := at_inst1932 e f.frame f.live p0
  have flag : (reg s 23).getLsbD 5 = q.x25519 := by
    rw [g.flags];exact bit_x25519 q
  have run := Route.block (c := c) r0 (x25519GateScope e)
  rw [inst1932,flag] at run
  cases eq : q.x25519
  · simp only [eq,Bool.false_eq_true,if_true,if_false] at run ⊢
    have target : s.pc + 4 = a.b.entry + 1936 := by
      rw [p0];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.data,
      g.conn,g.tls,g.key,g.group,g.length,g.flags,g.params⟩
  · simp only [eq,Bool.false_eq_true,if_true,if_false] at run ⊢
    have target : s.pc + 12 = a.b.entry + 1944 := by
      rw [p0];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.data,
      g.conn,g.tls,g.key,g.group,g.length,g.flags,g.params⟩

def p256GateLog (b : Buffers) : List Event :=
  [⟨b.entry+1940,4,[]⟩]

theorem p256GateScope (e : Loaded l a) : Scoped os.profile a.b (p256GateLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1940)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem p256Gate (e : Loaded l a) (c : Children Arm64.State)
    (h : Candidate a s mark payload q 1940 groupId) :
    ∃ t, Route engine os.profile a.b c ((p256GateLog a.b).map Observation.step) s t ∧
      Candidate a t mark payload q (if q.p256 then 1944 else 1996) groupId := by
  have g := h
  have f := g.exit
  have p0 : s.pc = a.b.entry + 1940 := f.pc
  have r0 := at_inst1940 e f.frame f.live p0
  have flag : (reg s 23).getLsbD 6 = q.p256 := by
    rw [g.flags];exact bit_p256 q
  have run := Route.block (c := c) r0 (p256GateScope e)
  rw [inst1940,flag] at run
  cases eq : q.p256
  · simp only [eq,Bool.false_eq_true,if_true,if_false] at run ⊢
    have target : s.pc + 56 = a.b.entry + 1996 := by
      rw [p0];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.data,
      g.conn,g.tls,g.key,g.group,g.length,g.flags,g.params⟩
  · simp only [eq,Bool.false_eq_true,if_true,if_false] at run ⊢
    have target : s.pc + 4 = a.b.entry + 1944 := by
      rw [p0];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.data,
      g.conn,g.tls,g.key,g.group,g.length,g.flags,g.params⟩

end Quic.OnClientHello.ARM64
