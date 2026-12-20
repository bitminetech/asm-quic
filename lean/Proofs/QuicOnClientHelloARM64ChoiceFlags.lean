import Proofs.QuicOnClientHelloARM64ChoiceSites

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

structure FlagsAt (a : Invocation os) (s : Arm64.State)
    (pc : Nat) (q : Offers) (mark : Address) : Prop where
  scan : ScanAt a s pc q mark

def tls13GateLog (b : Buffers) : List Event :=
  [⟨b.entry+1868,4,[]⟩]

theorem tls13GateScope (e : Loaded l a) : Scoped os.profile a.b (tls13GateLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1868)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem tls13Gate (e : Loaded l a) (c : Children Arm64.State)
    (h : FlagsAt a s 1868 q mark) :
    ∃ t, Route engine os.profile a.b c ((tls13GateLog a.b).map Observation.step) s t ∧
      FlagsAt a t (if q.tls13 then 1872 else 1988) q mark := by
  have g := h.scan
  have f := g.exit
  have p0 : s.pc = a.b.entry + 1868 := f.pc
  have r0 := at_inst1868 e f.frame f.live p0
  have flag : (reg s 23).getLsbD 0 = q.tls13 := by
    rw [g.flags];exact bit_tls13 q
  have run := Route.block (c := c) r0 (tls13GateScope e)
  rw [inst1868,flag] at run
  cases eq : q.tls13
  · simp only [eq,Bool.false_eq_true,if_false] at run ⊢
    have target : s.pc + 120 = a.b.entry + 1988 := by
      rw [p0];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩⟩⟩
  · simp only [eq,if_true] at run ⊢
    have target : s.pc + 4 = a.b.entry + 1872 := by
      rw [p0];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩⟩⟩

def cipherGateLog (b : Buffers) : List Event :=
  [⟨b.entry+1872,4,[]⟩]

theorem cipherGateScope (e : Loaded l a) : Scoped os.profile a.b (cipherGateLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1872)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem cipherGate (e : Loaded l a) (c : Children Arm64.State)
    (h : FlagsAt a s 1872 q mark) :
    ∃ t, Route engine os.profile a.b c ((cipherGateLog a.b).map Observation.step) s t ∧
      FlagsAt a t (if q.cipher then 1876 else 1996) q mark := by
  have g := h.scan
  have f := g.exit
  have p0 : s.pc = a.b.entry + 1872 := f.pc
  have r0 := at_inst1872 e f.frame f.live p0
  have flag : (reg s 23).getLsbD 1 = q.cipher := by
    rw [g.flags];exact bit_cipher q
  have run := Route.block (c := c) r0 (cipherGateScope e)
  rw [inst1872,flag] at run
  cases eq : q.cipher
  · simp only [eq,Bool.false_eq_true,if_false] at run ⊢
    have target : s.pc + 124 = a.b.entry + 1996 := by
      rw [p0];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩⟩⟩
  · simp only [eq,if_true] at run ⊢
    have target : s.pc + 4 = a.b.entry + 1876 := by
      rw [p0];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩⟩⟩

def signatureGateLog (b : Buffers) : List Event :=
  [⟨b.entry+1876,4,[]⟩]

theorem signatureGateScope (e : Loaded l a) : Scoped os.profile a.b (signatureGateLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1876)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem signatureGate (e : Loaded l a) (c : Children Arm64.State)
    (h : FlagsAt a s 1876 q mark) :
    ∃ t, Route engine os.profile a.b c ((signatureGateLog a.b).map Observation.step) s t ∧
      FlagsAt a t (if q.signature then 1880 else 1996) q mark := by
  have g := h.scan
  have f := g.exit
  have p0 : s.pc = a.b.entry + 1876 := f.pc
  have r0 := at_inst1876 e f.frame f.live p0
  have flag : (reg s 23).getLsbD 2 = q.signature := by
    rw [g.flags];exact bit_signature q
  have run := Route.block (c := c) r0 (signatureGateScope e)
  rw [inst1876,flag] at run
  cases eq : q.signature
  · simp only [eq,Bool.false_eq_true,if_false] at run ⊢
    have target : s.pc + 120 = a.b.entry + 1996 := by
      rw [p0];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩⟩⟩
  · simp only [eq,if_true] at run ⊢
    have target : s.pc + 4 = a.b.entry + 1880 := by
      rw [p0];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩⟩⟩

def alpnGateLog (b : Buffers) : List Event :=
  [⟨b.entry+1880,4,[]⟩]

theorem alpnGateScope (e : Loaded l a) : Scoped os.profile a.b (alpnGateLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1880)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem alpnGate (e : Loaded l a) (c : Children Arm64.State)
    (h : FlagsAt a s 1880 q mark) :
    ∃ t, Route engine os.profile a.b c ((alpnGateLog a.b).map Observation.step) s t ∧
      FlagsAt a t (if q.alpn then 1884 else 2004) q mark := by
  have g := h.scan
  have f := g.exit
  have p0 : s.pc = a.b.entry + 1880 := f.pc
  have r0 := at_inst1880 e f.frame f.live p0
  have flag : (reg s 23).getLsbD 3 = q.alpn := by
    rw [g.flags];exact bit_alpn q
  have run := Route.block (c := c) r0 (alpnGateScope e)
  rw [inst1880,flag] at run
  cases eq : q.alpn
  · simp only [eq,Bool.false_eq_true,if_false] at run ⊢
    have target : s.pc + 124 = a.b.entry + 2004 := by
      rw [p0];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩⟩⟩
  · simp only [eq,if_true] at run ⊢
    have target : s.pc + 4 = a.b.entry + 1884 := by
      rw [p0];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩⟩⟩

def paramsGateLog (b : Buffers) : List Event :=
  [⟨b.entry+1884,4,[]⟩]

theorem paramsGateScope (e : Loaded l a) : Scoped os.profile a.b (paramsGateLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1884)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem paramsGate (e : Loaded l a) (c : Children Arm64.State)
    (h : FlagsAt a s 1884 q mark) :
    ∃ t, Route engine os.profile a.b c ((paramsGateLog a.b).map Observation.step) s t ∧
      FlagsAt a t (if q.params.isSome then 1888 else 2020) q mark := by
  have g := h.scan
  have f := g.exit
  have p0 : s.pc = a.b.entry + 1884 := f.pc
  have r0 := at_inst1884 e f.frame f.live p0
  have flag : (reg s 23).getLsbD 4 = q.params.isSome := by
    rw [g.flags];exact bit_params q
  have run := Route.block (c := c) r0 (paramsGateScope e)
  rw [inst1884,flag] at run
  cases eq : q.params.isSome
  · simp only [eq,Bool.false_eq_true,if_false] at run ⊢
    have target : s.pc + 136 = a.b.entry + 2020 := by
      rw [p0];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩⟩⟩
  · simp only [eq,if_true] at run ⊢
    have target : s.pc + 4 = a.b.entry + 1888 := by
      rw [p0];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩⟩⟩

def shareGateLog (b : Buffers) : List Event :=
  [⟨b.entry+1888,4,[]⟩]

theorem shareGateScope (e : Loaded l a) : Scoped os.profile a.b (shareGateLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1888)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem shareGate (e : Loaded l a) (c : Children Arm64.State)
    (h : FlagsAt a s 1888 q mark) :
    ∃ t, Route engine os.profile a.b c ((shareGateLog a.b).map Observation.step) s t ∧
      FlagsAt a t (if q.share.isSome then 1892 else 1916) q mark := by
  have g := h.scan
  have f := g.exit
  have p0 : s.pc = a.b.entry + 1888 := f.pc
  have r0 := at_inst1888 e f.frame f.live p0
  have flag : (reg s 23).getLsbD 7 = q.share.isSome := by
    rw [g.flags];exact bit_share q
  have run := Route.block (c := c) r0 (shareGateScope e)
  rw [inst1888,flag] at run
  cases eq : q.share.isSome
  · simp only [eq,Bool.false_eq_true,if_false] at run ⊢
    have target : s.pc + 28 = a.b.entry + 1916 := by
      rw [p0];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩⟩⟩
  · simp only [eq,if_true] at run ⊢
    have target : s.pc + 4 = a.b.entry + 1892 := by
      rw [p0];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩⟩⟩

end Quic.OnClientHello.ARM64
