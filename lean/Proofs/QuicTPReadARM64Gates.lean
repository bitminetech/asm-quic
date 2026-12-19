import Proofs.QuicTPReadARM64GateSites
import Proofs.QuicTPReadGate

namespace Quic.TPRead.ARM64
open Quic.Baseline Quic.TPRead.Registered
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

open Quic.Vget (relativeAddress)
open Arm64
variable {t : Arm64.State}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

theorem MarkedAt.note (h : MarkedAt a s i cur wire q key)
    (known : key ≤ 16) (fresh : key ∉ q.seen) (other : key ≠ 2) :
    LoopAt a s i cur wire {q with seen := key :: q.seen} :=
  ⟨h.frame,h.live,h.pc,h.sp,h.conn,h.cursor,h.stop,h.seen,h.ambient,
    h.mem.note known fresh other⟩

def migrationLog (b : Buffers) : List Event :=
  [⟨b.entry+880,4,[]⟩]

theorem migrationScope (e : Loaded l a) : Scoped os.profile a.b (migrationLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 880)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def migrationPassLog (b : Buffers) : List Event :=
  [⟨b.entry+884,4,[]⟩]

theorem migrationPassScope (e : Loaded l a) : Scoped os.profile a.b (migrationPassLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 884)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem migrationCheck (e : Loaded l a) (c : Children Arm64.State)
    (h : LoopAt a s 880 cur wire q)
    (len : reg s 25 = BitVec.ofNat 64 n.val)
    (finish : reg s 26 = last) :
    ∃ t, Route engine os.profile a.b c ((migrationLog a.b).map Observation.step) s t ∧
      LoopAt a t (if n.val = 0 then 884 else 1204) cur wire q ∧
      reg t 26 = last := by
  have p0 := h.pc
  have r0 := gateOpStep0 e h.frame h.live h.pc
  have path : Path engine os.profile a.b (migrationLog a.b) s (gateOp0 s) := by
    exact r0
  have run := Route.block (c := c) path (migrationScope e)
  unfold gateOp0 at run
  simp only [len,lengthZero] at run
  by_cases ok : n.val = 0
  · simp only [if_pos ok] at run ⊢
    have target : s.pc + 4 = a.b.entry + 884 := by
      rw [p0,BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.seen,h.ambient,h.mem⟩,finish⟩
  · simp only [if_neg ok] at run ⊢
    have target : s.pc + 324 = a.b.entry + 1204 := by
      rw [p0];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.seen,h.ambient,h.mem⟩,finish⟩

theorem migrationPass (e : Loaded l a) (c : Children Arm64.State)
    (h : LoopAt a s 884 cur wire q) (finish : reg s 26 = last) :
    ∃ t, Route engine os.profile a.b c ((migrationPassLog a.b).map Observation.step) s t ∧
      LoopAt a t 1068 cur wire q ∧ reg t 26 = last := by
  have step := gateOpStep1 e h.frame h.live h.pc
  have path : Path engine os.profile a.b (migrationPassLog a.b) s (gateOp1 s) := by
    exact step
  have run := Route.block (c := c) path (migrationPassScope e)
  have target : s.pc + 184 = a.b.entry + 1068 := by
    rw [h.pc];simp only [BitVec.add_assoc];rfl
  rw [gateOp1,target] at run
  exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
    h.seen,h.ambient,h.mem⟩,finish⟩

def preferredLog (b : Buffers) : List Event :=
  [⟨b.entry+888,4,[(.read,b.connection+16,8)]⟩,
   ⟨b.entry+892,4,[]⟩]

theorem preferredScope (e : Loaded l a) : Scoped os.profile a.b (preferredLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 888)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+16,8))
      (show reads os.profile a.b (a.b.connection+16) 8 from
        .inl (g.connectionRead (d := 16) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 892)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def preferredPassLog (b : Buffers) : List Event :=
  [⟨b.entry+896,4,[]⟩]

theorem preferredPassScope (e : Loaded l a) : Scoped os.profile a.b (preferredPassLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 896)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem preferredCheck (e : Loaded l a) (c : Children Arm64.State)
    (h : LoopAt a s 888 cur wire q)
    (finish : reg s 26 = last) :
    ∃ t, Route engine os.profile a.b c ((preferredLog a.b).map Observation.step) s t ∧
      LoopAt a t (if (context (view (bytes a.initial.mem) a.b.connection)).server = false then 896 else 1204) cur wire q ∧
      reg t 26 = last := by
  have p0 := h.pc
  have r0 := gateOpStep2 e h.frame h.live h.pc
    (by rw [h.conn];exact Framed.read e h.frame _ _ (.inl (e.geometry.connectionRead (d := 16) (by decide))))
  let u := gateOp2 s
  have pc : u.pc = a.b.entry + 892 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := gateOpStep3 (s := u) e h.frame h.live pc
  have path : Path engine os.profile a.b (preferredLog a.b) s (gateOp3 u) := by
    have steps := r0.append r1
    have log : [observe a.b.entry 222 s,observe a.b.entry 223 u] = preferredLog a.b := by
      change ([⟨a.b.entry+888,4,[(.read,reg s 19+16,8)]⟩,⟨a.b.entry+892,4,[]⟩] : List Event) = _
      rw [h.conn];rfl
    rw [← log];exact steps
  have run := Route.block (c := c) path (preferredScope e)
  have val : reg u 9 = BitVec.ofNat 64 (context (view (bytes a.initial.mem) a.b.connection)).server.toNat := by
    change s.mem.read64 (reg s 19+16) = _
    rw [h.conn,read_word _ _ (show (a.b.connection+16).toNat+8 ≤ 2^64 from e.geometry.connectionFit (d := 16) (by decide)),h.mem.roleWord e.geometry e.valid]
  unfold gateOp3 at run
  simp only [val,roleZero] at run
  by_cases ok : (context (view (bytes a.initial.mem) a.b.connection)).server = false
  · simp only [if_pos ok] at run ⊢
    have target : u.pc + 4 = a.b.entry + 896 := by
      rw [pc,BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.seen,h.ambient,h.mem⟩,finish⟩
  · simp only [if_neg ok] at run ⊢
    have target : u.pc + 312 = a.b.entry + 1204 := by
      rw [pc];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.seen,h.ambient,h.mem⟩,finish⟩

theorem preferredPass (e : Loaded l a) (c : Children Arm64.State)
    (h : LoopAt a s 896 cur wire q) (finish : reg s 26 = last) :
    ∃ t, Route engine os.profile a.b c ((preferredPassLog a.b).map Observation.step) s t ∧
      LoopAt a t 1068 cur wire q ∧ reg t 26 = last := by
  have step := gateOpStep4 e h.frame h.live h.pc
  have path : Path engine os.profile a.b (preferredPassLog a.b) s (gateOp4 s) := by
    exact step
  have run := Route.block (c := c) path (preferredPassScope e)
  have target : s.pc + 172 = a.b.entry + 1068 := by
    rw [h.pc];simp only [BitVec.add_assoc];rfl
  rw [gateOp4,target] at run
  exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
    h.seen,h.ambient,h.mem⟩,finish⟩

end Quic.TPRead.ARM64
