import Proofs.QuicTPReadARM64TokenEdge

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

open Quic.HeapAlloc (readLE)

def finalRoleLog (b : Buffers) : List Event :=
  [⟨b.entry+1080,4,[(.read,b.connection+16,8)]⟩,
   ⟨b.entry+1084,4,[]⟩]

theorem finalRoleScope (e : Loaded l a) : Scoped os.profile a.b (finalRoleLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1080)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+16,8))
      (show reads os.profile a.b (a.b.connection+16) 8 from
        .inl (g.connectionRead (d := 16) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 1084)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem finalRoleCheck (e : Loaded l a) (c : Children Arm64.State)
    (h : LoopAt a s 1080 cur [] q) :
    ∃ t, Route engine os.profile a.b c ((finalRoleLog a.b).map Observation.step) s t ∧
      LoopAt a t (if (context (view (bytes a.initial.mem) a.b.connection)).server = false then 1088 else 1108) cur [] q := by
  have p0 := h.pc
  have r0 := requiredOpStep0 e h.frame h.live h.pc
    (by rw [h.conn];exact Framed.read e h.frame _ _ (.inl (e.geometry.connectionRead (d := 16) (by decide))))
  let u := requiredOp0 s
  have pc : u.pc = a.b.entry + 1084 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := requiredOpStep1 (s := u) e h.frame h.live pc
  have path : Path engine os.profile a.b (finalRoleLog a.b) s (requiredOp1 u) := by
    have steps := r0.append r1
    have log : [observe a.b.entry 270 s,observe a.b.entry 271 u] = finalRoleLog a.b := by
      change ([⟨a.b.entry+1080,4,[(.read,reg s 19+16,8)]⟩,⟨a.b.entry+1084,4,[]⟩] : List Event) = _
      rw [h.conn];rfl
    rw [← log];exact steps
  have run := Route.block (c := c) path (finalRoleScope e)
  have val : reg u 9 = BitVec.ofNat 64 (context (view (bytes a.initial.mem) a.b.connection)).server.toNat := by
    change s.mem.read64 (reg s 19+16) = _
    rw [h.conn,read_word _ _ (show (a.b.connection+16).toNat+8 ≤ 2^64 from e.geometry.connectionFit (d := 16) (by decide)),h.mem.roleWord e.geometry e.valid]
  unfold requiredOp1 at run
  simp only [val,roleZero] at run
  by_cases ok : (context (view (bytes a.initial.mem) a.b.connection)).server = false
  · simp only [if_pos ok] at run ⊢
    have target : u.pc + 4 = a.b.entry + 1088 := by
      rw [pc,BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,h.frame,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.seen,h.ambient,h.mem⟩
  · simp only [if_neg ok] at run ⊢
    have target : u.pc + 24 = a.b.entry + 1108 := by
      rw [pc];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,h.frame,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.seen,h.ambient,h.mem⟩


def odcidLog (b : Buffers) : List Event := [⟨b.entry+1088,4,[]⟩]

theorem odcidGuard {cur : Address} {q : Pending} (e : Loaded l a)
    (h : LoopAt a s 1088 cur [] q) (c : Children Arm64.State) :
    ∃ t, Route engine os.profile a.b c ((odcidLog a.b).map Observation.step) s t ∧
      LoopAt a t (if 0 ∈ q.seen then 1092 else 1204) cur [] q := by
  have scope : Scoped os.profile a.b (odcidLog a.b) :=
    .cons (e.geometry.observed (d := 1088) (by rw [size os];decide) (by decide) noAccess) .empty
  refine ⟨_,.block (requiredOpStep2 e h.frame h.live h.pc) scope,?_⟩
  have cond : ((reg s 23).setWidth 32).getLsbD 0 = decide (0 ∈ q.seen) := by
    rw [h.seen,BitVec.getLsbD_setWidth,mask_lookup _ _ (by decide)]
    simp
  unfold requiredOp2
  rw [cond]
  by_cases ok : 0 ∈ q.seen <;> simp only [ok,decide_true,decide_false,Bool.false_eq_true,if_true,if_false]
  · refine ⟨h.frame,h.live,?_,h.sp,h.conn,h.cursor,h.stop,h.seen,h.ambient,h.mem⟩
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  · refine ⟨h.frame,h.live,?_,h.sp,h.conn,h.cursor,h.stop,h.seen,h.ambient,h.mem⟩
    change s.pc + 116 = _
    rw [h.pc,BitVec.add_assoc];rfl

def finalRetryLog (b : Buffers) : List Event :=
  [⟨b.entry+1092,4,[(.read,b.connection+72,8)]⟩,
   ⟨b.entry+1096,4,[]⟩,
   ⟨b.entry+1100,4,[]⟩]

theorem finalRetryScope (e : Loaded l a) : Scoped os.profile a.b (finalRetryLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1092)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+72,8))
      (show reads os.profile a.b (a.b.connection+72) 8 from
        .inl (g.connectionRead (d := 72) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 1096)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1100)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem finalRetryCheck (e : Loaded l a) (c : Children Arm64.State)
    (h : LoopAt a s 1092 cur [] q) :
    ∃ t, Route engine os.profile a.b c ((finalRetryLog a.b).map Observation.step) s t ∧
      LoopAt a t (if (context (view (bytes a.initial.mem) a.b.connection)).retried = false then 1108 else 1104) cur [] q := by
  have p0 := h.pc
  have r0 := requiredOpStep3 e h.frame h.live h.pc
    (by rw [h.conn];exact Framed.read e h.frame _ _ (.inl (e.geometry.connectionRead (d := 72) (by decide))))
  let u := requiredOp3 s
  have pc : u.pc = a.b.entry + 1096 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := requiredOpStep4 (s := u) e h.frame h.live pc
  let w := requiredOp4 u
  have pc' : w.pc = a.b.entry + 1100 := by
    change u.pc + 4 = _
    rw [pc,BitVec.add_assoc];rfl
  have r2 := requiredOpStep5 (s := w) e h.frame h.live pc'
  have path : Path engine os.profile a.b (finalRetryLog a.b) s (requiredOp5 w) := by
    have steps := (r0.append r1).append r2
    have log : [observe a.b.entry 273 s,observe a.b.entry 274 u,observe a.b.entry 275 w] = finalRetryLog a.b := by
      change ([⟨a.b.entry+1092,4,[(.read,reg s 19+72,8)]⟩,⟨a.b.entry+1096,4,[]⟩,⟨a.b.entry+1100,4,[]⟩] : List Event) = _
      rw [h.conn];rfl
    rw [← log];exact steps
  have flag : ConditionHolds .EQ w.pstate = decide ((context (view (bytes a.initial.mem) a.b.connection)).retried = false) := by
    change (s.mem.read64 (reg s 19+72) &&& 2048 == 0) = _
    rw [h.conn,read_word _ _ (show (a.b.connection+72).toNat+8 ≤ 2^64 from
      e.geometry.connectionFit (d := 72) (by decide)),show wordAt (bytes s.mem) (a.b.connection+72) = BitVec.ofNat 64 (readLE (view (bytes a.initial.mem) a.b.connection) 72 8) from h.mem.connectionWord e.geometry (d := 72) (by decide)]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,decide_eq_true_eq,retryClear]
  have run := Route.block (c := c) path (finalRetryScope e)
  unfold requiredOp5 at run
  rw [flag] at run
  by_cases reject : (context (view (bytes a.initial.mem) a.b.connection)).retried = false
  · simp only [decide_eq_true_eq,if_pos reject] at run ⊢
    have target : w.pc + 8 = a.b.entry + 1108 := by
      rw [pc'];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,h.frame,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.seen,h.ambient,h.mem⟩
  · simp only [decide_eq_true_eq,if_neg reject] at run ⊢
    have target : w.pc + 4 = a.b.entry + 1104 := by
      rw [pc'];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,h.frame,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.seen,h.ambient,h.mem⟩

def retryIDLog (b : Buffers) : List Event := [⟨b.entry+1104,4,[]⟩]

theorem retryIDGuard {cur : Address} {q : Pending} (e : Loaded l a)
    (h : LoopAt a s 1104 cur [] q) (c : Children Arm64.State) :
    ∃ t, Route engine os.profile a.b c ((retryIDLog a.b).map Observation.step) s t ∧
      LoopAt a t (if 16 ∈ q.seen then 1108 else 1204) cur [] q := by
  have scope : Scoped os.profile a.b (retryIDLog a.b) :=
    .cons (e.geometry.observed (d := 1104) (by rw [size os];decide) (by decide) noAccess) .empty
  refine ⟨_,.block (requiredOpStep6 e h.frame h.live h.pc) scope,?_⟩
  have cond : ((reg s 23).setWidth 32).getLsbD 16 = decide (16 ∈ q.seen) := by
    rw [h.seen,BitVec.getLsbD_setWidth,mask_lookup _ _ (by decide)]
    simp
  unfold requiredOp6
  rw [cond]
  by_cases ok : 16 ∈ q.seen <;> simp only [ok,decide_true,decide_false,Bool.false_eq_true,if_true,if_false]
  · refine ⟨h.frame,h.live,?_,h.sp,h.conn,h.cursor,h.stop,h.seen,h.ambient,h.mem⟩
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  · refine ⟨h.frame,h.live,?_,h.sp,h.conn,h.cursor,h.stop,h.seen,h.ambient,h.mem⟩
    change s.pc + 100 = _
    rw [h.pc,BitVec.add_assoc];rfl

end Quic.TPRead.ARM64
