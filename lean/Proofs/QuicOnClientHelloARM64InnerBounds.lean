import Proofs.QuicOnClientHelloARM64InnerBoundsSites

namespace Quic.OnClientHello.ARM64.Inner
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
variable {q : Offers} {mark cur last : Address} {xs ys : Wire}

def boundsLog (k : InnerField) (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (guardOffset k + 0),4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (guardOffset k + 4),4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (guardOffset k + 8),4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (guardOffset k + 12),4,[]⟩]

theorem boundsScope (k : InnerField) (e : Loaded l a) : Scoped os.profile a.b (boundsLog k a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := guardOffset k + 0)
    (by rw [size os];cases k <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := guardOffset k + 4)
    (by rw [size os];cases k <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := guardOffset k + 8)
    (by rw [size os];cases k <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := guardOffset k + 12)
    (by rw [size os];cases k <;> decide) (by decide) noAccess) ?_
  exact .empty

structure FieldAt (a : Invocation os) (s : Arm64.State) (off : Nat) (cur last : Address)
    (q : Offers) (mark : Address) : Prop where
  scan : ScanAt a s off q mark
  start : reg s 0 = cur
  stop : reg s 1 = last

theorem bounds (k : InnerField) (e : Loaded l a) (c : Children Arm64.State)
    (h : FieldAt a s (guardOffset k) cur last q mark)
    (input : Window a.b (bytes s.mem) cur last xs ys) :
    ∃ t, Route engine os.profile a.b c ((boundsLog k a.b).map Observation.step) s t ∧
      FieldAt a t (if xs.length < 2 then 1972 else wordOffset k.reader) cur last q mark ∧
      bytes t.mem = bytes s.mem ∧ reg t 21 = reg s 21 ∧ reg t 25 = reg s 25 := by
  have g := h.scan
  have f := g.exit
  have ordered : cur.toNat ≤ last.toNat := by have := input.extent;omega
  have p0 : s.pc = a.b.entry + BitVec.ofNat 64 (guardOffset k + 0) := f.pc
  have r0 := at_boundStep0 k (s := s) e f.frame f.live p0
  let u1 := boundStep0 s
  have p1 : u1.pc = a.b.entry + BitVec.ofNat 64 (guardOffset k + 4) := by
    change s.pc + 4 = _
    rw [p0];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have r1 := at_boundStep4 k (s := u1) e f.frame f.live p1
  have forward : ConditionHolds .CC u1.pstate = false := by
    change ConditionHolds .CC (AddWithCarry64 (reg s 1) (~~~reg s 0) true).2 = _
    rw [unsignedBelow,h.stop,h.start,decide_eq_false (Nat.not_lt.mpr ordered)]
  rw [boundStep4,forward,if_neg (by decide)] at r1
  let u2 := {u1 with pc := u1.pc+4}
  have p2 : u2.pc = a.b.entry + BitVec.ofNat 64 (guardOffset k + 8) := by
    change u1.pc + 4 = _
    rw [p1];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have r2 := at_boundStep8 k (s := u2) e f.frame f.live p2
  let u3 := boundStep8 u2
  have p3 : u3.pc = a.b.entry + BitVec.ofNat 64 (guardOffset k + 12) := by
    change u2.pc + 4 = _
    rw [p2];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have r3 := at_boundStep12 k (s := u3) e f.frame f.live p3
  have path : Path engine os.profile a.b (boundsLog k a.b) s (boundStep12 k u3) := by
    cases k <;> exact r0.append (r1.append (r2.append (r3)))
  have flag : ConditionHolds .CC u3.pstate = decide (xs.length < 2) := by
    change ConditionHolds .CC (AddWithCarry64 (reg s 1-reg s 0) (~~~2#64) true).2 = _
    rw [unsignedBelow,h.stop,h.start,input.remaining];rfl
  have run := Route.block (c := c) path (boundsScope k e)
  rw [boundStep12,flag] at run
  by_cases short : xs.length < 2
  · simp only [decide_eq_true_eq,if_pos short] at run ⊢
    have target : u3.pc + shortDisp k =
        a.b.entry + BitVec.ofNat 64 (1972) := by
      rw [p3];simp only [BitVec.add_assoc];cases k <;> rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,h.start,h.stop⟩,rfl,rfl,rfl⟩
  · simp only [decide_eq_true_eq,if_neg short] at run ⊢
    have target : u3.pc + 4 =
        a.b.entry + BitVec.ofNat 64 (wordOffset k.reader) := by
      rw [p3];simp only [BitVec.add_assoc];cases k <;> rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,h.start,h.stop⟩,rfl,rfl,rfl⟩

end Quic.OnClientHello.ARM64.Inner
