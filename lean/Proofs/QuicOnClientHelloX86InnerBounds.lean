import Proofs.QuicOnClientHelloX86InnerBoundsSites

namespace Quic.OnClientHello.X86_64.Inner
open X86
open Quic.Baseline Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.TPRead (Wire)
variable {q : Offers} {mark cur last : Address} {xs ys : Wire}

def boundsLog (k : InnerField) (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (guardOffset k + 0),3,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (guardOffset k + 3),3,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (guardOffset k + 6),6,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (guardOffset k + 12),4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (guardOffset k + 16),6,[]⟩]

theorem boundsScope (k : InnerField) (e : Loaded l a) : Scoped os.profile a.b (boundsLog k a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := guardOffset k + 0)
    (by rw [size os];cases k <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := guardOffset k + 3)
    (by rw [size os];cases k <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := guardOffset k + 6)
    (by rw [size os];cases k <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := guardOffset k + 12)
    (by rw [size os];cases k <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := guardOffset k + 16)
    (by rw [size os];cases k <;> decide) (by decide) noAccess) ?_
  exact .empty

structure FieldAt (a : Invocation os) (s : Cpu) (off : Nat) (cur last : Address)
    (q : Offers) (mark : Address) : Prop where
  scan : ScanAt a s off q mark
  start : s.regs.rdi = cur
  stop : s.regs.rsi = last

theorem bounds (k : InnerField) (e : Loaded l a) (c : Children Cpu)
    (h : FieldAt a s (guardOffset k) cur last q mark)
    (input : Window a.b (bytes s.mem) cur last xs ys) :
    ∃ t, Route engine os.profile a.b c ((boundsLog k a.b).map Observation.step) s t ∧
      FieldAt a t (if xs.length < 2 then 2464 else wordOffset k.reader) cur last q mark ∧
      bytes t.mem = bytes s.mem ∧ t.regs.r12 = s.regs.r12 := by
  have g := h.scan
  have f := g.exit
  have ordered : cur.toNat ≤ last.toNat := by have := input.extent;omega
  have p0 : s.rip = a.b.entry + BitVec.ofNat 64 (guardOffset k + 0) := f.pc
  have r0 := at_boundStep0 k (s := s) e f.frame f.live p0
  let u1 := boundStep0 s
  have p1 : u1.rip = a.b.entry + BitVec.ofNat 64 (guardOffset k + 3) := by
    change s.rip + 3 = _
    rw [p0];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have r1 := at_boundStep3 k (s := u1) e f.frame f.live p1
  let u2 := boundStep3 u1
  have p2 : u2.rip = a.b.entry + BitVec.ofNat 64 (guardOffset k + 6) := by
    change u1.rip + 3 = _
    rw [p1];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have r2 := at_boundStep6 k (s := u2) e f.frame f.live p2
  have forward : Cc.b.eval u2.flags = false := by
    change Cc.b.eval (Flags.sub .q s.regs.rsi s.regs.rdi s.flags) = _
    rw [below,h.stop,h.start,decide_eq_false (Nat.not_lt.mpr ordered)]
  rw [boundStep6,forward,if_neg (by decide)] at r2
  let u3 := {u2 with rip := u2.rip+6}
  have p3 : u3.rip = a.b.entry + BitVec.ofNat 64 (guardOffset k + 12) := by
    change u2.rip + 6 = _
    rw [p2];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have r3 := at_boundStep12 k (s := u3) e f.frame f.live p3
  let u4 := boundStep12 u3
  have p4 : u4.rip = a.b.entry + BitVec.ofNat 64 (guardOffset k + 16) := by
    change u3.rip + 4 = _
    rw [p3];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have r4 := at_boundStep16 k (s := u4) e f.frame f.live p4
  have path : Path engine os.profile a.b (boundsLog k a.b) s (boundStep16 k u4) := by
    simpa [observe,boundsLog,p0,p1,p2,p3,p4] using r0.append (r1.append (r2.append (r3.append (r4))))
  have flag : Cc.b.eval u4.flags = decide (xs.length < 2) := by
    change Cc.b.eval (Flags.sub .q (s.regs.rsi-s.regs.rdi) 2 u3.flags) = _
    rw [below,h.stop,h.start,input.remaining];rfl
  have run := Route.block (c := c) path (boundsScope k e)
  rw [boundStep16,flag] at run
  by_cases short : xs.length < 2
  · simp only [decide_eq_true_eq,if_pos short] at run ⊢
    have target : u4.rip + 6 + BitVec.ofInt 64 (shortDisp k) =
        a.b.entry + BitVec.ofNat 64 (2464) := by
      rw [p4];simp only [BitVec.add_assoc];cases k <;> rfl
    have canon : canonical (a.b.entry+BitVec.ofNat 64 2464) = true :=
      (e.executable _ (e.geometry.site (d := 2464) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,h.start,h.stop⟩,rfl,rfl⟩
  · simp only [decide_eq_true_eq,if_neg short] at run ⊢
    have target : u4.rip + 6 =
        a.b.entry + BitVec.ofNat 64 (wordOffset k.reader) := by
      rw [p4];simp only [BitVec.add_assoc];cases k <;> rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,h.start,h.stop⟩,rfl,rfl⟩

end Quic.OnClientHello.X86_64.Inner
