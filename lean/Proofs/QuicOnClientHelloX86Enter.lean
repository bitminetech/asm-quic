import Proofs.QuicOnClientHelloX86Clear

namespace Quic.OnClientHello.X86_64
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

theorem unsignedCarry (x y : Val) (f : Flags) :
    Cc.ae.eval (Flags.sub .q x y f) = decide (y.toNat ≤ x.toNat) := by
  have cf : (Flags.sub .q x y f).cf = decide (x.toNat < y.toNat) := by
    simp [Flags.sub,Flags.subCF,Flags.fromResult,Value.uval]
  simp only [Cc.eval,cf]
  by_cases h : y.toNat ≤ x.toNat
  · simp [h,show ¬ x.toNat < y.toNat by omega]
  · simp [h,show x.toNat < y.toNat by omega]

theorem below (x y : Address) (f : Flags) :
    Cc.b.eval (Flags.sub .q x y f) = decide (x.toNat < y.toNat) := by
  have carry := unsignedCarry x y f
  change (!Cc.b.eval (Flags.sub .q x y f)) = _ at carry
  cases eq : Cc.b.eval (Flags.sub .q x y f) <;> rw [eq] at carry <;> simp_all <;> omega

def guardLog (b : Buffers) : List Event :=
  [⟨b.entry+33,3,[]⟩,
   ⟨b.entry+36,3,[]⟩,
   ⟨b.entry+39,6,[]⟩,
   ⟨b.entry+45,4,[]⟩,
   ⟨b.entry+49,6,[]⟩]

theorem guardScope (e : Loaded l a) : Scoped os.profile a.b (guardLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 33)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 36)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 39)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 45)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 49)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

structure Header (a : Invocation os) (s : Cpu) (off : Nat) : Prop where
  exit : ExitAt a s off
  slots : Installed os.profile a.b (bytes a.initial.mem) (bytes s.mem) (clearSlots a.initial)
  conn : s.regs.rbx = a.b.connection
  start : s.regs.rdi = a.b.start
  stop : s.regs.rsi = a.b.stop
  limit : s.regs.r13 = a.b.stop
  work : s.regs.r14 = a.b.work
  tls : s.regs.rbp = a.b.tls
  base : s.regs.r15 = a.b.stateBase
  flags : s.flags.df = false

def enterLog (p : Profile) (b : Buffers) :=
  opening p b ++ guardLog b

theorem enter (e : Loaded l a) (c : Children Cpu) :
    ∃ t, Route engine os.profile a.b c ((enterLog os.profile a.b).map Observation.step) a.initial t ∧
      Header a t (if a.b.input.size < 2 then 2464 else 55) := by
  have len : (a.b.stop-a.b.start).toNat = a.b.input.size :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr e.geometry.ordered)
  obtain ⟨s,init,f,m,sp,p0,conn,start,stop,limit,work,tls,base,_,live,df,amb⟩ := cleared e c
  let u := inst33 s
  let v := inst36 u
  have r0 := at_inst33 e f live p0
  have p1 : u.rip = a.b.entry + 36 := by
    change s.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst36 (s := u) e f live p1
  have p2 : v.rip = a.b.entry + 39 := by
    change u.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst39 (s := v) e f live p2
  have forward : Cc.b.eval v.flags = false := by
    change Cc.b.eval (Flags.sub .q s.regs.rsi s.regs.rdi s.flags) = _
    rw [below,stop,start,decide_eq_false (Nat.not_lt.mpr e.geometry.ordered)]
  let w := {v with rip := v.rip+6}
  rw [inst39,forward,if_neg (by decide)] at r2
  have p3 : w.rip = a.b.entry + 45 := by
    change v.rip+6 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst45 (s := w) e f live p3
  let z := inst45 w
  have p4 : z.rip = a.b.entry + 49 := by
    change w.rip+4 = _
    rw [p3,BitVec.add_assoc];rfl
  have r4 := at_inst49 (s := z) e f live p4
  have path : Path engine os.profile a.b (guardLog a.b) s (inst49 z) := by
    change Path engine os.profile a.b [_] v w at r2
    simpa [observe,guardLog,p0,p1,p2,p3,p4] using r0.append (r1.append (r2.append (r3.append r4)))
  have flag : Cc.b.eval z.flags = decide (a.b.input.size < 2) := by
    change Cc.b.eval (Flags.sub .q (s.regs.rsi-s.regs.rdi) 2 w.flags) = _
    rw [below,stop,start,len];rfl
  have run := init.append (.block path (guardScope e))
  rw [inst49,flag] at run
  by_cases short : a.b.input.size < 2
  · simp only [decide_eq_true_eq,if_pos short] at run ⊢
    have target : z.rip + 6 + 2409 = a.b.entry + 2464 := by
      rw [p4];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+2464) = true :=
      (e.executable _ (e.geometry.site (d := 2464) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨⟨f,live,rfl,sp,amb,m.saved (xs := [(24,0),(8,0),(0,0)])⟩,
      m,conn,start,stop,limit,work,tls,base,df⟩⟩
  · simp only [decide_eq_true_eq,if_neg short] at run ⊢
    have target : z.rip + 6 = a.b.entry + 55 := by
      rw [p4,BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨f,live,rfl,sp,amb,m.saved (xs := [(24,0),(8,0),(0,0)])⟩,
      m,conn,start,stop,limit,work,tls,base,df⟩⟩

end Quic.OnClientHello.X86_64
