import Proofs.QuicAckFrameX86Header

namespace Quic.AckFrame.X86_64

open X86
open Quic.Baseline Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}
    {k : Fin 6} {v : Varint}


variable {x : Input} {i n : Nat}

open Quic.Put24.Contract (Profile)
variable {bs : List UInt8} {r : Interval}

variable {prev : Interval} {rs : List Interval}
def guardLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry + 418,6,[(.read,b.fp p + 8,8)]⟩,
   ⟨b.entry + 424,6,[]⟩]

def nextRange (n : Nat) := if n = 0 then 604 else 430

theorem guardStep (e : Loaded l a) (p107 : At a s 418) (q : Accum a x i n bs s)
    (bound : n ≤ 11) :
    ∃ t, Runs a (guardLog os.profile a.b) s t ∧ At a t (nextRange n) ∧ Accum a x i n bs t := by
  have val : (BitVec.ofNat 64 n).toNat = n := Nat.mod_eq_of_lt (by omega)
  have eq : BitVec.ofNat 64 n = (0 : Address) ↔ n = 0 := by
    rw [← BitVec.toNat_inj,val];rfl
  let u108 := op48837c240800 s
  have r107 := site107 e p107
  have p108 : At a u108 424 := by
    refine ⟨?_,p107.live,p107.frame⟩
    change s.rip + BitVec.ofNat 64 6 = _
    rw [p107.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have r108 := site108 e p108
  have test : Cc.e.eval u108.flags = decide (n = 0) := by
    change Cc.e.eval (Flags.sub .q (s.mem.readSize .q (s.regs.rsp+8)) 0 s.flags) = _
    have neg := cmpNE (BitVec.ofNat 64 n) 0 s.flags
    rw [val] at neg
    rw [Cursor.counter e q.cursor]
    have inv : ∀ f, Cc.e.eval f = !Cc.ne.eval f := by intro f;simp [Cc.eval]
    rw [inv,neg]
    apply Bool.eq_iff_iff.mpr
    simp
  have run := r107.append r108
  simp [observe,Ea.addr,Ea.offset,Regs.get,List.cons_append,List.nil_append,p107.pc,p108.pc,q.cursor.sp] at run
  unfold op0f84ae000000 at run
  simp only [test,decide_eq_true_eq] at run
  rw [nextRange]
  split
  next zero =>
    have addr : u108.rip + 6 + 174 = a.b.entry + BitVec.ofNat 64 604 := by
      rw [p108.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
    have canon : canonical (u108.rip + 6 + 174) = true := by
      rw [addr];exact canonicalAt e (by decide)
    simp only [if_pos zero,Cpu.setRipChecked,canon,if_true] at run
    exact ⟨_,run,⟨addr,p108.live,p108.frame⟩,q.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩
  next nz =>
    rw [if_neg nz] at run
    refine ⟨_,run,⟨?_,p108.live,p108.frame⟩,q.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩
    change u108.rip + 6 = _
    rw [p108.pc,BitVec.add_assoc];rfl

theorem guardScope (e : Loaded l a) :
    Scoped os.profile a.b (guardLog os.profile a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 628 := by cases os <;> rfl
  unfold guardLog
  refine Scoped.cons (g.observed (d := 418) (w := 6) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (counterCell e).read))))) ?_
  refine Scoped.cons (g.observed (d := 424) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

end Quic.AckFrame.X86_64
