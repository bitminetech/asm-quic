import Proofs.QuicAckFrameX86Elapsed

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

variable {bs : List UInt8}
def scaleLog (b : Buffers) : List Event :=
  [⟨b.entry + 175,4,[]⟩,
   ⟨b.entry + 179,7,[]⟩,
   ⟨b.entry + 186,2,[]⟩]
def capLog (b : Buffers) : List Event :=
  [⟨b.entry + 188,5,[]⟩]

def scaledLog (b : Buffers) (x : Input) :=
  scaleLog b ++ (if scaled x ≤ 1073741823 then [] else capLog b)

theorem scaleStep (e : Loaded l a) (h : Inputs a.b (original a) x)
    (p49 : At a s 175) (q : Accum a x 0 n bs s)
    (arg : s.regs.rsi = (BitVec.ofNat 64 (elapsed x))) :
    ∃ t, Runs a (scaledLog a.b x) s t ∧ At a t 193 ∧
      Accum a x 0 n bs t ∧ t.regs.rsi = (BitVec.ofNat 64 (limited x)) := by
  have bound : (1073741823 : Address).toNat = 1073741823 := rfl
  let u50 := op48c1ee03 s
  have r49 := site49 e p49
  have p50 : At a u50 179 := by
    refine ⟨?_,p49.live,p49.frame⟩
    change s.rip + BitVec.ofNat 64 4 = _
    rw [p49.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u51 := op4881feffffff3f u50
  have r50 := site50 e p50
  have p51 : At a u51 186 := by
    refine ⟨?_,p50.live,p50.frame⟩
    change u50.rip + BitVec.ofNat 64 7 = _
    rw [p50.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have r51 := site51 e p51
  have run := r49.append (r50.append (r51))
  have value : u51.regs.rsi = BitVec.ofNat 64 (scaled x) := by
    change s.regs.rsi >>> 3 = _
    rw [arg,scaledWord h.valid]
  have test : Cc.be.eval u51.flags = decide (scaled x ≤ 1073741823) := by
    change Cc.be.eval (Flags.sub .q u51.regs.rsi 1073741823 u50.flags) = _
    rw [cmpBE,value,scaledNat h.valid,bound]
  have keep : Accum a x 0 n bs u51 := q.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  simp only [observe,p49.pc,p50.pc,p51.pc] at run
  unfold op7605 at run
  simp only [test,decide_eq_true_eq] at run
  by_cases le : scaled x ≤ 1073741823
  · rw [scaledLog,if_pos le,List.append_nil,limited,Nat.min_eq_left le]
    have addr : u51.rip + 2 + 5 = a.b.entry + BitVec.ofNat 64 193 := by
      rw [p51.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
    have canon : canonical (u51.rip + 2 + 5) = true := by
      rw [addr];exact canonicalAt e (by decide)
    simp only [if_pos le,Cpu.setRipChecked,canon,if_true] at run
    exact ⟨_,run,⟨addr,p51.live,p51.frame⟩,keep.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,value⟩
  · rw [scaledLog,if_neg le,limited,Nat.min_eq_right (by omega)]
    rw [if_neg le] at run
    let u52 := {u51 with rip := u51.rip + 2}
    have p52 : At a u52 188 := by
      refine ⟨?_,p51.live,p51.frame⟩
      change u51.rip + 2 = _
      rw [p51.pc,BitVec.add_assoc];rfl
    have r52 := site52 e p52
    simp only [observe,p52.pc] at r52
    refine ⟨_,run.append r52,⟨?_,p52.live,p52.frame⟩,keep.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,rfl⟩
    change u52.rip + 5 = _
    rw [p52.pc,BitVec.add_assoc];rfl

theorem scaleScope (e : Loaded l a) : Scoped os.profile a.b (scaleLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 628 := by cases os <;> rfl
  unfold scaleLog
  refine Scoped.cons (g.observed (d := 175) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 179) (w := 7) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 186) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem capScope (e : Loaded l a) : Scoped os.profile a.b (capLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 628 := by cases os <;> rfl
  unfold capLog
  refine Scoped.cons (g.observed (d := 188) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem scaledScope (e : Loaded l a) (x : Input) :
    Scoped os.profile a.b (scaledLog a.b x) := by
  unfold scaledLog
  apply (scaleScope e).append
  split
  · exact Scoped.empty
  · exact capScope e

end Quic.AckFrame.X86_64
