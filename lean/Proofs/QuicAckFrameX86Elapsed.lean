import Proofs.QuicAckFrameX86Space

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
def clockLog (b : Buffers) : List Event :=
  [⟨b.entry + 163,4,[(.read,b.request+8,8)]⟩,
   ⟨b.entry + 167,4,[(.read,b.space+32,8)]⟩,
   ⟨b.entry + 171,2,[]⟩]
def resetLog (b : Buffers) : List Event :=
  [⟨b.entry + 173,2,[]⟩]

def elapsedLog (b : Buffers) (x : Input) := clockLog b ++ (if x.received ≤ x.now then [] else resetLog b)

theorem elapsedStep (e : Loaded l a) (h : Inputs a.b (original a) x)
    (p45 : At a s 163) (q : Accum a x 0 n bs s) :
    ∃ t, Runs a (elapsedLog a.b x) s t ∧ At a t 175 ∧
      Accum a x 0 n bs t ∧ t.regs.rsi = (BitVec.ofNat 64 (elapsed x)) := by
  have stable : Stable os.profile a.b (bytes s.mem) (original a) := fun y hy => p45.frame.outside y hy
  have g := e.geometry
  have clock := h.clockWord g stable
  have recv := h.receivedWord g stable

  have shift : s.regs.rbx + 18446744073709551568#64 = a.b.space + 32 := by
    rw [q.cursor.slot]
    rw [← receivedAddress,BitVec.sub_eq_add_neg];rfl
  have now : s.mem.readSize .q (s.regs.rbp + 8) = BitVec.ofNat 64 x.now := by
    rw [q.cursor.request,read_word _ _ clock.fit,clock.value]
  have time : s.mem.readSize .q (s.regs.rbx + 18446744073709551568#64) = BitVec.ofNat 64 x.received := by
    rw [shift,read_word _ _ recv.fit,recv.value]
  let u46 := op488b7508 s
  have r45 := site45 e p45
  have p46 : At a u46 167 := by
    refine ⟨?_,p45.live,p45.frame⟩
    change s.rip + BitVec.ofNat 64 4 = _
    rw [p45.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u47 := op482b73d0 u46
  have r46 := site46 e p46
  have p47 : At a u47 171 := by
    refine ⟨?_,p46.live,p46.frame⟩
    change u46.rip + BitVec.ofNat 64 4 = _
    rw [p46.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have r47 := site47 e p47
  have path := r45.append (r46.append (r47))
  have rb : u46.regs.rbx + 18446744073709551568#64 = a.b.space + 32 := shift
  have keep : Accum a x 0 n bs u47 := q.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have test : Cc.ae.eval u47.flags = decide (x.received ≤ x.now) := by
    change Cc.ae.eval (Flags.sub .q (s.mem.readSize .q (s.regs.rbp+8))
      (s.mem.readSize .q (s.regs.rbx + 18446744073709551568#64)) u46.flags) = _
    rw [cmpAE,now,time,clockNat h.valid,arrivalNat h.valid]
  simp [observe,Ea.addr,Ea.offset,Regs.get,List.cons_append,List.nil_append,p45.pc,p46.pc,p47.pc,q.cursor.request,rb] at path
  unfold op7302 at path
  simp only [test,decide_eq_true_eq] at path
  by_cases le : x.received ≤ x.now
  · rw [elapsedLog,if_pos le,List.append_nil]
    have addr : u47.rip + 2 + 2 = a.b.entry + BitVec.ofNat 64 175 := by
      rw [p47.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
    have canon : canonical (u47.rip + 2 + 2) = true := by
      rw [addr];exact canonicalAt e (by decide)
    simp only [if_pos le,Cpu.setRipChecked,canon,if_true] at path
    refine ⟨_,path,⟨addr,p47.live,p47.frame⟩,keep.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,?_⟩
    change s.mem.readSize .q (s.regs.rbp+8) - s.mem.readSize .q (s.regs.rbx+18446744073709551568#64) = _
    rw [now,time,elapsedWord le]
  · rw [elapsedLog,if_neg le,elapsedZero le]
    rw [if_neg le] at path
    let u48 := {u47 with rip := u47.rip + 2}
    have p48 : At a u48 173 := by
      refine ⟨?_,p47.live,p47.frame⟩
      change u47.rip + 2 = _
      rw [p47.pc,BitVec.add_assoc];rfl
    have r48 := site48 e p48
    simp only [observe,p48.pc] at r48
    refine ⟨_,path.append r48,⟨?_,p48.live,p48.frame⟩,keep.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,rfl⟩
    change u48.rip + 2 = _
    rw [p48.pc,BitVec.add_assoc];rfl

theorem clockScope (e : Loaded l a) (h : Inputs a.b (original a) x) :
    Scoped os.profile a.b (clockLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 628 := by cases os <;> rfl
  unfold clockLog
  refine Scoped.cons (g.observed (d := 163) (w := 4) (by rw [len];decide) (by decide) (singleAccess ((h.clockWord g (mem := original a) (fun _ _ => rfl)).scope))) ?_
  refine Scoped.cons (g.observed (d := 167) (w := 4) (by rw [len];decide) (by decide) (singleAccess ((h.receivedWord g (mem := original a) (fun _ _ => rfl)).scope))) ?_
  refine Scoped.cons (g.observed (d := 171) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem resetScope (e : Loaded l a) : Scoped os.profile a.b (resetLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 628 := by cases os <;> rfl
  unfold resetLog
  refine Scoped.cons (g.observed (d := 173) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem elapsedScope (e : Loaded l a) (h : Inputs a.b (original a) x) :
    Scoped os.profile a.b (elapsedLog a.b x) := by
  unfold elapsedLog
  apply (clockScope e h).append
  split
  · exact Scoped.empty
  · exact resetScope e

end Quic.AckFrame.X86_64
