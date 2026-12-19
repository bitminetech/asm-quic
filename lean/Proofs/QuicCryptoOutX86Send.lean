import Proofs.QuicCryptoOutX86Form
import Proofs.QuicCryptoOutWords

namespace Quic.CryptoOut.X86_64

open X86
open Quic.Baseline Quic.CryptoOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def sendLog (p : Buffers) : List Event :=
  [⟨p.entry + 164, 3, []⟩,
   ⟨p.entry + 167, 3, []⟩,
   ⟨p.entry + 170, 4, []⟩,
   ⟨p.entry + 174, 5, [(.write, frameBase p-8,8)]⟩]

theorem sendScope (e : Loaded load a) :
    Scoped os.profile a.b (sendLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 256 := size os a.b
  refine Scoped.cons (g.observed (d := 164) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 167) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 170) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 174) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, frameBase a.b-8,8) from .inr (nested_cell e).1.write))) ?_
  exact Scoped.empty

structure Transfer (a : Invocation os) (s : Cpu) : Prop where
  frame : Framed a s
  held : Held a s
  args : Descriptor os.profile a.b a.x (bytes s.mem)
  live : s.ms = none
  pc : s.rip = a.b.append
  link : s.mem.readSize .q (frameBase a.b-8) = a.b.entry + 179
  sp : s.regs.rsp = frameBase a.b-8
  state : s.regs.rdi = a.b.state + BitVec.ofNat 64 a.x.request.transcript
  msg : s.regs.rsi = a.b.msg
  desc : s.regs.rdx = a.b.descriptor os.profile

theorem send (e : Loaded load a) (d : Formed a s) :
    ∃ t, Runs a (sendLog a.b) s t ∧ Transfer a t := by
  have c := d.held
  have h := d.base
  have p := h.here
  let u39 := op4889ef s
  have r38 := site38 e p
  have p39 : At a u39 167 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u40 := op4c89ee u39
  have r39 := site39 e p39
  have p40 : At a u40 170 := by
    refine ⟨?_,p39.live,p39.frame⟩
    change u39.rip + 3 = _
    rw [p39.pc,BitVec.add_assoc]
    rfl
  let u41 := op488d1424 u40
  have r40 := site40 e p40
  have p41 : At a u41 174 := by
    refine ⟨?_,p40.live,p40.frame⟩
    change u40.rip + 4 = _
    rw [p40.pc,BitVec.add_assoc]
    rfl
  have run := r38.append (r39.append (r40))
  simp only [observe,p.pc,p39.pc,p40.pc,List.cons_append,List.nil_append] at run
  let t := ope8edf7ffff u41
  have target : u41.rip + 5 + (-2067) = a.b.append := by rw [p41.pc];exact append_target e
  have call := site41 e p41 (by rw [target];exact append_canonical e)
  have sp : u41.regs.rsp = frameBase a.b := h.sp
  simp only [observe,p41.pc,sp] at call
  obtain ⟨cell,below⟩ := nested_cell e
  have store : t.mem = s.mem.writeSize .q (frameBase a.b-8) (u41.rip+5) := by rw [←sp];rfl
  obtain ⟨frame,mem⟩ := store_at e p.frame (.inr cell.write) store
  have bank : Bank a (bytes t.mem) := by
    rw [mem];exact c.bank.store e (.inl (Nat.le_of_eq below)) _
  have args : Descriptor os.profile a.b a.x (bytes t.mem) := by
    rw [mem]
    exact d.args.stack e.geometry cell.read (by rw [descriptorAddr];exact Nat.le_of_eq below) _
  refine ⟨t,run.append call,frame,⟨bank,c.state,c.msg,c.slot,c.tls,c.ambient,c.r14,c.r15⟩,args,p.live,target,?_,?_,c.tls,c.msg,?_⟩
  · rw [read_word _ _ cell.fit,mem,wordWritten,p41.pc,BitVec.add_assoc];rfl
  · change u41.regs.rsp - 8 = _
    rw [sp]
  · rw [descriptorAddr];exact h.sp

end Quic.CryptoOut.X86_64
