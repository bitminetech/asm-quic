import Proofs.QuicCryptoOutX86Front
import Proofs.QuicCryptoOutDescriptor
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

def formLog (p : Buffers) : List Event :=
  [⟨p.entry + 155, 9, [(.write, frameBase p+8,8)]⟩]

theorem formScope (e : Loaded load a) :
    Scoped os.profile a.b (formLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 256 := size os a.b
  refine Scoped.cons (g.observed (d := 155) (w := 9) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, frameBase a.b+8,8) from .inr (frameStore e 8 8 (by decide) (by decide))))) ?_
  exact Scoped.empty

theorem descriptorAddr (os : OS) (b : Buffers) :
    b.descriptor os.profile = frameBase b := by
  cases os <;> simp [Buffers.descriptor, Buffers.fp, Registered.frame,frameBase,Quic.HeapAlloc.X86_64.OS.profile]

theorem offsetAddr (os : OS) (b : Buffers) :
    b.descriptor os.profile + 8 = frameBase b + 8 := by
  rw [descriptorAddr]

structure Formed (a : Invocation os) (s : Cpu) : Prop where
  base : Base a s 164
  held : Held a s
  args : Descriptor os.profile a.b a.x (bytes s.mem)

theorem form (e : Loaded load a) (d : Prepared a s) :
    ∃ z, Runs a (formLog a.b) s z ∧ Formed a z := by
  have c := d.held
  have h := d.base
  have p37 := h.here
  obtain ⟨lo,hi,pos⟩ := e.geometry.descriptorCells
  have loc1 : LocalSlot a (a.b.descriptor os.profile + 8) := by
    rw [descriptorAddr]
    have sz : (frameBase a.b).toNat + 72 ≤ 2^64 := by
      rw [frame_eq _ os]
      have valid := e.geometry.frameValid
      change (a.b.fp os.profile).toNat + Registered.frame os.profile ≤ _ at valid
      rw [show Registered.frame os.profile = 72 by cases os <;> rfl] at valid
      exact valid
    rw [descriptorAddr] at pos
    exact .inr (by omega)
  let u38 := op48c744240800000000 s
  have sp37 : s.regs.rsp = frameBase a.b := h.sp
  have r37 := site37 e p37
  have store1 : u38.mem = s.mem.writeSize .q (a.b.descriptor os.profile + 8) (0) := by
    change s.mem.writeSize .q (s.regs.rsp+8) (0) = _
    rw [sp37,offsetAddr]
  obtain ⟨f38,mem1⟩ := store_at e p37.frame (.inr hi.write) store1
  have p38 : At a u38 164 := by
    refine ⟨?_,p37.live,f38⟩
    change s.rip + 9 = _
    rw [p37.pc,BitVec.add_assoc];rfl
  have arg : Descriptor os.profile a.b a.x (bytes u38.mem) := by
    rw [mem1];exact describe e.geometry d.good d.data (by rw [descriptorAddr];exact c.bank.savedCount)
  have bank : Bank a (bytes u38.mem) := by
    rw [mem1];exact c.bank.store e loc1 _
  have kept : Held a u38 := ⟨bank,c.state,c.msg,c.slot,c.tls,c.ambient,c.r14,c.r15⟩
  simp only [observe,p37.pc,Ea.addr,Ea.offset,Regs.get,Size.bytes,sp37,Bool.false_eq_true,if_false,
    show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _] at r37
  exact ⟨u38,r37,kept.base p38 h.sp,kept,arg⟩

end Quic.CryptoOut.X86_64
