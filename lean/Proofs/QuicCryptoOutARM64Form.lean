import Proofs.QuicCryptoOutARM64Front
import Proofs.QuicCryptoOutDescriptor
import Proofs.QuicCryptoOutWords

namespace Quic.CryptoOut.ARM64

open Arm64
open Quic.Baseline Quic.CryptoOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def formLog (p : Buffers) : List Event :=
  [⟨p.entry + 152, 4, [(.write, frameBase p+96,8)]⟩,
   ⟨p.entry + 156, 4, [(.write, frameBase p+104,8)]⟩]

theorem formScope (e : Loaded load a) :
    Scoped os.profile a.b (formLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 268 := size os a.b
  refine Scoped.cons (g.observed (d := 152) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, frameBase a.b+96,8) from .inr (frameStore e 96 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 156) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, frameBase a.b+104,8) from .inr (frameStore e 104 8 (by decide) (by decide))))) ?_
  exact Scoped.empty

theorem descriptorAddr (os : OS) (b : Buffers) :
    b.descriptor os.profile = frameBase b + 96 := by
  cases os <;> rfl

theorem offsetAddr (os : OS) (b : Buffers) :
    b.descriptor os.profile + 8 = frameBase b + 104 := by
  rw [descriptorAddr,BitVec.add_assoc];rfl

structure Formed (a : Invocation os) (s : State) : Prop where
  base : Base a s 160
  held : Held a s
  args : Descriptor os.profile a.b a.x (bytes s.mem)

theorem form (e : Loaded load a) (d : Prepared a s) :
    ∃ z, Runs a (formLog a.b) s z ∧ Formed a z := by
  have c := d.held
  have h := d.base
  have p38 := h.here
  obtain ⟨lo,hi,pos⟩ := e.geometry.descriptorCells
  have loc0 : LocalSlot a (a.b.descriptor os.profile) := by
    have eq : a.b.descriptor os.profile = a.b.allocRequest os.profile := by cases os <;> rfl
    rw [eq];exact (requestLocal e).1
  have loc1 : LocalSlot a (a.b.descriptor os.profile + 8) := by
    unfold LocalSlot at *
    omega
  let u39 := opf90033f7 s
  have sp38 : s.sp = frameBase a.b := h.sp
  have r38 := site38 e p38 (aligned_sp e sp38) (by
    rw [sp38,←descriptorAddr os];exact p38.frame.write e _ _ (.inr lo.write))
  have store0 : u39.mem = s.mem.write64 (a.b.descriptor os.profile) (BitVec.ofNat 64 a.x.request.count) := by
    change s.mem.write64 (s.sp+96) (reg s 23) = _
    rw [sp38,descriptorAddr,c.count]
  obtain ⟨f39,mem0⟩ := store_at e p38.frame (.inr lo.write) store0
  have p39 : At a u39 156 := by
    refine ⟨?_,p38.live,f39⟩
    change s.pc + 4 = _
    rw [p38.pc,BitVec.add_assoc];rfl
  let u40 := opf90037ff u39
  have sp39 : u39.sp = frameBase a.b := h.sp
  have r39 := site39 e p39 (aligned_sp e sp39) (by
    rw [sp39,←offsetAddr os];exact p39.frame.write e _ _ (.inr hi.write))
  have store1 : u40.mem = u39.mem.write64 (a.b.descriptor os.profile + 8) (0) := by
    change u39.mem.write64 (u39.sp+104) (0) = _
    rw [sp39,offsetAddr]
  obtain ⟨f40,mem1⟩ := store_at e p39.frame (.inr hi.write) store1
  have p40 : At a u40 160 := by
    refine ⟨?_,p39.live,f40⟩
    change u39.pc + 4 = _
    rw [p39.pc,BitVec.add_assoc];rfl
  rw [mem0] at mem1
  have arg : Descriptor os.profile a.b a.x (bytes u40.mem) := by
    rw [mem1];exact describe e.geometry d.good (mirrorStack e.geometry d.data lo.read _) (wordWritten _ _ _)
  have bank : Bank a (bytes u40.mem) := by
    rw [mem1];exact (c.bank.store e loc0 _).store e loc1 _
  have kept : Held a u40 := ⟨bank,c.state,c.msg,c.slot,c.tls,c.count,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28⟩
  have path := r38.append r39
  simp only [observe,sp38,sp39,List.cons_append,List.nil_append] at path
  exact ⟨u40,path,kept.base p40 h.sp,kept,arg⟩

end Quic.CryptoOut.ARM64
