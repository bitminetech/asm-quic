import Proofs.QuicCryptoOutX86Reply
import Proofs.QuicCryptoOutFields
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

def installLog (p : Buffers) (slot : Nat) : List Event :=
  [⟨p.entry + 114, 4, [(.write, p.state + BitVec.ofNat 64 slot,8)]⟩,
   ⟨p.entry + 118, 9, [(.write, p.state + BitVec.ofNat 64 slot+8,8)]⟩,
   ⟨p.entry + 127, 9, [(.write, p.state + BitVec.ofNat 64 slot+16,8)]⟩,
   ⟨p.entry + 136, 2, []⟩]

theorem installScope (e : Loaded load a) :
    Scoped os.profile a.b (installLog a.b a.x.request.slot) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 256 := size os a.b
  obtain ⟨a0,a1,a2⟩ := e.input.slots g
  refine Scoped.cons (g.observed (d := 114) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, a.b.state + BitVec.ofNat 64 a.x.request.slot,8) from .inl a0.hit))) ?_
  refine Scoped.cons (g.observed (d := 118) (w := 9) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, a.b.state + BitVec.ofNat 64 a.x.request.slot+8,8) from .inl a1.hit))) ?_
  refine Scoped.cons (g.observed (d := 127) (w := 9) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, a.b.state + BitVec.ofNat 64 a.x.request.slot+16,8) from .inl a2.hit))) ?_
  refine Scoped.cons (g.observed (d := 136) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

structure Prepared (a : Invocation os) (s : Cpu) : Prop where
  base : Base a s 155
  held : Held a s
  data : Mirror a.b.extent (view (bytes s.mem) a.b.state) a.x.prepared
  good : a.x.Proceed

theorem reuseBuffer (e : Loaded load a) (c : Active a s 155) (good : a.x.Enough)
    (present : a.x.payload ≠ 0) : Prepared a s := by
  refine ⟨c.toBase,⟨⟨c.bank,c.savedCount⟩,c.state,c.msg,c.slot,c.tls,c.ambient,c.r14,c.r15⟩,?_,good,?_⟩
  · rw [Input.prepared,if_neg present];exact (c.view.inputs e.geometry e.input).1
  · rw [Input.destination,if_neg present];exact present

theorem install (e : Loaded load a) (d : Reply a s 114) (good : a.x.Enough)
    (missing : a.x.payload = 0) (ok : a.x.allocation.payload ≠ 0) :
    ∃ z, Runs a (installLog a.b a.x.request.slot) s z ∧ Prepared a z := by
  have c := d.held
  have h := d.base
  have go : a.x.Proceed := ⟨good,by rw [Input.destination,if_pos missing];exact ok⟩
  obtain ⟨a0,a1,a2⟩ := e.input.slots e.geometry
  have p29 := h.here
  let u30 := op49890424 s
  have ptr29 : s.regs.r12 = a.b.state + BitVec.ofNat 64 a.x.request.slot := c.slot
  have r29 := site29 e p29
  have store0 : u30.mem = s.mem.writeSize .q (a.b.state + BitVec.ofNat 64 a.x.request.slot) (BitVec.ofNat 64 a.x.allocation.payload) := by
    change s.mem.writeSize .q (s.regs.r12+0) (s.regs.rax) = _
    rw [c.slot,d.pointer,show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _]
  obtain ⟨f30,mem0⟩ := store_at e p29.frame (.inl a0.hit) store0
  have p30 : At a u30 118 := by
    refine ⟨?_,p29.live,f30⟩
    change s.rip + 4 = _
    rw [p29.pc,BitVec.add_assoc];rfl
  let u31 := op49c744240800000000 u30
  have ptr30 : u30.regs.r12 = a.b.state + BitVec.ofNat 64 a.x.request.slot := c.slot
  have r30 := site30 e p30
  have store1 : u31.mem = u30.mem.writeSize .q (a.b.state + BitVec.ofNat 64 a.x.request.slot+8) (0) := by
    change u30.mem.writeSize .q (s.regs.r12+8) (0) = _
    rw [c.slot]
  obtain ⟨f31,mem1⟩ := store_at e p30.frame (.inl a1.hit) store1
  have p31 : At a u31 127 := by
    refine ⟨?_,p30.live,f31⟩
    change u30.rip + 9 = _
    rw [p30.pc,BitVec.add_assoc];rfl
  let u32 := op49c744241000000000 u31
  have ptr31 : u31.regs.r12 = a.b.state + BitVec.ofNat 64 a.x.request.slot := c.slot
  have r31 := site31 e p31
  have store2 : u32.mem = u31.mem.writeSize .q (a.b.state + BitVec.ofNat 64 a.x.request.slot+16) (0) := by
    change u31.mem.writeSize .q (s.regs.r12+16) (0) = _
    rw [c.slot]
  obtain ⟨f32,mem2⟩ := store_at e p31.frame (.inl a2.hit) store2
  have p32 : At a u32 136 := by
    refine ⟨?_,p31.live,f32⟩
    change u31.rip + 9 = _
    rw [p31.pc,BitVec.add_assoc];rfl
  let z := opeb11 u32
  have pc : u32.rip + 2 + 17 = a.b.entry + BitVec.ofNat 64 155 := by rw [p32.pc];unfold buffers;bv_omega
  have r32 := site32 e p32 (by rw [pc];exact canonicalSite e 155 (by decide))
  have run := r29.append (r30.append (r31.append r32))
  simp only [observe,p29.pc,p30.pc,p31.pc,p32.pc,List.cons_append,List.nil_append,
    Ea.addr,Ea.offset,Regs.get,Size.bytes,ptr29,ptr30,ptr31,Bool.false_eq_true,if_false,
    show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _] at run
  rw [mem1,mem0] at mem2
  obtain ⟨state,same⟩ := installFields e.input e.geometry missing d.data (extentBound e) mem2
  have bank : Bank a (bytes z.mem) := c.bank.keep e (fun v hv => same v hv.1)
  have kept : Held a z := ⟨bank,c.state,c.msg,c.slot,c.tls,c.ambient,c.r14,c.r15⟩
  exact ⟨z,run,kept.base ⟨pc,p32.live,f32⟩ h.sp,kept,state,go⟩

end Quic.CryptoOut.X86_64
