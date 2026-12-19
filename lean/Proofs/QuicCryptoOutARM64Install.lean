import Proofs.QuicCryptoOutARM64Reply
import Proofs.QuicCryptoOutFields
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

def installLog (p : Buffers) (slot : Nat) : List Event :=
  [⟨p.entry + 116, 4, [(.write, p.state + BitVec.ofNat 64 slot,8)]⟩,
   ⟨p.entry + 120, 4, [(.write, p.state + BitVec.ofNat 64 slot+8,8)]⟩,
   ⟨p.entry + 124, 4, [(.write, p.state + BitVec.ofNat 64 slot+16,8)]⟩,
   ⟨p.entry + 128, 4, []⟩]

theorem installScope (e : Loaded load a) :
    Scoped os.profile a.b (installLog a.b a.x.request.slot) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 268 := size os a.b
  obtain ⟨a0,a1,a2⟩ := e.input.slots g
  refine Scoped.cons (g.observed (d := 116) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, a.b.state + BitVec.ofNat 64 a.x.request.slot,8) from .inl a0.hit))) ?_
  refine Scoped.cons (g.observed (d := 120) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, a.b.state + BitVec.ofNat 64 a.x.request.slot+8,8) from .inl a1.hit))) ?_
  refine Scoped.cons (g.observed (d := 124) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, a.b.state + BitVec.ofNat 64 a.x.request.slot+16,8) from .inl a2.hit))) ?_
  refine Scoped.cons (g.observed (d := 128) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

structure Prepared (a : Invocation os) (s : State) : Prop where
  base : Base a s 152
  held : Held a s
  data : Mirror a.b.extent (view (bytes s.mem) a.b.state) a.x.prepared
  good : a.x.Proceed

theorem reuseBuffer (e : Loaded load a) (c : Active a s 152) (good : a.x.Enough)
    (present : a.x.payload ≠ 0) : Prepared a s := by
  refine ⟨c.toBase,⟨⟨c.bank⟩,c.state,c.msg,c.slot,c.tls,c.count,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28⟩,?_,good,?_⟩
  · rw [Input.prepared,if_neg present];exact (c.view.inputs e.geometry e.input).1
  · rw [Input.destination,if_neg present];exact present

theorem install (e : Loaded load a) (d : Reply a s 116) (good : a.x.Enough)
    (missing : a.x.payload = 0) (ok : a.x.allocation.payload ≠ 0) :
    ∃ z, Runs a (installLog a.b a.x.request.slot) s z ∧ Prepared a z := by
  have c := d.held
  have h := d.base
  have go : a.x.Proceed := ⟨good,by rw [Input.destination,if_pos missing];exact ok⟩
  obtain ⟨a0,a1,a2⟩ := e.input.slots e.geometry
  have p29 := h.here
  let u30 := opf90002a9 s
  have ptr29 : reg s 21 = a.b.state + BitVec.ofNat 64 a.x.request.slot := c.slot
  have r29 := site29 e p29 (by rw [ptr29];exact p29.frame.write e _ _ (.inl a0.hit))
  have store0 : u30.mem = s.mem.write64 (a.b.state + BitVec.ofNat 64 a.x.request.slot) (BitVec.ofNat 64 a.x.allocation.payload) := by
    change s.mem.write64 (reg s 21) (reg s 9) = _
    rw [c.slot,d.pointer]
  obtain ⟨f30,mem0⟩ := store_at e p29.frame (.inl a0.hit) store0
  have p30 : At a u30 120 := by
    refine ⟨?_,p29.live,f30⟩
    change s.pc + 4 = _
    rw [p29.pc,BitVec.add_assoc];rfl
  let u31 := opf90006bf u30
  have ptr30 : reg u30 21 = a.b.state + BitVec.ofNat 64 a.x.request.slot := c.slot
  have r30 := site30 e p30 (by rw [ptr30];exact p30.frame.write e _ _ (.inl a1.hit))
  have store1 : u31.mem = u30.mem.write64 (a.b.state + BitVec.ofNat 64 a.x.request.slot+8) (0) := by
    change u30.mem.write64 (reg s 21+8) (0) = _
    rw [c.slot]
  obtain ⟨f31,mem1⟩ := store_at e p30.frame (.inl a1.hit) store1
  have p31 : At a u31 124 := by
    refine ⟨?_,p30.live,f31⟩
    change u30.pc + 4 = _
    rw [p30.pc,BitVec.add_assoc];rfl
  let u32 := opf9000abf u31
  have ptr31 : reg u31 21 = a.b.state + BitVec.ofNat 64 a.x.request.slot := c.slot
  have r31 := site31 e p31 (by rw [ptr31];exact p31.frame.write e _ _ (.inl a2.hit))
  have store2 : u32.mem = u31.mem.write64 (a.b.state + BitVec.ofNat 64 a.x.request.slot+16) (0) := by
    change u31.mem.write64 (reg s 21+16) (0) = _
    rw [c.slot]
  obtain ⟨f32,mem2⟩ := store_at e p31.frame (.inl a2.hit) store2
  have p32 : At a u32 128 := by
    refine ⟨?_,p31.live,f32⟩
    change u31.pc + 4 = _
    rw [p31.pc,BitVec.add_assoc];rfl
  let z := op14000006 u32
  have pc : u32.pc + 24 = a.b.entry + BitVec.ofNat 64 152 := by rw [p32.pc,BitVec.add_assoc];rfl
  have r32 := site32 e p32
  have run := r29.append (r30.append (r31.append r32))
  simp only [observe,ptr29,ptr30,ptr31,List.cons_append,List.nil_append] at run
  rw [mem1,mem0] at mem2
  obtain ⟨state,same⟩ := installFields e.input e.geometry missing d.data (extentBound e) mem2
  have bank : Bank a (bytes z.mem) := c.bank.keep e (fun v hv => same v hv.1)
  have kept : Held a z := ⟨bank,c.state,c.msg,c.slot,c.tls,c.count,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28⟩
  exact ⟨z,run,kept.base ⟨pc,p32.live,f32⟩ h.sp,kept,state,go⟩

end Quic.CryptoOut.ARM64
