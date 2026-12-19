import Proofs.QuicCryptoOutRISCV64Reply
import Proofs.QuicCryptoOutFields
import Proofs.QuicCryptoOutWords

noncomputable section
namespace Quic.CryptoOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.CryptoOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def installLog (p : Buffers) (slot : Nat) : List Event :=
  [⟨p.entry + 98, 4, [(.write, p.state + BitVec.ofNat 64 slot,8)]⟩,
   ⟨p.entry + 102, 4, [(.write, p.state + BitVec.ofNat 64 slot+8,8)]⟩,
   ⟨p.entry + 106, 4, [(.write, p.state + BitVec.ofNat 64 slot+16,8)]⟩,
   ⟨p.entry + 110, 2, []⟩]

theorem installScope (e : Loaded load a) :
    Scoped .linuxRV a.b (installLog a.b a.x.request.slot) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 222 := rfl
  obtain ⟨a0,a1,a2⟩ := e.input.slots g
  refine Scoped.cons (g.observed (d := 98) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write, a.b.state + BitVec.ofNat 64 a.x.request.slot,8) from .inl a0.hit))) ?_
  refine Scoped.cons (g.observed (d := 102) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write, a.b.state + BitVec.ofNat 64 a.x.request.slot+8,8) from .inl a1.hit))) ?_
  refine Scoped.cons (g.observed (d := 106) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write, a.b.state + BitVec.ofNat 64 a.x.request.slot+16,8) from .inl a2.hit))) ?_
  refine Scoped.cons (g.observed (d := 110) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

structure Prepared (a : Invocation) (s : RAMMachine) : Prop where
  base : Base a s 128
  held : Held a s
  data : Mirror a.b.extent (view (bytes a s) a.b.state) a.x.prepared
  good : a.x.Proceed

theorem reuseBuffer (e : Loaded load a) (c : Active a s 128) (good : a.x.Enough)
    (present : a.x.payload ≠ 0) : Prepared a s := by
  refine ⟨c.toBase,⟨⟨c.bank⟩,c.state,c.msg,c.slot,c.tls,c.count⟩,?_,good,?_⟩
  · rw [Input.prepared,if_neg present];exact (c.view.inputs e.geometry e.input).1
  · rw [Input.destination,if_neg present];exact present

theorem install (e : Loaded load a) (d : Reply a s 98) (good : a.x.Enough)
    (missing : a.x.payload = 0) (ok : a.x.allocation.payload ≠ 0) :
    ∃ z, Runs a (installLog a.b a.x.request.slot) s z ∧ Prepared a z := by
  have c := d.held
  have h := d.base
  have go : a.x.Proceed := ⟨good,by rw [Input.destination,if_pos missing];exact ok⟩
  obtain ⟨a0,a1,a2⟩ := e.input.slots e.geometry
  have p37 := h.here
  rw [e.caller] at p37
  have f37 := h.framed
  have ptr37 : HasWord s 19 (a.b.state + BitVec.ofNat 64 a.x.request.slot) := c.slot
  have see37 : reg s .x19 = a.b.state + BitVec.ofNat 64 a.x.request.slot := by
    have val : s.regs.get? .x19 = some (a.b.state + BitVec.ofNat 64 a.x.request.slot) := ptr37
    simp [reg,val]
  have wr37 : canWrite a.b (a.b.state + BitVec.ofNat 64 a.x.request.slot) 8 := ⟨by decide,a0.aligned,.inl a0.hit⟩
  obtain ⟨r37,p38⟩ := one_store8 e p37 (by decide) (base := 19) (src := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ (BitVec.ofNat 64 a.x.allocation.payload) _ ptr37 d.pointer 0 rfl (BitVec.add_zero _) wr37 a0.aligned
  let u38 := storeStep load.actualEntry 98 s (a.physical (a.b.state + BitVec.ofNat 64 a.x.request.slot)) 8 (((BitVec.ofNat 64 a.x.allocation.payload) : Address).setWidth 64)
  change At (a := a) load u38 102 at p38
  obtain ⟨f38,mem0⟩ := store_at e (s := s) f37 p38.frame wr37 (w := BitVec.ofNat 64 a.x.allocation.payload) (off := 98) rfl
  have ptr38 : HasWord u38 19 (a.b.state + BitVec.ofNat 64 a.x.request.slot) := c.slot.storeKeep
  have see38 : reg u38 .x19 = a.b.state + BitVec.ofNat 64 a.x.request.slot := by
    have val : u38.regs.get? .x19 = some (a.b.state + BitVec.ofNat 64 a.x.request.slot) := ptr38
    simp [reg,val]
  have wr38 : canWrite a.b (a.b.state + BitVec.ofNat 64 a.x.request.slot+8) 8 := ⟨by decide,a1.aligned,.inl a1.hit⟩
  obtain ⟨r38,p39⟩ := one_store8 e p38 (by decide) (base := 19) (src := 0)
    (.inr (validReg _ (by decide))) (.inl rfl) _ (0) _ ptr38 rfl 8 rfl rfl wr38 a1.aligned
  let u39 := storeStep load.actualEntry 102 u38 (a.physical (a.b.state + BitVec.ofNat 64 a.x.request.slot+8)) 8 (((0) : Address).setWidth 64)
  change At (a := a) load u39 106 at p39
  obtain ⟨f39,mem1⟩ := store_at e (s := u38) f38 p39.frame wr38 (w := 0) (off := 102) rfl
  have ptr39 : HasWord u39 19 (a.b.state + BitVec.ofNat 64 a.x.request.slot) := c.slot.storeKeep.storeKeep
  have see39 : reg u39 .x19 = a.b.state + BitVec.ofNat 64 a.x.request.slot := by
    have val : u39.regs.get? .x19 = some (a.b.state + BitVec.ofNat 64 a.x.request.slot) := ptr39
    simp [reg,val]
  have wr39 : canWrite a.b (a.b.state + BitVec.ofNat 64 a.x.request.slot+16) 8 := ⟨by decide,a2.aligned,.inl a2.hit⟩
  obtain ⟨r39,p40⟩ := one_store8 e p39 (by decide) (base := 19) (src := 0)
    (.inr (validReg _ (by decide))) (.inl rfl) _ (0) _ ptr39 rfl 16 rfl rfl wr39 a2.aligned
  let u40 := storeStep load.actualEntry 106 u39 (a.physical (a.b.state + BitVec.ofNat 64 a.x.request.slot+16)) 8 (((0) : Address).setWidth 64)
  change At (a := a) load u40 110 at p40
  obtain ⟨f40,mem2⟩ := store_at e (s := u39) f39 p40.frame wr39 (w := 0) (off := 106) rfl
  obtain ⟨r40,p41⟩ := one_jal e p40 (by decide) (dest := 128) 18 rfl (pc_relative _ _ rfl) rfl
  let z := jumpStep load.actualEntry 110 u40 (address load.actualEntry 128)
  have run := r37.append (r38.append (r39.append r40))
  simp only [observe,e.width,List.cons_append,List.nil_append,see37,see38,see39] at run
  rw [mem1,mem0] at mem2
  obtain ⟨state,same⟩ := installFields e.input e.geometry missing d.data (extentBound e) mem2
  have bank : Bank a (bytes a z) := c.bank.keep e (fun v hv => same v hv.1)
  have kept : Held a z := ⟨bank,c.state.storeKeep.storeKeep.storeKeep.jump,c.msg.storeKeep.storeKeep.storeKeep.jump,c.slot.storeKeep.storeKeep.storeKeep.jump,c.tls.storeKeep.storeKeep.storeKeep.jump,c.count.storeKeep.storeKeep.storeKeep.jump⟩
  refine ⟨z,?_,kept.base ?_ h.sp.storeKeep.storeKeep.storeKeep.jump (f40.mem p41.frame rfl),kept,state,go⟩
  · unfold installLog;rw [e.entry];exact run
  · rw [e.caller];exact p41

end Quic.CryptoOut.RISCV64
