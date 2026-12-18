import Proofs.QuicPeerStreamRISCV64Capacity
import Proofs.QuicPeerStreamCount

noncomputable section
namespace Quic.PeerStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

variable {m : Bytes} {i : Nat}

def bumpLog (p : Buffers) {orig : Bytes} (r : Resources p orig) : List Event :=
  [⟨p.entry + 154, 2, []⟩,
   ⟨p.entry + 156, 4, [(.write,connPtr r + 2160,8)]⟩]

theorem bump (e : Loaded load a) (c : Shifted a m s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 154))
    (bit : HasWord s 18 (BitVec.ofNat 64 (initiator a.input))) (limit : HasWord s 19 (BitVec.ofNat 64 (ordinal a.input)))
    (cur : HasWord s 20 (BitVec.ofNat 64 i)) (zero : HasWord s 10 (0)) :
    ∃ t, Runs a (bumpLog (buffers a) a.input) s t ∧ Shifted a (bytes a t) t ∧
      t.regs.get? .PC = some (address (buffers a).entry 160) ∧
      HasWord t 18 (BitVec.ofNat 64 (initiator a.input)) ∧ HasWord t 19 (BitVec.ofNat 64 (ordinal a.input)) ∧
      HasWord t 20 (BitVec.ofNat 64 (i+1)) ∧ HasWord t 10 (0) ∧
      bytes a t = Quic.StreamFree.Registered.written (bytes a s)
        (connPtr a.input + 2160) (BitVec.ofNat 64 (i+1)) := by
  obtain ⟨ok,align⟩ := countCell e.geometry a.input
  have p57 := c.atPC e (off := 154) pc
  have r57 := one_addi e p57 (by decide) (src := 20) (dst := 20)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ cur 1 rfl
  let u58 := regStep load.actualEntry 154 s 20 (BitVec.ofNat 64 i + 1)
  have p58 : At (a := a) load u58 156 := r57.2
  have v58 : HasWord u58 20 (BitVec.ofNat 64 i + 1) := word_set (validReg _ (by decide)) _
  have next : HasWord u58 20 (BitVec.ofNat 64 (i+1)) := by
    rw [BitVec.ofNat_add]; exact v58
  have allow : canWrite a.b (connPtr a.input + 2160) 8 :=
    ⟨.inr (.inr rfl),align,.inr (.inl ok)⟩
  have base : HasWord u58 9 (connPtr a.input + 2040) := c.conn.regKeep (by decide)
  have eq : connPtr a.input + 2040 + 120 = connPtr a.input + 2160 := by bv_omega
  have r58 := one_store8 e p58 (by decide) (base := 9) (src := 20)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ _ base next 120 rfl eq allow align
  let v := storeStep load.actualEntry 156 u58 (a.physical (connPtr a.input + 2160)) 8 ((BitVec.ofNat 64 (i+1)).setWidth (8*8))
  have p59 : At (a := a) load v 160 := r58.2
  obtain ⟨frame,store⟩ := store_at e (c.frame.mem p58.frame rfl) p59.frame (off := 156) (w := BitVec.ofNat 64 (i+1)) allow rfl
  change bytes a v = Quic.StreamFree.Registered.written (bytes a s) _ _ at store
  have spill : Spill (saveBase (buffers a)) (saved a) (bytes a v) := by
    rw [store]
    exact c.spill.keep fun j hj => state_preserves e.geometry ok (save_cell e j hj).read _ _
  have owner : wordAt (bytes a v) (a.b.localBase .linuxRV) = BitVec.ofNat 64 a.input.layout.base.conn := by
    rw [store,state_preserves e.geometry ok (Geometry.inStack e.geometry.locals.1)]
    exact c.owner
  refine ⟨v,?_,⟨frame,fun _ _ => rfl,spill,
    (c.sp.regKeep (by decide)).storeKeep,(c.state.regKeep (by decide)).storeKeep,(c.output.regKeep (by decide)).storeKeep,(c.conn.regKeep (by decide)).storeKeep,owner⟩,?_,
    (bit.regKeep (by decide)).storeKeep,(limit.regKeep (by decide)).storeKeep,next.storeKeep,(zero.regKeep (by decide)).storeKeep,store⟩
  · have run := r57.1.append r58.1
    have x : u58.regs.get? .x9 = some (connPtr a.input + 2040) := base
    have addr : reg u58 .x9 = connPtr a.input + 2040 := by simp [reg,x]
    simp only [observe,e.width,addr,eq,List.cons_append,List.nil_append] at run
    unfold bumpLog
    rw [e.entry]; exact run
  · rw [e.entry]; exact p59.pc

end Quic.PeerStream.RISCV64
