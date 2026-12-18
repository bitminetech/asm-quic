import Proofs.QuicPeerStreamRISCV64Tag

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

variable {m : Bytes} {k : Nat}

theorem idAddr (a : Invocation) :
    frameBase (buffers a) + 120 = a.b.lookupOut .linuxRV := by
  unfold Buffers.lookupOut
  change _ = (buffers a).localBase .linuxRV + 8
  rw [← local_address]; bv_omega

theorem tagAddr (a : Invocation) :
    frameBase (buffers a) + 128 = a.b.localBase .linuxRV + 16 := by
  change _ = (buffers a).localBase .linuxRV + 16
  rw [← local_address]; bv_omega

structure Staged (a : Invocation) (m : Bytes) (k : Nat) (s : RAMMachine) extends Shifted a m s where
  pc : s.regs.get? .PC = some (address (buffers a).entry 144)
  bit : HasWord s 18 (BitVec.ofNat 64 (initiator a.input))
  limit : HasWord s 19 (BitVec.ofNat 64 (ordinal a.input))
  current : HasWord s 20 (BitVec.ofNat 64 k)
  prepared : Prepared .linuxRV a.input k (bytes a s)

def stageArgsLog (p : Buffers) : List Event :=
  [⟨p.entry + 140, 4, [(.write,p.lookupOut .linuxRV,8)]⟩,
   ⟨p.entry + 142, 2, [(.write,p.localBase .linuxRV + 16,8)]⟩]

theorem stageArgs (e : Loaded load a) (c : Shifted a m s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 140))
    (bit : HasWord s 18 (BitVec.ofNat 64 (initiator a.input))) (limit : HasWord s 19 (BitVec.ofNat 64 (ordinal a.input)))
    (cur : HasWord s 20 (BitVec.ofNat 64 k)) (stream : HasWord s 10 (BitVec.ofNat 64 (4*k + initiator a.input))) :
    ∃ t, Runs a (stageArgsLog (buffers a)) s t ∧ Staged a m k t := by
  have out := outputCell e
  have tag := tagCell e
  have p51 := c.atPC e (off := 140) pc
  have allow51 : canWrite a.b (a.b.lookupOut .linuxRV) 8 :=
    ⟨.inr (.inr rfl),out.aligned,.inr (.inr out.write)⟩
  have r51 := one_store8 e p51 (by decide) (base := 2) (src := 10)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ (BitVec.ofNat 64 (4*k + initiator a.input)) _ c.sp stream 120 rfl
    (idAddr a) allow51 out.aligned
  let u := storeStep load.actualEntry 140 s (a.physical (a.b.lookupOut .linuxRV)) 8 ((BitVec.ofNat 64 (4*k + initiator a.input)).setWidth (8*8))
  have p52 : At (a := a) load u 142 := r51.2
  obtain ⟨f1,h1⟩ := store_at e c.frame p52.frame (off := 140) (w := BitVec.ofNat 64 (4*k + initiator a.input)) allow51 rfl
  have allow52 : canWrite a.b (a.b.localBase .linuxRV + 16) 8 :=
    ⟨.inr (.inr rfl),tag.aligned,.inr (.inr tag.write)⟩
  have r52 := one_store8 e p52 (by decide) (base := 2) (src := 0)
    (.inr (validReg _ (by decide))) (.inl rfl) _ (0#64) _ (HasWord.storeKeep c.sp) rfl 128 rfl
    (tagAddr a) allow52 tag.aligned
  let v := storeStep load.actualEntry 142 u (a.physical (a.b.localBase .linuxRV + 16)) 8 ((0#64).setWidth (8*8))
  have p53 : At (a := a) load v 144 := r52.2
  obtain ⟨f2,h2⟩ := store_at e f1 p53.frame (off := 142) (w := 0#64) allow52 rfl
  rw [h1] at h2
  obtain ⟨view,spill,prep⟩ := preparedStores e c h2
  refine ⟨v,?_,⟨f2,view,spill,c.sp.storeKeep.storeKeep,c.state.storeKeep.storeKeep,c.output.storeKeep.storeKeep,c.conn.storeKeep.storeKeep,prep.owner⟩,
    ?_,bit.storeKeep.storeKeep,limit.storeKeep.storeKeep,cur.storeKeep.storeKeep,prep⟩
  · have run := r51.1.append r52.1
    have x : s.regs.get? .x2 = some (frameBase (buffers a)) := c.sp
    have y : u.regs.get? .x2 = some (frameBase (buffers a)) := c.sp.storeKeep
    have first : reg s .x2 = frameBase (buffers a) := by simp [reg,x]
    have second : reg u .x2 = frameBase (buffers a) := by simp [reg,y]
    simp only [observe,e.width,first,second,List.cons_append,List.nil_append,idAddr,tagAddr] at run
    unfold stageArgsLog
    rw [e.entry]
    exact run
  · rw [e.entry]; exact p53.pc

end Quic.PeerStream.RISCV64
