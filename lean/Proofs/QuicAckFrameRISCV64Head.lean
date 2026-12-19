import Proofs.QuicAckFrameRISCV64Counter

noncomputable section
namespace Quic.AckFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {v : Varint}


variable {x : Input} {i n : Nat}

structure Ready (l : Load .linuxRV) (a : Invocation) (k : Fin 6) (v : Varint) (off : Nat) (s : RAMMachine) : Prop where
  position : At (a := a) l s (putBegin k)
  value : HasWord s 11 (number v)
  dst : HasWord s 10 (dest a.b off)

def tagLog (b : Buffers) (x : Input) : List Event :=
  [⟨b.entry + 76,fetchWidth (address b.entry 76) 76,[(.write,dest b x.start,1)]⟩,
   ⟨b.entry + 80,fetchWidth (address b.entry 80) 80,[]⟩,
   ⟨b.entry + 82,fetchWidth (address b.entry 82) 82,[(.read,rangeAt b 0 + 8,8)]⟩]

theorem tag (e : Loaded l a) (h : Inputs a.b (original a) x) (ok : 40 ≤ room x)
    (p28 : At (a := a) l s 76) (q : ToTag a x s) :
    ∃ t, Runs a (tagLog a.b x) s t ∧ Ready l a 0 x.first.high (x.start+1) t ∧
      Cursor a t 0 (selected x).length ∧ packet a.b (original a) (bytes a t) x.start [2] := by
  have g := e.geometry
  have fit := startFits ok
  have hit := g.packetByte fit

  obtain ⟨r28,p29⟩ := one_store1 e p28 (by decide) (base := 10) (src := 6)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ _ q.address q.tag 0 rfl
    (BitVec.add_zero _) (bytePermit a _ hit) (Nat.mod_one _)
  let u29 := storeStep l.actualEntry 76 s (a.physical (dest a.b x.start)) 1 (2#8)
  change At (a := a) l u29 80 at p29
  have store : ByteWrite (bytes a s) (bytes a u29) (dest a.b x.start) 2 := byteStore e s 76 hit 2
  have kept := (store.stack g fit).keeps g
  have saved := Saved.keep e q.cursor.saved kept
  have stable : Stable .linuxRV a.b (bytes a u29) (original a) := by
    intro y hy
    rw [store,if_neg, q.cursor.stable y hy]
    intro eq
    exact hy.2.1 (eq.symm ▸ hit)
  have w := highWord g h stable
  have inc : dest a.b x.start + sign_extend (m := 64) (1 : BitVec 12) =
      dest a.b (x.start+1) := dest_add _ _ 1
  obtain ⟨r29,p30⟩ := one_addi e p29 (by decide) (src := 10) (dst := 10)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ q.address.storeKeep (1) rfl
  rw [inc] at r29 p30
  let u30 := regStep l.actualEntry 80 u29 10 (dest a.b (x.start+1))
  change At (a := a) l u30 82 at p30
  have w29 : HasWord u30 10 (dest a.b (x.start+1)) := word_set (validReg _ (by decide)) _
  have m30 : bytes a u30 = bytes a u29 := moveMem a u29 _ _ _ _
  obtain ⟨r30,p31⟩ := one_load8 e p30 (by decide) (src := 19) (dst := 11)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ (q.cursor.slot.storeKeep.regKeep (by decide)) (8) rfl (rangeAt a.b 0 + 8) rfl
    ⟨by decide,w.align,w.scope⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have load30 := (mappedWord w.fit m30).trans w.value
  rw [load30] at r30 p31
  let u31 := regStep l.actualEntry 82 u30 11 (number x.first.high)
  change At (a := a) l u31 86 at p31
  have w30 : HasWord u31 11 (number x.first.high) := word_set (validReg _ (by decide)) _
  have m31 : bytes a u31 = bytes a u29 := (moveMem a u30 _ _ _ _).trans m30
  have see30 : reg u30 .x19 = rangeAt a.b 0 := by
    have eq : u30.regs.get? .x19 = some (rangeAt a.b 0) := (q.cursor.slot.storeKeep.regKeep (by decide))
    simp [reg,eq]
  have run := r28.append (r29.append (r30))
  simp only [observe,reg10 q.address,see30,address] at run
  refine ⟨u31,?_,⟨p31,w30,w29.regKeep (by decide)⟩,⟨⟨?_,?_,
    ((q.cursor.sp.storeKeep.regKeep (by decide)).regKeep (by decide)),
    ((q.cursor.state.storeKeep.regKeep (by decide)).regKeep (by decide)),
    ((q.cursor.request.storeKeep.regKeep (by decide)).regKeep (by decide)),
    ((q.cursor.answer.storeKeep.regKeep (by decide)).regKeep (by decide))⟩,
    ((q.cursor.slot.storeKeep.regKeep (by decide)).regKeep (by decide)),
    ((q.cursor.left.storeKeep.regKeep (by decide)).regKeep (by decide))⟩,?_⟩
  · rw [tagLog,e.located.entry]
    exact run
  · rw [m31];exact saved
  · rw [m31];exact stable
  · rw [m31];exact tagPacket g ok q.view store

theorem tagScope (e : Loaded l a) (h : Inputs a.b (original a) x) (ok : 40 ≤ room x) :
    Scoped .linuxRV a.b (tagLog a.b x) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 648 := by rfl

  have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  have hit := g.packetByte (startFits ok)
  unfold tagLog
  refine Scoped.cons (g.observed (d := 76) (w := (fetchWidth (address a.b.entry 76) 76)) (by rw [len];have := (fw 76).2; omega) (fw 76).1 (singleAccess (.inr (.inl ⟨hit.1,hit.2⟩)))) ?_
  refine Scoped.cons (g.observed (d := 80) (w := (fetchWidth (address a.b.entry 80) 80)) (by rw [len];have := (fw 80).2; omega) (fw 80).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 82) (w := (fetchWidth (address a.b.entry 82) 82)) (by rw [len];have := (fw 82).2; omega) (fw 82).1 (singleAccess ((highWord g h (s := original a) (fun _ _ => rfl)).scope))) ?_
  exact Scoped.empty

end Quic.AckFrame.RISCV64
