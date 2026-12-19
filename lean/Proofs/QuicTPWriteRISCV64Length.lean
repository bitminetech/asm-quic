import Proofs.QuicTPWriteRecord
import Proofs.QuicTPWriteRISCV64IDs

noncomputable section
namespace Quic.TPWrite.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)

open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {key v : EthLib.Networking.Quic.Varint}

variable {off : Nat}

open EthLib.Networking.Quic (Varint)

variable {m : Bytes} {xs : List UInt8} {i j : Nat} {x : Input}

def lengthLog (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 428,fetchWidth (address b.entry 428) 428,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 432,fetchWidth (address b.entry 432) 432,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 434,fetchWidth (address b.entry 434) 434,[(.write,b.answer,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 438,fetchWidth (address b.entry 438) 438,[]⟩]

structure Ready (l : Load .linuxRV) (a : Invocation) (m m₀ : Bytes) (x : Input) (t : RAMMachine) : Prop where
  pc : At (a := a) l t 440
  data : Recorded .linuxRV a.b m m₀ (bytes a t) x
  carry : Carry a t
  status : HasWord t 10 0
  sp : HasWord t 2 (a.b.fp .linuxRV)

theorem Cursor.record {m₀ : Bytes} {valid : Valid x}
    (h : Cursor l a m (reference x valid) 428 s) (e : Loaded l a)
    (initial : Stable .linuxRV a.b m m₀) (packetInit : SamePacket a.b m₀ m)
    :
    ∃ t, Runs a (lengthLog a.b) s t ∧ Scoped .linuxRV a.b (lengthLog a.b) ∧
      Ready l a m m₀ x t := by
  have g := e.geometry
  have ok := answerAccess .linuxRV a.b
  have fit : a.b.answer.toNat + 8 ≤ 2^64 := g.output
  have p0 := h.pc
  have scope : Scoped .linuxRV a.b (lengthLog a.b) := by
    unfold lengthLog
    have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
      unfold fetchWidth
      split <;> decide
    have span : (a.b.code .linuxRV).size = 464 := rfl
    refine Scoped.cons (g.observed (by rw [span]; have := (fw 428).2;omega) (fw 428).1 noAccess) ?_
    refine Scoped.cons (g.observed (by rw [span]; have := (fw 432).2;omega) (fw 432).1 noAccess) ?_
    refine Scoped.cons (g.observed (by rw [span]; have := (fw 434).2;omega) (fw 434).1 (singleAccess ok)) ?_
    refine Scoped.cons (g.observed (by rw [span]; have := (fw 438).2;omega) (fw 438).1 noAccess) ?_
    exact Scoped.empty
  let n := (reference x valid).length
  obtain ⟨r0,p1⟩ := one_sub e p0 (lhs := 10) (rhs := 18) (dst := 10) (by decide +kernel)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h.dst h.carry.answer rfl
  let u1 := regStep l.actualEntry 428 s 10 (dest a.b n - a.b.answer)
  change At (a := a) l u1 432 at p1
  have v1 : HasWord u1 10 (dest a.b n - a.b.answer) := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_addi e p1 (src := 10) (dst := 10) (by decide +kernel)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ v1 (-8) rfl
  have diff : dest a.b n - a.b.answer + sign_extend (m := 64) (-8 : BitVec 12) = BitVec.ofNat 64 n := by
    rw [← lengthDiff a.b n,BitVec.sub_eq_add_neg (dest a.b n - a.b.answer)];rfl
  rw [diff] at r1 p2
  let u2 := regStep l.actualEntry 432 u1 10 (BitVec.ofNat 64 n)
  change At (a := a) l u2 434 at p2
  have f1 : Steady s u1 := (Steady.refl s).move (by simp [xreg,ScratchRegister])
  have f2 : Steady s u2 := f1.move (by simp [xreg,ScratchRegister])
  have val : HasWord u2 10 (BitVec.ofNat 64 n) := word_set (validReg _ (by decide)) _
  have base := (h.carry.steady f2).answer
  have permit : canWrite a.b a.b.answer 8 := ⟨by decide,g.answerAlign,ok⟩
  obtain ⟨r2,p3⟩ := one_store8 e p2 (base := 18) (src := 10) (by decide +kernel)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ a.b.answer
    base val 0 rfl (by change a.b.answer+0 = _;simp) permit g.answerAlign
  let u3 := storeStep l.actualEntry 434 u2 (a.physical a.b.answer) 8 ((BitVec.ofNat 64 n).setWidth (8*8))
  change At (a := a) l u3 438 at p3
  obtain ⟨r3,p4⟩ := one_addi e p3 (src := 0) (dst := 10) (by decide +kernel)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
  let u4 := regStep l.actualEntry 438 u3 10 0
  change At (a := a) l u4 440 at p4
  have f4 : Steady s u4 := f2.store.move (by simp [xreg,ScratchRegister])
  have run := r0.append (r1.append (r2.append r3))
  have steps : Runs a (lengthLog a.b) s u4 := by
    have addr : reg u2 .x18 = a.b.answer := by
      change u2.regs.get? .x18 = some a.b.answer at base
      simp [reg,base]
    rw [lengthLog,e.located.entry,← addr]
    exact run
  refine ⟨u4,steps,scope,p4,Appended.record g valid h.data initial packetInit ?_,
    h.carry.steady f4,word_set (validReg _ (by decide)) _,f4.sp h.sp⟩
  change bytes a (patch (stage l.actualEntry 434 u2) (a.physical a.b.answer) 8
    ((BitVec.ofNat 64 n).setWidth 64)) = _
  rw [BitVec.setWidth_eq]
  exact store_bytes (s := stage l.actualEntry 434 u2) e fit permit _

end Quic.TPWrite.RISCV64
