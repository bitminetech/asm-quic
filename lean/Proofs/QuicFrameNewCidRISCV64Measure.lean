import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidRISCV64Order

noncomputable section
namespace Quic.FrameNewCid.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open EthLib.Networking.Quic (Varint)

open Quic.Vget (relativeAddress)

structure Measured (a : Invocation) (seq prior : Varint) (i n : Nat) (s : RAMMachine) : Prop where
  base : Epilogue a (original a) s
  conn : HasWord s 9 (a.b.state + BitVec.ofNat 64 a.b.conn)
  packet : HasWord s 18 (a.b.packet)
  output : HasWord s 19 (a.b.output)
  stop : HasWord s 11 (BitVec.ofNat 64 a.input.q.stop)
  cursor : HasWord s 5 (BitVec.ofNat 64 (i+1))
  seq : HasWord s 20 (BitVec.ofNat 64 seq.val)
  prior : HasWord s 15 (BitVec.ofNat 64 prior.val)
  len : HasWord s 13 (BitVec.ofNat 64 n)
  init : Initialized s

def measureLog (p : Buffers) (i : Nat) : List Event :=
  [⟨p.entry + 134, 4, []⟩,
   ⟨p.entry + 138, 4, [(.read, relativeAddress p.packet i, 1)]⟩,
   ⟨p.entry + 142, 2, []⟩]

theorem measure (e : Loaded load a) {seq prior : Varint} {i : Nat}
    (hi : i < a.input.q.stop) (q : Positioned a seq prior i s) (p49 : At (a := a) load s 134) :
    ∃ t, Runs a (measureLog a.b i) s t ∧
      Measured a seq prior i (lengthAt (cpuRead (original a)) a.b.packet i) t ∧
      At (a := a) load t 144 := by
  have c := q.base
  have val := read_octet e hi c
  have len : (octet a i).zeroExtend 64 =
      BitVec.ofNat 64 (lengthAt (cpuRead (original a)) a.b.packet i) := by
    apply BitVec.eq_of_toNat_eq
    simp [lengthAt,octet,BitVec.zeroExtend]
  obtain ⟨r49,p50⟩ := one_add e p49 (by decide) (lhs := 18) (rhs := 5) (dst := 7)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ q.packet q.cursor rfl
  let ptr := relativeAddress a.b.packet i
  let u50 := regStep load.actualEntry 134 s 7 ptr
  change At (a := a) load u50 138 at p50
  have base : HasWord u50 7 ptr := word_set (validReg _ (by decide)) _
  have showPtr : reg u50 .x7 = ptr := by
    have g : u50.regs.get? .x7 = some ptr := base
    simp [reg,g]
  have scope : canRead a.b ptr 1 := ⟨by decide,Nat.mod_one _,.inr (.inl (octet_scope e hi))⟩
  obtain ⟨r50,p51⟩ := one_load1 e p50 (by decide) (src := 7) (dst := 13)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ base 0 rfl ptr (BitVec.add_zero _) scope (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have byteVal : mappedBytes (mapping a u50) ptr 1 = octet a i := val
  rw [byteVal] at r50 p51
  let u51 := regStep load.actualEntry 138 u50 13 ((octet a i).zeroExtend 64)
  change At (a := a) load u51 142 at p51
  have w50 : HasWord u51 13 ((octet a i).zeroExtend 64) := word_set (validReg _ (by decide)) _
  obtain ⟨r51,p52⟩ := one_addi e p51 (by decide) (src := 5) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ ((q.cursor.regKeep (by decide)).regKeep (by decide)) 1 rfl
  let u52 := regStep load.actualEntry 142 u51 5 (BitVec.ofNat 64 i + 1)
  change At (a := a) load u52 144 at p52
  have w51 : HasWord u52 5 (BitVec.ofNat 64 i + 1) := word_set (validReg _ (by decide)) _
  rw [len] at w50
  have cur : HasWord u52 5 (BitVec.ofNat 64 (i+1)) := by rw [BitVec.ofNat_add]; exact w51
  have run := r49.append (r50.append (r51))
  refine ⟨u52,?_,⟨⟨c.frame.mem p52.frame rfl,c.view,c.spill,(((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide))⟩,((q.conn.regKeep (by decide)).regKeep (by decide)).regKeep (by decide),((q.packet.regKeep (by decide)).regKeep (by decide)).regKeep (by decide),((q.output.regKeep (by decide)).regKeep (by decide)).regKeep (by decide),((q.stop.regKeep (by decide)).regKeep (by decide)).regKeep (by decide),cur,((q.seq.regKeep (by decide)).regKeep (by decide)).regKeep (by decide),((q.prior.regKeep (by decide)).regKeep (by decide)).regKeep (by decide),w50.regKeep (by decide),q.init.write.write.write⟩,p52⟩
  · simpa only [observe,measureLog,List.cons_append,List.nil_append,e.entry,e.width,showPtr] using run

end Quic.FrameNewCid.RISCV64
