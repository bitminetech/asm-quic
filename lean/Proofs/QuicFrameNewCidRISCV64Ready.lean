import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidRISCV64Total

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

structure Ready (a : Invocation) (seq prior i n : Nat) (s : RAMMachine) : Prop where
  base : Epilogue a (original a) s
  conn : HasWord s 9 (a.b.state + BitVec.ofNat 64 a.b.conn)
  src : HasWord s 18 (relativeAddress a.b.packet (i+1))
  output : HasWord s 19 (a.b.output)
  next : HasWord s 11 (BitVec.ofNat 64 (i+1+n+16))
  seq : HasWord s 20 (BitVec.ofNat 64 seq)
  prior : HasWord s 15 (BitVec.ofNat 64 prior)
  len : HasWord s 13 (BitVec.ofNat 64 n)
  init : Initialized s

def readyLog (p : Buffers) : List Event :=
  [⟨p.entry + 166, 2, []⟩,
   ⟨p.entry + 168, 4, []⟩]

theorem ready (e : Loaded load a) {seq prior : Varint} {i n : Nat}
    (q : Counted a seq prior i n s) (p58 : At (a := a) load s 166) :
    ∃ t, Runs a (readyLog a.b) s t ∧ Ready a seq.val prior.val i n t ∧
      At (a := a) load t 170 := by
  have c := q.base
  have nextPos : BitVec.ofNat 64 (n+16) + BitVec.ofNat 64 (i+1) =
      BitVec.ofNat 64 (i+1+n+16) := by
    rw [← BitVec.ofNat_add, show n+16+(i+1) = i+1+n+16 by omega]
  obtain ⟨r58,p59⟩ := one_add e p58 (by decide) (lhs := 11) (rhs := 5) (dst := 11)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ (q.need) (q.cursor) rfl
  let u59 := regStep load.actualEntry 166 s 11 (BitVec.ofNat 64 (n+16) + BitVec.ofNat 64 (i+1))
  change At (a := a) load u59 168 at p59
  have w58 : HasWord u59 11 (BitVec.ofNat 64 (n+16) + BitVec.ofNat 64 (i+1)) := word_set (validReg _ (by decide)) _
  obtain ⟨r59,p60⟩ := one_add e p59 (by decide) (lhs := 18) (rhs := 5) (dst := 18)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ (q.packet.regKeep (by decide)) (q.cursor.regKeep (by decide)) rfl
  let u60 := regStep load.actualEntry 168 u59 18 (a.b.packet + BitVec.ofNat 64 (i+1))
  change At (a := a) load u60 170 at p60
  have w59 : HasWord u60 18 (a.b.packet + BitVec.ofNat 64 (i+1)) := word_set (validReg _ (by decide)) _
  rw [nextPos] at w58
  have run := r58.append (r59)
  refine ⟨u60,?_,⟨⟨c.frame.mem p60.frame rfl,c.view,c.spill,((c.sp.regKeep (by decide)).regKeep (by decide))⟩,(q.conn.regKeep (by decide)).regKeep (by decide),w59,(q.output.regKeep (by decide)).regKeep (by decide),w58.regKeep (by decide),(q.seq.regKeep (by decide)).regKeep (by decide),(q.prior.regKeep (by decide)).regKeep (by decide),(q.len.regKeep (by decide)).regKeep (by decide),q.init.write.write⟩,p60⟩
  · simpa only [observe,readyLog,List.cons_append,List.nil_append,e.entry,e.width] using run

end Quic.FrameNewCid.RISCV64
