import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidRISCV64Header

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


structure Positioned (a : Invocation) (seq prior : Varint) (i : Nat) (s : RAMMachine) : Prop where
  base : Epilogue a (original a) s
  conn : HasWord s 9 (a.b.state + BitVec.ofNat 64 a.b.conn)
  packet : HasWord s 18 (a.b.packet)
  output : HasWord s 19 (a.b.output)
  stop : HasWord s 11 (BitVec.ofNat 64 a.input.q.stop)
  cursor : HasWord s 5 (BitVec.ofNat 64 i)
  seq : HasWord s 20 (BitVec.ofNat 64 seq.val)
  prior : HasWord s 15 (BitVec.ofNat 64 prior.val)
  init : Initialized s

def locateLog (p : Buffers) : List Event :=
  [⟨p.entry + 120, 4, [(.read, frameBase p + 88, 8)]⟩,
   ⟨p.entry + 122, 2, [(.read, frameBase p + 80, 8)]⟩,
   ⟨p.entry + 124, 4, []⟩]

theorem locate (e : Loaded load a) {seq prior : Varint} {i : Nat}
    (q : Parsed a load s seq prior i) :
    ∃ t, Runs a (locateLog a.b) s t ∧ Positioned a seq prior i t ∧
      At (a := a) load t 126 := by
  have h := q.state.reading.fixed
  have c := h.base
  have p44 := q.pc
  have cell8 := e.geometry.args_fit 8 (by decide) (by decide)
  have word8 : wordAt (bytes a s) (a.b.staged .linuxRV + BitVec.ofNat 64 8) = BitVec.ofNat 64 seq.val := h.words 1 (by simp [prefixWords])
  have val44 : mappedBytes (mapping a s) (a.b.staged .linuxRV + BitVec.ofNat 64 8) 8 = BitVec.ofNat 64 seq.val :=
    (mappedWord (m := bytes a s) cell8.fit rfl).trans word8
  obtain ⟨r44,p45⟩ := one_load8 e p44 (by decide) (src := 2) (dst := 20)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ (c.sp) 88 rfl (a.b.staged .linuxRV + BitVec.ofNat 64 8)
    (by rw [args_eq,BitVec.add_assoc]; rfl)
    ⟨by decide,cell8.aligned,.inr (.inr (.inr cell8.read))⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val44] at r44 p45
  have see44 : reg s .x2 = frameBase a.b := by
    have val : s.regs.get? .x2 = some (frameBase a.b) := c.sp
    simp [reg,val]
  let u45 := regStep load.actualEntry 120 s 20 (BitVec.ofNat 64 seq.val)
  change At (a := a) load u45 122 at p45
  have w44 : HasWord u45 20 (BitVec.ofNat 64 seq.val) := word_set (validReg _ (by decide)) _
  have cell0 := e.geometry.args_fit 0 (by decide) (by decide)
  have word0 : wordAt (bytes a s) (a.b.staged .linuxRV + BitVec.ofNat 64 0) = BitVec.ofNat 64 a.b.conn := h.words 0 (by simp [prefixWords])
  have val45 : mappedBytes (mapping a u45) (a.b.staged .linuxRV + BitVec.ofNat 64 0) 8 = BitVec.ofNat 64 a.b.conn :=
    (mappedWord (m := bytes a s) cell0.fit rfl).trans word0
  obtain ⟨r45,p46⟩ := one_load8 e p45 (by decide) (src := 2) (dst := 10)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ (c.sp.regKeep (by decide)) 80 rfl (a.b.staged .linuxRV + BitVec.ofNat 64 0)
    (by rw [args_eq,BitVec.add_assoc]; rfl)
    ⟨by decide,cell0.aligned,.inr (.inr (.inr cell0.read))⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val45] at r45 p46
  have see45 : reg u45 .x2 = frameBase a.b := by
    have val : u45.regs.get? .x2 = some (frameBase a.b) := c.sp.regKeep (by decide)
    simp [reg,val]
  let u46 := regStep load.actualEntry 122 u45 10 (BitVec.ofNat 64 a.b.conn)
  change At (a := a) load u46 124 at p46
  have w45 : HasWord u46 10 (BitVec.ofNat 64 a.b.conn) := word_set (validReg _ (by decide)) _
  obtain ⟨r46,p47⟩ := one_add e p46 (by decide) (lhs := 9) (rhs := 10) (dst := 9)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    _ _ ((h.state.regKeep (by decide)).regKeep (by decide)) w45 rfl
  let u47 := regStep load.actualEntry 124 u46 9 (a.b.state + BitVec.ofNat 64 a.b.conn)
  change At (a := a) load u47 126 at p47
  have w46 : HasWord u47 9 (a.b.state + BitVec.ofNat 64 a.b.conn) := word_set (validReg _ (by decide)) _
  have run := r44.append (r45.append (r46))
  refine ⟨u47,?_,⟨⟨c.frame.mem p47.frame rfl,c.view,c.spill,(((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide))⟩,w46,((h.packet.regKeep (by decide)).regKeep (by decide)).regKeep (by decide),((h.output.regKeep (by decide)).regKeep (by decide)).regKeep (by decide),((h.stop.regKeep (by decide)).regKeep (by decide)).regKeep (by decide),((q.state.reading.cursor.regKeep (by decide)).regKeep (by decide)).regKeep (by decide),(w44.regKeep (by decide)).regKeep (by decide),((q.state.result.regKeep (by decide)).regKeep (by decide)).regKeep (by decide),h.init.write.write.write⟩,p47⟩
  · simpa only [observe,locateLog,List.cons_append,List.nil_append,e.entry,e.width,see44,see45] using run

end Quic.FrameNewCid.RISCV64
